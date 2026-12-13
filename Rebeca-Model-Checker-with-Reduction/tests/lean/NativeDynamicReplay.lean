import NativeRuntimeInvariants

namespace AriaNativeDynamicReplay

open AriaUntimedReplay AriaNativeRuntimeInvariants AriaLocalSviStorage

structure Cursor where
  index : Nat
  width : Nat

def ChoiceFrame.cursor (frame : ChoiceFrame α) : Cursor :=
  ⟨frame.index, frame.index + 1 + frame.siblings.length⟩

/-- The C++ vector is reversed here, so popping its back removes the
    first entry. Each pop discards everything below the next sibling. -/
def bump : List Cursor → Option (List Cursor)
  | [] => none
  | cursor :: outer =>
    if cursor.index + 1 < cursor.width then
      some ({cursor with index := cursor.index + 1} :: outer)
    else bump outer

theorem bump_matches_sibling (frames : List (ChoiceFrame α)) :
    bump (frames.map ChoiceFrame.cursor) =
      (advance frames).map fun (_, remaining) => remaining.map ChoiceFrame.cursor := by
  induction frames with
  | nil => rfl
  | cons frame outer ih =>
    obtain ⟨index, siblings⟩ := frame
    cases siblings with
    | nil => simpa [bump, advance, ChoiceFrame.cursor] using ih
    | cons sibling siblings =>
      simp [bump, advance, ChoiceFrame.cursor]
      omega

/-- The vector keeps the indices of a previously selected prefix.
    A newly encountered dynamic depth starts at index zero. -/
def select (path : List Cursor) (depth width : Nat) : Nat × List Cursor :=
  match path[depth]? with
  | some cursor => (cursor.index, path)
  | none => (0, path ++ [⟨0, width⟩])

theorem select_replays_saved {path : List Cursor} {depth width : Nat} {saved : Cursor}
    (atDepth : path[depth]? = some saved) :
    select path depth width = (saved.index, path) := by simp [select, atDepth]

theorem select_starts_fresh (path : List Cursor) (width : Nat) :
    select path path.length width = (0, path ++ [⟨0, width⟩]) := by simp [select, List.getElem?_eq_none (Nat.le_refl _)]

/-- The used prefix is exactly the attempt's current path. The C++
    resize discards any unused entries before carrying from its end. -/
theorem finish_matches_sibling (path : List Cursor) (used : Nat)
    (frames : List (ChoiceFrame α))
    (live : (path.take used).reverse = frames.map ChoiceFrame.cursor) :
    bump (path.take used).reverse =
      (advance frames).map fun (_, remaining) => remaining.map ChoiceFrame.cursor := by
  rw [live, bump_matches_sibling]

/-- A completed attempt follows a single branch at each dynamically
    executed choice. Two visits to the same source site can occur at
    distinct depths of this path. -/
inductive Visit : Tree α → List Cursor → α → List (ChoiceFrame α) → Prop where
  | leaf (value : α) : Visit (.leaf value) [] value []
  | choose {chosen : Tree α} {indices : List Cursor} {value : α} {inner : List (ChoiceFrame α)}
      (earlier siblings : List (Tree α)) :
      Visit chosen indices value inner →
      Visit (.choices (earlier ++ chosen :: siblings))
        (⟨earlier.length, earlier.length + 1 + siblings.length⟩ :: indices)
        value (inner ++ [⟨earlier.length, siblings⟩])

theorem visited_frames_are_recorded {tree : Tree α} {path : List Cursor} {value : α}
    {frames : List (ChoiceFrame α)} (run : Visit tree path value frames) :
    path.reverse = frames.map ChoiceFrame.cursor := by
  induction run with
  | leaf => rfl
  | choose earlier siblings _ ih =>
    simp [List.reverse_cons, List.map_append, ChoiceFrame.cursor, ih]

theorem finish_completed_attempt {tree : Tree α} {path : List Cursor} {value : α}
    {frames : List (ChoiceFrame α)} (run : Visit tree path value frames) (unused : List Cursor) :
    bump ((path ++ unused).take path.length).reverse =
      (advance frames).map fun (_, remaining) => remaining.map ChoiceFrame.cursor := by
  apply finish_matches_sibling
  rw [List.take_left, visited_frames_are_recorded run]

theorem every_frontier_emits (frames : List (ChoiceFrame α)) :
    Emits frames ((frontier frames).flatMap replay) := by
  have enumerate (count : Nat) : ∀ f : List (ChoiceFrame α),
      (frontier f).length = count → Emits f ((frontier f).flatMap replay) := by
    induction count using Nat.strongRecOn with
    | ind count ih =>
      intro frames length
      have ordered := advance_frontier frames
      cases step : advance frames with
      | none =>
        have empty : frontier frames = [] := by simpa [step] using ordered
        rw [empty]
        exact .stop step
      | some result =>
        obtain ⟨tree, rest⟩ := result
        have next : frontier frames = tree :: frontier rest := by simpa [step] using ordered
        have smaller : (frontier rest).length < count := by
          rw [next] at length
          simp at length
          omega
        rw [next, List.flatMap_cons]
        exact .next step (ih _ smaller _ rfl)
  exact enumerate _ frames rfl

/-- Any completed dynamic replay from the root has the reference order,
    preserving repeated outcomes as distinct list entries. -/
theorem root_replay_exact (tree : Tree α) (values : List α) :
    Emits [⟨0, [tree]⟩] values ↔ values = replay tree := by
  constructor
  · intro run
    simpa [frontier] using emitted_suffix_exact run
  · intro equal
    subst values
    simpa [frontier] using every_frontier_emits ([⟨0, [tree]⟩] : List (ChoiceFrame α))

end AriaNativeDynamicReplay

namespace AriaNativeMemory

open AriaNativeRuntimeInvariants AriaNativeRuntimeRefinement AriaLocalSviStorage

/-- Write one contiguous source range at a known in-bounds offset. -/
def copyAt (buffer source : List Nat) (offset : Nat) : List Nat :=
  buffer.take offset ++ source ++ buffer.drop (offset + source.length)

theorem copy_next_column (before after : List Nat) (source : List Nat) :
    copyAt (before ++ after) source before.length =
      before ++ source ++ after.drop source.length := by
  unfold copyAt
  rw [List.take_left, ← List.drop_drop, List.drop_left]

theorem canonical_buffer (w : Words) (padding : Nat) :
    copyAt (List.replicate ((pack w).length + padding) 0) (pack w) 0 =
      pack w ++ List.replicate padding 0 := by
  simp [copyAt, List.drop_replicate, Nat.add_comm]

/-- Full-buffer comparison includes zeroed trailing space. Decoding uses
    the actual written length, as the generated field reads do. -/
theorem canonical_buffer_restores (w : Words) {slots width : Nat}
    (shape : WellPacked w slots width) (padding : Nat) :
    restore slots width
      ((copyAt (List.replicate ((pack w).length + padding) 0) (pack w) 0).take (pack w).length) = w := by
  rw [canonical_buffer, List.take_left]
  exact stored_words_roundtrip w slots width shape.1 shape.2.1 shape.2.2.1 shape.2.2.2

/-- Two fully initialized buffers of the same capacity compare equal
    exactly when their fixed-size, serialized state fields compare equal. -/
theorem canonical_buffer_equality {a b : Words} {slots width padding : Nat}
    (ha : WellPacked a slots width) (hb : WellPacked b slots width)
    (fixedSize : (pack a).length = (pack b).length) :
    copyAt (List.replicate ((pack a).length + padding) 0) (pack a) 0 =
      copyAt (List.replicate ((pack b).length + padding) 0) (pack b) 0 ↔ a = b := by
  rw [canonical_buffer, canonical_buffer]
  constructor
  · intro same
    apply (packed_eq_iff ha hb).mp
    have takeRight : (pack b ++ List.replicate padding 0).take (pack a).length = pack b := by
      rw [fixedSize, List.take_left]
    have copies := congrArg (List.take (pack a).length) same
    simpa only [List.take_left, takeRight] using copies
  · rintro rfl
    rfl

/-- Joining the generated buffer write, local interning and later decode.
    The caller supplies the emitted field widths and written byte count. -/
theorem saved_buffer_restores {order : List Nat → List Nat} {before after : Table}
    (w : Words) {slots width i padding : Nat} (shape : WellPacked w slots width)
    (found : probe before (pack w ++ List.replicate padding 0)
      (order (pack w ++ List.replicate padding 0)) = some i)
    (later : InternRun order (writeBytes before (pack w ++ List.replicate padding 0) i) after) :
    restore slots width (((after i).getD []).take (pack w).length) = w := by
  have saved := (save_reads_exact_bytes (probe_hit found)).1
  rw [run_preserves_bytes later saved, Option.getD_some, List.take_left]
  exact stored_words_roundtrip w slots width shape.1 shape.2.1 shape.2.2.1 shape.2.2.2

end AriaNativeMemory

namespace AriaNativeTimeBundles

/-- The sentinel is represented by none, so it is never added to a shift. -/
structure Cell where
  arrival : Int
  deadline : Option Int
  deriving DecidableEq

structure Frame where
  clock : Int
  pending : List Cell
  deriving DecidableEq

def shiftCell (delta : Int) (cell : Cell) : Cell :=
  ⟨cell.arrival + delta, cell.deadline.map (· + delta)⟩

def shiftFrame (delta : Int) (frame : Frame) : Frame :=
  ⟨frame.clock + delta, frame.pending.map (shiftCell delta)⟩

/-- Native time arrays copy the same promoted tail as the message
    columns. Arrival padding is zero and deadline padding is infinite. -/
theorem promoted_time_columns (cells : List Cell) (promoted : Bool) :
    AriaLocalSviStorage.shiftColumn 0 promoted (cells.map Cell.arrival) =
      (AriaLocalSviStorage.shiftColumn (⟨0, none⟩ : Cell) promoted cells).map Cell.arrival ∧
    AriaLocalSviStorage.shiftColumn none promoted (cells.map Cell.deadline) =
      (AriaLocalSviStorage.shiftColumn (⟨0, none⟩ : Cell) promoted cells).map Cell.deadline :=
  ⟨AriaLocalSviStorage.shiftColumn_map Cell.arrival (⟨0, none⟩ : Cell) promoted cells,
   AriaLocalSviStorage.shiftColumn_map Cell.deadline (⟨0, none⟩ : Cell) promoted cells⟩

def deadlineMatches (delta : Int) : Option Int → Option Int → Prop
  | none, none => True
  | some current, some stored => current - stored = delta
  | _, _ => False

theorem deadline_matches_iff (delta : Int) (current stored : Option Int) :
    deadlineMatches delta current stored ↔ stored.map (· + delta) = current := by
  cases current <;> cases stored <;> simp [deadlineMatches] <;> omega

def CellsMatch (delta : Int) : List Cell → List Cell → Prop
  | [], [] => True
  | current :: more, stored :: rest =>
    current.arrival - stored.arrival = delta ∧
      deadlineMatches delta current.deadline stored.deadline ∧ CellsMatch delta more rest
  | _, _ => False

theorem cells_match_iff (delta : Int) (current stored : List Cell) :
    CellsMatch delta current stored ↔ stored.map (shiftCell delta) = current := by
  induction stored generalizing current with
  | nil => cases current <;> simp [CellsMatch]
  | cons cell tail ih =>
    cases current with
    | nil => simp [CellsMatch]
    | cons live more =>
      cases cell
      cases live
      simp only [CellsMatch, deadline_matches_iff, ih, List.map_cons, List.cons.injEq,
        shiftCell, Cell.mk.injEq]
      constructor
      · rintro ⟨arrival, deadline, remaining⟩
        exact ⟨⟨by omega, deadline⟩, remaining⟩
      · rintro ⟨⟨arrival, deadline⟩, remaining⟩
        exact ⟨by omega, deadline, remaining⟩

theorem reuse_restores_exactly (current stored : Frame) :
    CellsMatch (current.clock - stored.clock) current.pending stored.pending ↔
      shiftFrame (current.clock - stored.clock) stored = current := by
  rw [cells_match_iff]
  cases current
  cases stored
  simp [shiftFrame]
  omega

theorem zero_time_bundle_reuse (current stored : Frame)
    (sameClock : current.clock = stored.clock) :
    CellsMatch 0 current.pending stored.pending ↔ stored = current := by
  have unshifted (cells : List Cell) : cells.map (shiftCell 0) = cells := by
    induction cells with
    | nil => rfl
    | cons cell rest ih =>
      cases cell with
      | mk arrival deadline => cases deadline <;> simp [shiftCell, ih]
  rw [cells_match_iff, unshifted]
  cases current with
  | mk now pending =>
    cases stored with
    | mk before queued =>
      change now = before at sameClock
      subst before
      simp

theorem appended_bundle_at_index (bundles : List Frame) (snapshot : Frame) :
    (bundles ++ [snapshot])[bundles.length]? = some snapshot := by
  simp [List.getElem?_append_right]

theorem later_bundles_preserve_saved (bundles additions : List Frame) {i : Nat} {snapshot : Frame}
    (present : bundles[i]? = some snapshot) : (bundles ++ additions)[i]? = some snapshot := by
  have inside := List.getElem?_eq_some_iff.mp present
  rw [List.getElem?_append_left inside.1]
  exact present

/-- FTTS uses a signed 32-bit clock and reserves its maximum for infinity.
    Addition during restoration is well-defined on this represented range. -/
theorem restore_signed_time (stored delta : Int)
    (lower : -2147483648 ≤ stored + delta) (upper : stored + delta ≤ 2147483647) :
    (Int32.ofInt stored + Int32.ofInt delta).toInt = stored + delta := by
  rw [← Int32.ofInt_add, Int32.toInt_ofInt_of_le] <;> omega

def encodeDeadline : Option Int → Int
  | none => 2147483647
  | some value => value

def nativeDeadlineMatch (delta current stored : Int) : Prop :=
  if current = 2147483647 ∨ stored = 2147483647 then current = stored
  else current - stored = delta

theorem sentinel_comparison_exact (delta : Int) (current stored : Option Int)
    (currentFinite : ∀ n, current = some n → n < 2147483647)
    (storedFinite : ∀ n, stored = some n → n < 2147483647) :
    nativeDeadlineMatch delta (encodeDeadline current) (encodeDeadline stored) ↔
      deadlineMatches delta current stored := by
  cases current with
  | none =>
    cases stored with
    | none => simp [nativeDeadlineMatch, encodeDeadline, deadlineMatches]
    | some saved =>
      have finite := (show saved ≠ 2147483647 by have bounded := storedFinite saved rfl; omega)
      simp [nativeDeadlineMatch, encodeDeadline, deadlineMatches, Ne.symm finite]
  | some now =>
    have finite := (show now ≠ 2147483647 by have bounded := currentFinite now rfl; omega)
    cases stored with
    | none => simp [nativeDeadlineMatch, encodeDeadline, deadlineMatches, finite]
    | some saved =>
      have savedFinite := (show saved ≠ 2147483647 by have bounded := storedFinite saved rfl; omega)
      simp [nativeDeadlineMatch, encodeDeadline, deadlineMatches, finite, savedFinite]

/-- Runtime compares the per-actor offsets only for actors with a pending
    message. The comparison is exact for one uniform shift on that set. -/
theorem global_offsets_exact (active : List α) (current saved : α → Int) (delta : Int) :
    (∀ actor ∈ active, current actor - saved actor = delta) ↔
      (∀ actor ∈ active, saved actor + delta = current actor) := by
  constructor <;> intro matched actor member <;> have eq := matched actor member <;> omega

#print axioms AriaNativeDynamicReplay.bump_matches_sibling
#print axioms AriaNativeDynamicReplay.root_replay_exact
#print axioms AriaNativeDynamicReplay.finish_completed_attempt
#print axioms AriaNativeMemory.canonical_buffer_equality
#print axioms AriaNativeMemory.saved_buffer_restores
#print axioms reuse_restores_exactly
#print axioms zero_time_bundle_reuse
#print axioms sentinel_comparison_exact
#print axioms later_bundles_preserve_saved
#print axioms global_offsets_exact

end AriaNativeTimeBundles
