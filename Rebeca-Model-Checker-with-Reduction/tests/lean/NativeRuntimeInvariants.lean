import NativeRuntimeRefinement

namespace AriaNativeRuntimeInvariants

open AriaLocalSviStorage AriaNativeRuntimeRefinement AriaUntimedReplay

def Indexed (order : List Nat → List Nat) (table : Table) : Prop :=
  ∀ i bytes, table i = some bytes → probe table bytes (order bytes) = some i

private theorem probe_preserves_hit {table : Table} {bytes added : List Nat}
    {path : List Nat} {i free : Nat} (found : probe table bytes path = some i)
    (saved : table i = some bytes) (empty : table free = none) :
    probe (writeBytes table added free) bytes path = some i := by
  induction path with
  | nil => cases found
  | cons j rest ih =>
    cases cell : table j with
    | none =>
      have same : j = i := by simpa [probe, cell] using found
      subst j
      simp [saved] at cell
    | some old =>
      have other : j ≠ free := by
        intro same
        subst j
        simp [empty] at cell
      by_cases equal : old = bytes
      · simpa [probe, writeBytes, cell, other, equal] using found
      · have tail : probe table bytes rest = some i := by
          simpa [probe, cell, equal] using found
        simpa [probe, writeBytes, other, cell, equal] using ih tail

private theorem probe_hits_new_cell {table : Table} {bytes : List Nat}
    {path : List Nat} {i : Nat} (found : probe table bytes path = some i)
    (empty : table i = none) :
    probe (writeBytes table bytes i) bytes path = some i := by
  induction path with
  | nil => cases found
  | cons j rest ih =>
    cases cell : table j with
    | none =>
      have same : j = i := by simpa [probe, cell] using found
      subst j
      simp [probe, writeBytes]
    | some old =>
      have other : j ≠ i := by
        intro same
        subst j
        simp [empty] at cell
      have unequal : old ≠ bytes := by
        intro equal
        apply other
        simpa [probe, cell, equal] using found
      have tail : probe table bytes rest = some i := by
        simpa [probe, cell, unequal] using found
      simpa [probe, writeBytes, other, cell, unequal] using ih tail

theorem intern_preserves_index {order : List Nat → List Nat} {table : Table}
    (indexed : Indexed order table) {bytes : List Nat} {slot : Nat}
    (found : probe table bytes (order bytes) = some slot) :
    Indexed order (writeBytes table bytes slot) := by
  cases cell : table slot with
  | some old =>
    have equal : old = bytes := by
      have valid {before after : Table} (put : SaveAt bytes slot before after) :
          before slot = some old → old = bytes := by
        intro occupied
        cases put with
        | insert empty => simp [empty] at occupied
        | reuse same => exact Option.some.inj (occupied.symm.trans same)
      exact valid (probe_hit found) cell
    have unchanged : writeBytes table bytes slot = table := by
      funext i
      by_cases atSlot : i = slot
      · subst i
        simp [writeBytes, cell, equal]
      · simp [writeBytes, atSlot]
    simpa only [unchanged] using indexed
  | none =>
    intro i stored saved
    by_cases atSlot : i = slot
    · subst i
      have equal : bytes = stored := by simpa [writeBytes] using saved
      subst stored
      exact probe_hits_new_cell found cell
    · have previous : table i = some stored := by
        simpa [writeBytes, atSlot] using saved
      exact probe_preserves_hit (indexed i stored previous) previous cell

/-- Successful local table operations, including reusing an existing slot.
    A full table can fail to intern, leaving the previous table intact. -/
inductive InternRun (order : List Nat → List Nat) : Table → Table → Prop where
  | refl (table : Table) : InternRun order table table
  | store {before current : Table} {bytes : List Nat} {slot : Nat} :
      InternRun order before current →
      probe current bytes (order bytes) = some slot →
      InternRun order before (writeBytes current bytes slot)

theorem run_preserves_index {order : List Nat → List Nat} {before after : Table}
    (run : InternRun order before after) (initial : Indexed order before) :
    Indexed order after := by
  induction run with
  | refl => exact initial
  | store _ found ih => exact intern_preserves_index ih found

theorem run_preserves_bytes {order : List Nat → List Nat} {before after : Table}
    (run : InternRun order before after) {i : Nat} {bytes : List Nat}
    (saved : before i = some bytes) : after i = some bytes := by
  induction run with
  | refl => exact saved
  | store _ found ih => exact (save_reads_exact_bytes (probe_hit found)).2 i bytes ih

def emptyTable : Table := fun _ => none

theorem reachable_index {order : List Nat → List Nat} {after : Table}
    (run : InternRun order emptyTable after) : Indexed order after :=
  run_preserves_index run (by simp [Indexed, emptyTable])

theorem intern_restores_after_any_later_stores {order : List Nat → List Nat}
    {before after : Table} {w : Words} {slots width i : Nat}
    (packed : WellPacked w slots width)
    (hit : probe before (pack w) (order (pack w)) = some i)
    (later : InternRun order (writeBytes before (pack w) i) after) :
    restore slots width ((after i).getD []) = w := by
  have saved := (save_reads_exact_bytes (probe_hit hit)).1
  rw [run_preserves_bytes later saved, Option.getD_some]
  exact stored_words_roundtrip w slots width packed.1 packed.2.1 packed.2.2.1 packed.2.2.2

theorem reachable_state_index_exact {order : List Nat → List Nat} {table : Table}
    (run : InternRun order emptyTable table) {a b : Words} {slots width i j : Nat}
    (ha : WellPacked a slots width) (hb : WellPacked b slots width)
    (atI : table i = some (pack a)) (atJ : table j = some (pack b)) :
    i = j ↔ a = b :=
  state_index_exact order ha hb atI atJ
    (reachable_index run i _ atI) (reachable_index run j _ atJ)

/-- The local C++ table scans exactly one rotation, starting at the hash. -/
def linearOrder (capacity start : Nat) : List Nat :=
  (List.range capacity).map fun offset => (start + offset) % capacity

def nextSlot (capacity slot : Nat) : Nat :=
  if slot < capacity - 1 then slot + 1 else 0

theorem next_slot_wrap_exact {capacity slot : Nat} (valid : slot < capacity) :
    nextSlot capacity slot = (slot + 1) % capacity := by
  by_cases noWrap : slot < capacity - 1
  · simp [nextSlot, noWrap, Nat.mod_eq_of_lt (show slot + 1 < capacity by omega)]
  · have last : slot + 1 = capacity := by omega
    simp [nextSlot, noWrap, last]

theorem probe_order_next {capacity start offset : Nat} (positive : 0 < capacity) :
    nextSlot capacity ((start + offset) % capacity) =
      (start + (offset + 1)) % capacity := by
  rw [next_slot_wrap_exact (Nat.mod_lt _ positive), Nat.mod_add_mod]
  rw [Nat.add_assoc]

theorem probe_order_no_early_return {capacity start offset : Nat}
    (startInTable : start < capacity) (positive : 0 < offset) (inside : offset < capacity) :
    (start + offset) % capacity ≠ start := by
  by_cases noWrap : start + offset < capacity
  · rw [Nat.mod_eq_of_lt noWrap]
    omega
  · rw [Nat.mod_eq_sub_mod (show capacity ≤ start + offset by omega),
      Nat.mod_eq_of_lt (show start + offset - capacity < capacity by omega)]
    omega

theorem probe_order_returns_to_start {capacity start : Nat} (inside : start < capacity) :
    (start + capacity) % capacity = start := by simp [Nat.mod_eq_of_lt inside]

theorem probe_order_covers {capacity start slot : Nat}
    (validStart : start < capacity) (validSlot : slot < capacity) :
    slot ∈ linearOrder capacity start := by
  apply List.mem_map.mpr
  by_cases forward : start ≤ slot
  · refine ⟨slot - start, List.mem_range.mpr (by omega), ?_⟩
    have address : start + (slot - start) = slot := by omega
    rw [address, Nat.mod_eq_of_lt validSlot]
  · refine ⟨capacity - start + slot, List.mem_range.mpr (by omega), ?_⟩
    have address : start + (capacity - start + slot) = slot + capacity := by omega
    rw [address, probe_order_returns_to_start validSlot]

theorem probe_miss_iff {table : Table} {bytes : List Nat} {path : List Nat} :
    probe table bytes path = none ↔
      ∀ i ∈ path, ∃ original, table i = some original ∧ original ≠ bytes := by
  induction path with
  | nil => simp [probe]
  | cons i tail ih =>
    cases cell : table i with
    | none => simp [probe, cell]
    | some original =>
      by_cases same : original = bytes
      · simp [probe, cell, same]
      · simp [probe, cell, same, ih]

theorem full_linear_probe_miss {table : Table} {bytes : List Nat}
    {capacity start : Nat} (validStart : start < capacity)
    (miss : probe table bytes (linearOrder capacity start) = none) :
    ∀ slot < capacity, ∃ original, table slot = some original ∧ original ≠ bytes :=
  fun slot validSlot => probe_miss_iff.mp miss slot (probe_order_covers validStart validSlot)

/-- The continuation of one dynamically visited choice. The current branch
    has already run; the remaining sibling subtrees are in source order. -/
structure ChoiceFrame (α : Type) where
  index : Nat
  siblings : List (Tree α)

def ChoiceFrame.position (frame : ChoiceFrame α) : Position :=
  ⟨true, frame.index, frame.index + 1 + frame.siblings.length⟩

/-- Frames are deepest first. Carry drops exhausted frames and enters the
    first pending sibling; its next visit starts with fresh child cursors. -/
def advance : List (ChoiceFrame α) → Option (Tree α × List (ChoiceFrame α))
  | [] => none
  | frame :: outer =>
    match frame.siblings with
    | [] => advance outer
    | sibling :: rest => some (sibling, ⟨frame.index + 1, rest⟩ :: outer)

def frontier (frames : List (ChoiceFrame α)) : List (Tree α) :=
  frames.flatMap ChoiceFrame.siblings

theorem advance_frontier (frames : List (ChoiceFrame α)) :
    match advance frames with
    | none => frontier frames = []
    | some (tree, continuation) => frontier frames = tree :: frontier continuation := by
  induction frames with
  | nil => rfl
  | cons frame outer ih =>
    cases frame with
    | mk index siblings =>
      cases siblings with
      | nil => simpa only [advance, frontier, List.flatMap_cons, List.nil_append] using ih
      | cons child rest => simp [advance, frontier, List.flatMap_cons]

/-- While the live frames are the ones represented by the C++ counters,
    the generated signed carry continues exactly when DFS has a sibling. -/
theorem cpp_carry_matches_continuation (frames : List (ChoiceFrame α))
    (bounded : ∀ f ∈ frames, f.position.width ≤ 2147483647) :
    (cppCarry (frames.map ChoiceFrame.position)).2 = (advance frames).isSome := by
  rw [cpp_carry_exact]
  · induction frames with
    | nil => rfl
    | cons frame outer ih =>
      cases frame with
      | mk index siblings =>
        cases siblings with
        | nil =>
          have tail := ih (fun f member => bounded f (List.mem_cons_of_mem _ member))
          simpa [advance, carry, ChoiceFrame.position] using tail
        | cons child rest =>
          have advances : index + 1 < index + 1 + (child :: rest).length := by simp
          simp [advance, carry, ChoiceFrame.position, advances]
  · intro p member _
    obtain ⟨f, inFrames, rfl⟩ := List.mem_map.mp member
    exact ⟨by simp [ChoiceFrame.position]; omega, bounded f inFrames⟩

theorem advance_preserves_ordered_suffix (frames : List (ChoiceFrame α)) :
    match advance frames with
    | none => (frontier frames).flatMap replay = []
    | some (tree, continuation) =>
      (frontier frames).flatMap replay = replay tree ++ (frontier continuation).flatMap replay := by
  have order := advance_frontier frames
  cases result : advance frames with
  | none => simp [result, show frontier frames = [] from by simpa [result] using order]
  | some output =>
    obtain ⟨tree, rest⟩ := output
    have next : frontier frames = tree :: frontier rest := by simpa [result] using order
    simp [next]

/-- The ordered replay protocol continues with the first pending subtree.
    Each subtree uses its own dynamically visited choices. -/
inductive Emits : List (ChoiceFrame α) → List α → Prop where
  | stop : advance frames = none → Emits frames []
  | next : advance frames = some (tree, continuation) →
      Emits continuation values → Emits frames (replay tree ++ values)

theorem emitted_suffix_exact {frames : List (ChoiceFrame α)} {values : List α}
    (execution : Emits frames values) : values = (frontier frames).flatMap replay := by
  induction execution with
  | @stop frames done =>
    have order := advance_preserves_ordered_suffix frames
    have empty : (frontier frames).flatMap replay = [] := by simpa [done] using order
    exact empty.symm
  | @next frames tree continuation values step _ ih =>
    have order := advance_preserves_ordered_suffix frames
    rw [ih]
    have ordered : (frontier frames).flatMap replay =
        replay tree ++ (frontier continuation).flatMap replay := by simpa [step] using order
    exact ordered.symm

/-- Two visits to one static binary site read the same cursor. The
    reference model has an independent second choice in each branch. -/
def repeatedStaticSite : List (Bool × Bool) :=
  [false, true].map fun cursor => (cursor, cursor)

def repeatedReferenceSite : Tree (Bool × Bool) :=
  .choices ([false, true].map fun first =>
    .choices ([false, true].map fun second => .leaf (first, second)))

theorem repeated_static_site_misses_reference_choice :
    (false, true) ∈ replay repeatedReferenceSite ∧ (false, true) ∉ repeatedStaticSite := by
  constructor
  · apply (replay_exact _ _).mpr
    apply Reaches.choose (branch := .choices [.leaf (false, false), .leaf (false, true)])
    · simp [repeatedReferenceSite]
    · exact .choose (branch := .leaf (false, true)) (by simp) .leaf
  · simp [repeatedStaticSite]

#print axioms intern_preserves_index
#print axioms intern_restores_after_any_later_stores
#print axioms reachable_state_index_exact
#print axioms probe_order_no_early_return
#print axioms full_linear_probe_miss
#print axioms cpp_carry_matches_continuation
#print axioms advance_preserves_ordered_suffix
#print axioms emitted_suffix_exact
#print axioms repeated_static_site_misses_reference_choice

end AriaNativeRuntimeInvariants
