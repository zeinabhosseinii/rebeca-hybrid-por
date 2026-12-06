import LocalSviNative

namespace AriaLocalSviStorage

open AriaLocalSviNative

/-- Short queues are stored in fixed-size columns. Dispatch removes the
    promoted head while keeping the allocated length. -/
def shiftColumn (empty : α) (shift : Bool) (xs : List α) : List α :=
  if shift then xs.tail ++ [empty] else xs

theorem shiftColumn_map (f : α → β) (empty : α) (shift : Bool) (xs : List α) :
    shiftColumn (f empty) shift (xs.map f) = (shiftColumn empty shift xs).map f := by
  cases shift <;> cases xs <;> simp [shiftColumn]

def encodeRows (rows : List (List Nat)) : List Nat := rows.flatten

def decodeRows (width : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | n + 1, bytes => bytes.take width :: decodeRows width n (bytes.drop width)

theorem rows_roundtrip (width : Nat) (rows : List (List Nat))
    (fixed : ∀ row ∈ rows, row.length = width) :
    decodeRows width rows.length (encodeRows rows) = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have length := fixed row (by simp)
    have restRoundtrip := ih (fun r member => fixed r (by simp [member]))
    simp only [decodeRows, List.length_cons, encodeRows, List.flatten_cons] at *
    rw [← length, List.take_left, List.drop_left, length, restRoundtrip]

structure Words where
  messages : List Nat
  senders : List Nat
  payloads : List (List Nat)
  store : List Nat
  deriving DecidableEq

def pack (w : Words) : List Nat :=
  w.messages ++ w.senders ++ encodeRows w.payloads ++ w.store

def restore (slots width : Nat) (buffer : List Nat) : Words :=
  let noMessages := buffer.drop slots
  let noSenders := noMessages.drop slots
  ⟨buffer.take slots, noMessages.take slots, decodeRows width slots noSenders,
    noSenders.drop (slots * width)⟩

theorem rows_encoded_length (width : Nat) (rows : List (List Nat))
    (fixed : ∀ row ∈ rows, row.length = width) :
    (encodeRows rows).length = rows.length * width := by
  induction rows with
  | nil => simp [encodeRows]
  | cons row rest ih =>
    change (row ++ encodeRows rest).length = (rest.length + 1) * width
    rw [List.length_append, fixed row (by simp), ih (fun r member => fixed r (by simp [member]))]
    simp [Nat.add_mul, Nat.add_comm]

theorem decodeRows_append (width count : Nat) (front extra : List Nat)
    (len : front.length = count * width) :
    decodeRows width count (front ++ extra) = decodeRows width count front := by
  induction count generalizing front with
  | zero => rfl
  | succ count ih =>
    simp only [decodeRows]
    have within : width ≤ front.length := by
      rw [len, Nat.succ_mul]
      omega
    rw [List.take_append_of_le_length within, List.drop_append_of_le_length within]
    have dropLength : (front.drop width).length = count * width := by
      rw [List.length_drop, len, Nat.succ_mul]
      omega
    rw [ih _ dropLength]

/-- Queue IDs, senders and every fixed-width payload are restored before
    interpreting the trailing store bytes. This includes zero-width
    payloads and an empty frame list. -/
theorem stored_words_roundtrip (w : Words) (slots width : Nat)
    (msgSize : w.messages.length = slots) (senderSize : w.senders.length = slots)
    (payloadSize : w.payloads.length = slots)
    (fixed : ∀ row ∈ w.payloads, row.length = width) :
    restore slots width (pack w) = w := by
  have payloadLength : (encodeRows w.payloads).length = slots * width := by
    rw [rows_encoded_length width w.payloads fixed, payloadSize]
  have decoded := rows_roundtrip width w.payloads fixed
  rw [payloadSize] at decoded
  have takeMessages : (pack w).take slots = w.messages := by
    rw [← msgSize]
    simp [pack, List.append_assoc]
  have dropMessages : (pack w).drop slots = w.senders ++ (encodeRows w.payloads ++ w.store) := by
    rw [← msgSize]
    simp [pack, List.append_assoc]
  have takeSenders : (w.senders ++ (encodeRows w.payloads ++ w.store)).take slots = w.senders := by
    rw [← senderSize, List.take_left]
  have dropSenders : (w.senders ++ (encodeRows w.payloads ++ w.store)).drop slots =
      encodeRows w.payloads ++ w.store := by
    rw [← senderSize, List.drop_left]
  simp only [restore, takeMessages, dropMessages, takeSenders, dropSenders]
  rw [decodeRows_append width slots _ _ payloadLength, decoded, ← payloadLength, List.drop_left]

def Words.pop (w : Words) (width : Nat) : Words :=
  ⟨shiftColumn 0 true w.messages, shiftColumn 0 true w.senders,
   shiftColumn (List.replicate width 0) true w.payloads, w.store⟩

theorem shiftColumn_length (pad : α) (xs : List α) (nonempty : xs ≠ []) :
    (shiftColumn pad true xs).length = xs.length := by
  cases xs <;> simp_all [shiftColumn]

/-- Saving after a dispatch discards exactly the promoted head and
    restores the resulting padded queue with the same store bytes. -/
theorem restore_after_pop (w : Words) (slots width : Nat) (nonempty : 0 < slots)
    (msgSize : w.messages.length = slots) (senderSize : w.senders.length = slots)
    (payloadSize : w.payloads.length = slots)
    (fixed : ∀ row ∈ w.payloads, row.length = width) :
    restore slots width (pack (w.pop width)) = w.pop width := by
  have present {α : Type} (xs : List α) (length : xs.length = slots) : xs ≠ [] := by
    intro nil
    simp [nil] at length
    omega
  apply stored_words_roundtrip
  · exact (shiftColumn_length _ _ (present _ msgSize)).trans msgSize
  · exact (shiftColumn_length _ _ (present _ senderSize)).trans senderSize
  · exact (shiftColumn_length _ _ (present _ payloadSize)).trans payloadSize
  · intro row member
    have inTailOrPad : row ∈ w.payloads.tail ∨ row = List.replicate width 0 := by
      simpa [Words.pop, shiftColumn, List.mem_append] using member
    rcases inTailOrPad with tail | pad
    · exact fixed row (List.mem_of_mem_tail tail)
    · simp [pad]

abbrev Table := Nat → Option (List Nat)

/-- A successful probe either writes an empty slot or reuses a byte-equal
    slot. Collisions only affect the index at which this occurs. -/
inductive SaveAt (bytes : List Nat) (index : Nat) : Table → Table → Prop
  | insert {table} : table index = none →
      SaveAt bytes index table (fun i => if i = index then some bytes else table i)
  | reuse {table} : table index = some bytes → SaveAt bytes index table table

theorem save_reads_exact_bytes {bytes : List Nat} {index : Nat} {old new : Table}
    (saved : SaveAt bytes index old new) :
    new index = some bytes ∧ ∀ i value, old i = some value → new i = some value := by
  cases saved with
  | insert empty =>
    refine ⟨by simp, ?_⟩
    intro i value occupied
    by_cases same : i = index
    · subst i
      rw [empty] at occupied
      contradiction
    · simp [same, occupied]
  | reuse same => exact ⟨same, fun _ _ unchanged => unchanged⟩

/-- The non-symmetry zero-time rule only admits infinite deadlines.
    Reusing a local time bundle requires the same delta for every active
    arrival and for the actor clock. Infinite deadlines are sentinels. -/
structure TimeFrame where
  now : Int
  arrivals : List Int
  deriving DecidableEq

def restoreTime (stored : TimeFrame) (delta : Int) : TimeFrame :=
  ⟨stored.now + delta, stored.arrivals.map (· + delta)⟩

inductive ArrivalMatch (delta : Int) : List Int → List Int → Prop
  | nil : ArrivalMatch delta [] []
  | cons : delta = new - old → ArrivalMatch delta olds news →
      ArrivalMatch delta (old :: olds) (new :: news)

theorem arrival_match_apply {delta : Int} {old new : List Int}
    (matched : ArrivalMatch delta old new) :
    old.map (· + delta) = new := by
  induction matched with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by omega, ih⟩

theorem time_bundle_roundtrip (stored current : TimeFrame) (delta : Int)
    (clock : delta = current.now - stored.now)
    (arrivals : ArrivalMatch delta stored.arrivals current.arrivals) :
    restoreTime stored delta = current := by
  have restored := arrival_match_apply arrivals
  cases stored
  cases current
  simp_all [restoreTime]
  omega

#print axioms shiftColumn_map
#print axioms stored_words_roundtrip
#print axioms restore_after_pop
#print axioms save_reads_exact_bytes
#print axioms time_bundle_roundtrip

end AriaLocalSviStorage
