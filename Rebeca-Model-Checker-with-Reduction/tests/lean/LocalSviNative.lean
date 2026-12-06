import LocalSviGate

namespace AriaLocalSviNative

open AriaArgumentBridge AriaSendAnalysis AriaLocalSviGate AriaLocalSvi

variable {α β : Type}

def swapHead : List α → List α
  | first :: second :: rest => second :: first :: rest
  | rest => rest

/-- Moves index k to zero by the native swaps at k - 1, ..., 0.
    For an in-range index this swaps each field in lockstep. -/
def promoteAt : Nat → List α → List α
  | 0, queue => queue
  | _ + 1, [] => []
  | k + 1, first :: rest => swapHead (first :: promoteAt k rest)

theorem swapHead_map (project : α → β) (queue : List α) :
    swapHead (queue.map project) = (swapHead queue).map project := by
  cases queue with
  | nil => rfl
  | cons first tail =>
    cases tail <;> rfl

theorem promoteAt_map (project : α → β) (k : Nat) (queue : List α) :
    promoteAt k (queue.map project) = (promoteAt k queue).map project := by
  induction k generalizing queue with
  | zero => rfl
  | succ k ih =>
    cases queue with
    | nil => rfl
    | cons first rest =>
      simp only [List.map_cons, promoteAt, ih]
      exact swapHead_map project (first :: promoteAt k rest)

theorem promoteAt_split (before after : List α) (selected : α) :
    promoteAt before.length (before ++ selected :: after) = selected :: (before ++ after) := by
  induction before with
  | nil => rfl
  | cons first rest ih =>
    simp [promoteAt, swapHead, ih]

structure NativeFrame where
  message : Nat
  sender : Nat
  payload : Bytes
  arrival : Nat
  deadline : Nat

def nativeColumns (queue : List NativeFrame) :=
  (queue.map NativeFrame.message, queue.map NativeFrame.sender,
   queue.map NativeFrame.payload, queue.map NativeFrame.arrival, queue.map NativeFrame.deadline)

def promoteColumns (k : Nat)
    (columns : List Nat × List Nat × List Bytes × List Nat × List Nat) :=
  (promoteAt k columns.1, promoteAt k columns.2.1, promoteAt k columns.2.2.1,
   promoteAt k columns.2.2.2.1, promoteAt k columns.2.2.2.2)

/-- The native loop swaps the message, sender, payload, arrival and
    deadline columns, so each promoted record is an intact occurrence. -/
theorem promotion_keeps_complete_frame (before after : List NativeFrame) (frame : NativeFrame) :
    promoteColumns before.length (nativeColumns (before ++ frame :: after)) =
      nativeColumns (frame :: (before ++ after)) := by
  simp only [promoteColumns, nativeColumns, promoteAt_map, promoteAt_split]

/-- Comparison and dispatch read the same slot's immutable payload even
    when two occurrences share a message-server ID. The decoder may be
    any native byte order, as long as both paths use the same decoder. -/
theorem both_reads_agree (decode : Bytes → Int) (before after : List NativeFrame)
    (frame : NativeFrame) :
    ((nativeColumns (before ++ frame :: after)).2.2.1[before.length]?).map decode =
    ((promoteColumns before.length (nativeColumns (before ++ frame :: after))).2.2.1.head?).map
      decode := by
  rw [promotion_keeps_complete_frame]
  simp [nativeColumns, List.getElem?_map, List.getElem?_append_right]

/-- The mask predicate extracted from the native candidate is checked
    against all argument orderings, with no bound on argument or bound. -/
theorem checked_native_comparison (javaMask : Comparison → Nat)
    (cppBit : Int → Int → Nat)
    (lessEqualGreater : ∀ a b, cppBit a b = comparisonBit a b)
    (sixMasks : ∀ op, javaMask op = op.mask)
    (op : Comparison) (argument bound : Int) :
    ((javaMask op &&& cppBit argument bound) != 0) = true ↔ op.holds argument bound := by
  rw [sixMasks, lessEqualGreater]
  exact mask_matches_comparison _ _ _

/-- The selected frame's payload is the value dispatched after promotion,
    and a false native result rules out the original guard on that value. -/
theorem inactive_at_dispatch (javaMask : Comparison → Nat)
    (cppBit : Int → Int → Nat)
    (checked : ∀ op a b,
      ((javaMask op &&& cppBit a b) != 0) = true ↔ op.holds a b)
    (decode : Bytes → Int) (before after : List NativeFrame) (frame : NativeFrame)
    (op : Comparison) (bound : Int)
    (inactive : ((javaMask op &&& cppBit (decode frame.payload) bound) != 0) = false) :
    ((promoteColumns before.length (nativeColumns (before ++ frame :: after))).2.2.1.head?).map
      decode = some (decode frame.payload) ∧ ¬ op.holds (decode frame.payload) bound := by
  constructor
  · rw [← both_reads_agree]
    simp [nativeColumns, List.getElem?_map, List.getElem?_append_right]
  · intro active
    have activeNative := (checked op _ bound).mpr active
    simp [activeNative] at inactive

#print axioms promotion_keeps_complete_frame
#print axioms both_reads_agree
#print axioms checked_native_comparison
#print axioms inactive_at_dispatch

end AriaLocalSviNative
