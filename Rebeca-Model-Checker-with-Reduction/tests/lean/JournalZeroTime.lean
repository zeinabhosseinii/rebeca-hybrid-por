import UntimedNativeBridge
import TimedJournalProof

namespace AriaJournalZeroTime

open AriaUntimedNative AriaTimedJournalProof

structure Slot (A : Type) where
  message : A
  arrival : Int32
  deadline : Int32

def stamp (message : A) : Slot A := ⟨message, 0, 2147483647⟩

def packed (pending : List A) (padding : Nat) : List (Option (Slot A)) :=
  pending.map (some ∘ stamp) ++ List.replicate padding none

def scanTimedTail (priority : A → Nat) (headPriority : Nat) (headTime : Int32) :
    List (Option (Slot A)) → Nat
  | some next :: rest =>
      if next.arrival = headTime ∧ priority next.message = headPriority then
        1 + scanTimedTail priority headPriority headTime rest
      else 0
  | _ => 0

def scanTimed (priority : A → Nat) : List (Option (Slot A)) → Nat
  | some head :: rest => 1 + scanTimedTail priority (priority head.message) head.arrival rest
  | _ => 0

private theorem tail_exact (priority : A → Nat) (headPriority : Nat)
    (pending : List A) (padding : Nat) :
    scanTimedTail priority headPriority 0 (packed pending padding) =
      scanTail priority headPriority (pending.map some ++ List.replicate padding none) := by
  induction pending with
  | nil => cases padding <;> rfl
  | cons first rest ih =>
    change (if (stamp first).arrival = 0 ∧ priority first = headPriority then
      1 + scanTimedTail priority headPriority 0 (packed rest padding) else 0) =
      (if priority first = headPriority then
        1 + scanTail priority headPriority (rest.map some ++ List.replicate padding none) else 0)
    simp [stamp, ih]

/-- The FTTS alternative loop tests both arrival and priority. For queues
    containing only zero-time sends, exactly the untimed prefix is selected,
    for any capacity padding and order of messages. -/
theorem slots_exact (priority : A → Nat) (pending : List A) (padding : Nat) :
    scanTimed priority (packed pending padding) =
      scanPacked priority (pending.map some ++ List.replicate padding none) := by
  cases pending with
  | nil => cases padding <;> rfl
  | cons first rest =>
    change 1 + scanTimedTail priority (priority first) 0 (packed rest padding) =
      1 + scanTail priority (priority first) (rest.map some ++ List.replicate padding none)
    rw [tail_exact]

theorem zero_time_dispatch (select : SelectLayouts) (slot : Candidate lookup S)
    (ready : slot.clock = 0) (unlimited : slot.deadline = 2147483647) :
    nativeDispatch select slot = referenceBody slot.body := by
  rw [dispatch_exact]
  simp [referenceDispatch, ready, unlimited]

/-- The native actor readiness guard combines occupation, clock and
    actor priority. In the zero-time fragment the clock contributes no
    additional eligibility restriction. -/
def ready (occupied : Bool) (now arrival schedulerTime : Int32) (priority best : Int32) : Bool :=
  occupied && decide (max now arrival ≤ schedulerTime) && (priority == best)

theorem ready_exact (occupied : Bool) (priority best : Int32) :
    ready occupied 0 0 0 priority best = (occupied && (priority == best)) := by
  have zero : max (0 : Int32) 0 ≤ 0 := by decide
  simp [ready, zero]

theorem zero_waiting_time (select : SelectLayouts) (resume : Int → Handler lookup S) :
    nativeBody select (.waitingTime 0 0 resume) = referenceBody (resume 0) := by
  rw [body_exact]
  change (match AriaNativeCheckedIntOps.reference .subtract 0 0 with
    | .ok result => referenceBody (resume result)
    | .error _ => [.fault .clockOverflow]) = referenceBody (resume 0)
  have zero : AriaNativeCheckedIntOps.reference .subtract 0 0 = .ok 0 := by rfl
  rw [zero]

/-- Select a scalar element before performing checked arithmetic. The
    outer option represents the array bounds check, and the inner result
    distinguishes arithmetic overflow from a successful update. -/
theorem indexed_update_exact (cells : List Int32) (index : Nat) (returnOld : Bool)
    (op : AriaNativeCheckedIntOps.Op) (right : Int32) :
    (cells[index]?.map fun old =>
      (AriaNativeCheckedIntOps.executeUpdate returnOld op old right).map
        (fun (stored, result) => (stored.toInt, result.toInt))) =
    ((cells.map Int32.toInt)[index]?.map fun old =>
      AriaNativeCheckedIntOps.referenceUpdate returnOld op old right.toInt) := by
  rw [List.getElem?_map]
  cases cells[index]? with
  | none => rfl
  | some old =>
    exact congrArg some (AriaNativeCheckedIntOps.update_matches_reference returnOld op old right)

#print axioms slots_exact
#print axioms zero_time_dispatch
#print axioms indexed_update_exact

end AriaJournalZeroTime
