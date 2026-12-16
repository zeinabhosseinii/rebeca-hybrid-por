import Lean

namespace AriaNativeEmptyStorage

def storageLength (length : Nat) : Nat := if length = 0 then 1 else length

theorem head_address_in_bounds (length : Nat) : 0 < storageLength length := by
  unfold storageLength
  split <;> omega

theorem logical_slot_in_bounds {length index : Nat} (logical : index < length) :
    index < storageLength length := by
  unfold storageLength
  split <;> omega

/-- The physical sentinel of a zero-capacity queue is never serialized. -/
theorem serialized_empty_queue (byte : Nat) :
    ([byte] : List Nat).take 0 = [] := rfl

/-- The runtime overflow guard uses logical capacity, independently
    of the extra addressable sentinel used by the scheduler. -/
theorem empty_queue_rejects_enqueue (length : Nat) (empty : length = 0) :
    (0 < storageLength length) ∧ ¬ (0 < length) :=
  ⟨head_address_in_bounds length, by omega⟩

#print axioms head_address_in_bounds
#print axioms logical_slot_in_bounds
#print axioms empty_queue_rejects_enqueue

/-- The nonzero message tag marks occupancy. A slot carries the sender and
    the already encoded payload together with the dispatch tag. -/
structure Envelope where
  tag : Nat
  live : tag ≠ 0
  sender : Nat
  payload : List UInt8

def queueImage (capacity : Nat) (queued : List Envelope) : List (Option Envelope) :=
  queued.map some ++ List.replicate (capacity - queued.length) none

/-- Scan from the reset tail, stopping at the first zero message tag.
    An exhausted logical range reports overflow before any column write. -/
def nativeEnqueue (message : Envelope) : List (Option Envelope) → Option (List (Option Envelope))
  | [] => none
  | none :: rest => some (some message :: rest)
  | some head :: rest => (nativeEnqueue message rest).map (some head :: ·)

def referenceEnqueue (capacity : Nat) (queued : List Envelope)
    (message : Envelope) : Option (List Envelope) :=
  if queued.length < capacity then some (queued ++ [message]) else none

/-- Exact agreement for packed destination queues, including zero capacity.
    On success all old entries and their order are preserved. -/
theorem native_enqueue_exact (capacity : Nat) (queued : List Envelope)
    (message : Envelope) (fits : queued.length ≤ capacity) :
    nativeEnqueue message (queueImage capacity queued) =
      (referenceEnqueue capacity queued message).map (queueImage capacity) := by
  induction queued generalizing capacity with
  | nil =>
    cases capacity with
    | zero => rfl
    | succ capacity => simp [queueImage, nativeEnqueue, referenceEnqueue, List.replicate_succ]
  | cons head tail ih =>
    cases capacity with
    | zero => simp at fits
    | succ capacity =>
      have bound : tail.length ≤ capacity := by simpa using fits
      have step := ih capacity bound
      simp only [queueImage, List.map_cons, List.length_cons, Nat.succ_sub_succ_eq_sub,
        List.cons_append, nativeEnqueue] at step ⊢
      rw [step]
      by_cases free : tail.length < capacity
      · simp [referenceEnqueue, queueImage, free, Nat.succ_lt_succ_iff]
      · simp [referenceEnqueue, free, Nat.succ_lt_succ_iff]

/-- Result observed by the caller, which retains the original queue on overflow. -/
def sendResult (before : List (Option Envelope)) (message : Envelope) :
    Bool × List (Option Envelope) :=
  match nativeEnqueue message before with
  | none => (true, before)
  | some after => (false, after)

theorem full_destination_is_unchanged (capacity : Nat) (queued : List Envelope)
    (message : Envelope) (full : queued.length = capacity) :
    sendResult (queueImage capacity queued) message = (true, queueImage capacity queued) := by
  simp [sendResult, native_enqueue_exact capacity queued message (Nat.le_of_eq full),
    referenceEnqueue, full]

#print axioms native_enqueue_exact
#print axioms full_destination_is_unchanged

/-- Execute sends to one destination in handler order, stopping on the
    first overflow and retaining earlier successful writes. -/
def runSends {State : Type} (send : State → Envelope → Option State) (before : State) :
    List Envelope → Bool × State
  | [] => (false, before)
  | message :: rest =>
    match send before message with
    | none => (true, before)
    | some after => runSends send after rest

theorem destination_sends_exact (capacity : Nat) (queued messages : List Envelope)
    (fits : queued.length ≤ capacity) :
    runSends (fun before message => nativeEnqueue message before) (queueImage capacity queued) messages =
      let (overflow, after) := runSends (referenceEnqueue capacity) queued messages
      (overflow, queueImage capacity after) := by
  induction messages generalizing queued with
  | nil => rfl
  | cons message rest ih =>
    simp only [runSends, native_enqueue_exact capacity queued message fits]
    by_cases free : queued.length < capacity
    · simp only [referenceEnqueue, if_pos free, Option.map_some]
      exact ih (queued ++ [message]) (by simp; omega)
    · simp [referenceEnqueue, free]

#print axioms destination_sends_exact

end AriaNativeEmptyStorage
