import JournalRuntimeBoundary

namespace AriaJournalPriorityAdmission

/-- The C++ boundary scans the pending portion of the queue, starting
    with the minimum representable priority. At stable states that
    portion is the entire queue. -/
def checkOrderFrom (priority : A → Int) (previous : Int) : List A → Bool
  | [] => true
  | next :: rest =>
    decide (previous ≤ priority next) && checkOrderFrom priority (priority next) rest

theorem checked_lower_bound {priority : A → Int} {previous : Int} {pending : List A}
    (checked : checkOrderFrom priority previous pending = true) :
    ∀ entry ∈ pending, previous ≤ priority entry := by
  induction pending generalizing previous with
  | nil => simp
  | cons next rest ih =>
    simp only [checkOrderFrom, Bool.and_eq_true, decide_eq_true_eq] at checked
    intro entry member
    rcases List.mem_cons.mp member with same | later
    · exact same ▸ checked.1
    · exact Int.le_trans checked.1 (ih checked.2 _ later)

theorem checked_priority_prefix_exact {priority : A → Int} {best previous : Int}
    {pending : List A} (checked : checkOrderFrom priority previous pending = true)
    (bound : best ≤ previous) :
    pending.takeWhile (fun entry => priority entry == best) =
      pending.filter (fun entry => priority entry == best) := by
  induction pending generalizing previous with
  | nil => rfl
  | cons next rest ih =>
    simp only [checkOrderFrom, Bool.and_eq_true, decide_eq_true_eq] at checked
    by_cases same : priority next = best
    · have tail := ih checked.2 (Int.le_trans bound checked.1)
      simp [List.takeWhile_cons, same, tail]
    · have higher : best < priority next := by omega
      have empty : rest.filter (fun entry => priority entry == best) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro entry member
        have facts := List.mem_filter.mp member
        have later := checked_lower_bound checked.2 entry facts.1
        have earlier := beq_iff_eq.mp facts.2
        omega
      simp [List.takeWhile_cons, same, empty]

/-- At a restored, packed queue, the native scan can stop at the first
    different priority without losing any minimum-priority occurrence. -/
theorem checked_queue_dispatch_exact (priority : A → Int)
    {head : A} {tail : List A}
    (checked : checkOrderFrom priority (priority head) tail = true) :
    head :: tail.takeWhile (fun entry => priority entry == priority head) =
      (head :: tail).filter (fun entry => priority entry == priority head) := by
  simp [checked_priority_prefix_exact checked (Int.le_refl _)]

/-- In a successor, the promoted head is discarded before storage.
    Only the checked pending suffix is supplied to the next dispatch. -/
def pending (executing : Bool) (queue : List A) : List A :=
  if executing then queue.drop 1 else queue

theorem checked_pending_dispatch_exact (priority : A → Int)
    (executing : Bool) (queue : List A) {head : A} {tail : List A}
    (snapshot : pending executing queue = head :: tail)
    (checked : checkOrderFrom priority (priority head) tail = true) :
    head :: tail.takeWhile (fun entry => priority entry == priority head) =
      (pending executing queue).filter (fun entry => priority entry == priority head) := by
  rw [snapshot]
  exact checked_queue_dispatch_exact priority checked

open AriaJournalZeroTime AriaJournalRuntimeBoundary

private theorem timed_tail_is_prefix (priority : A → Nat) (best : Nat)
    (tail : List A) (padding : Nat) :
    scanTimedTail priority best 0 (packed tail padding) =
      (tail.takeWhile (fun entry => priority entry == best)).length := by
  induction tail with
  | nil => cases padding <;> rfl
  | cons next rest ih =>
    change (if (stamp next).arrival = 0 ∧ priority next = best then
      1 + scanTimedTail priority best 0 (packed rest padding) else 0) =
      ((next :: rest).takeWhile (fun entry => priority entry == best)).length
    by_cases same : priority next = best <;>
      simp [stamp, List.takeWhile_cons, same, ih, Nat.add_comm]

/-- At every accepted restored state the generated FTTS per-actor scan
    counts all occurrences of the head's minimum priority. -/
theorem checked_ftts_scan_exact (priority : A → Nat)
    {clock : Int32} {slots : List (Option (Slot A))}
    (runtime : checkSnapshot clock slots = true) :
    clock = 0 ∧
    ((slots = packed ([] : List A) slots.length ∧ scanTimed priority slots = 0) ∨
      ∃ head tail padding, slots = packed (head :: tail) padding ∧
        (checkOrderFrom (fun entry => Int.ofNat (priority entry)) (Int.ofNat (priority head)) tail = true →
          scanTimed priority slots =
            ((head :: tail).filter (fun entry => priority entry == priority head)).length)) := by
  obtain ⟨clockZero, pending, padding, shape⟩ := checked_snapshot runtime
  refine ⟨clockZero, ?_⟩
  subst slots
  cases pending with
  | nil =>
    left
    cases padding <;> simp [packed, scanTimed, List.replicate_succ]
  | cons head tail =>
    right
    refine ⟨head, tail, padding, rfl, ?_⟩
    intro ordered
    have exactPrefix := checked_queue_dispatch_exact (fun entry => Int.ofNat (priority entry)) ordered
    have priorityEq :
        (fun entry => Int.ofNat (priority entry) == Int.ofNat (priority head)) =
          (fun entry => priority entry == priority head) := by
      funext entry
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Int.ofNat.injEq]
    rw [priorityEq] at exactPrefix
    change 1 + scanTimedTail priority (priority head) 0 (packed tail padding) = _
    rw [timed_tail_is_prefix, ← exactPrefix]
    simp [Nat.add_comm]

#print axioms checked_ftts_scan_exact
#print axioms checked_queue_dispatch_exact
#print axioms checked_pending_dispatch_exact

end AriaJournalPriorityAdmission
