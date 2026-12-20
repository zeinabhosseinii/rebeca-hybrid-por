import JournalZeroTime

namespace AriaJournalRuntimeBoundary

open AriaJournalZeroTime AriaTimedJournalProof

def checkStamp (slot : Slot A) : Bool :=
  (slot.arrival == 0) && (slot.deadline == 2147483647)

def checkSlots : Bool → List (Option (Slot A)) → Bool
  | _, [] => true
  | _, none :: rest => checkSlots true rest
  | seenEmpty, some slot :: rest => !seenEmpty && checkStamp slot && checkSlots false rest

def checkSnapshot (clock : Int32) (slots : List (Option (Slot A))) : Bool :=
  (clock == 0) && checkSlots false slots

theorem checked_stamp {slot : Slot A} (accepted : checkStamp slot = true) :
    slot = stamp slot.message := by
  cases slot with
  | mk message arrival deadline =>
    simp [checkStamp, Bool.and_eq_true, beq_iff_eq] at accepted
    simp [stamp, accepted.1, accepted.2]

private theorem checked_empty_suffix {slots : List (Option (Slot A))}
    (accepted : checkSlots true slots = true) : slots = List.replicate slots.length none := by
  induction slots with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | none =>
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact ih (by simpa only [checkSlots] using accepted)
    | some value => simp [checkSlots] at accepted

private theorem checked_queue {slots : List (Option (Slot A))}
    (accepted : checkSlots false slots = true) : ∃ messages padding, slots = packed messages padding := by
  induction slots with
  | nil => exact ⟨[], 0, rfl⟩
  | cons head rest ih =>
    cases head with
    | none =>
      have suffix := checked_empty_suffix (by simpa only [checkSlots] using accepted)
      exact ⟨[], rest.length + 1, by simpa [packed, List.replicate_succ] using congrArg (List.cons none) suffix⟩
    | some entry =>
      have facts : checkStamp entry = true ∧ checkSlots false rest = true := by
        simpa [checkSlots, Bool.and_eq_true] using accepted
      obtain ⟨messages, padding, shape⟩ := ih facts.2
      refine ⟨entry.message :: messages, padding, ?_⟩
      change some entry :: rest = some (stamp entry.message) :: packed messages padding
      rw [← checked_stamp facts.1, shape]

theorem checked_snapshot {clock : Int32} {slots : List (Option (Slot A))}
    (accepted : checkSnapshot clock slots = true) :
    clock = 0 ∧ ∃ messages padding, slots = packed messages padding := by
  simp only [checkSnapshot, Bool.and_eq_true, beq_iff_eq] at accepted
  exact ⟨accepted.1, checked_queue accepted.2⟩

/-- An accepted queue supplies the occupied prefix required by the
    untimed selector, as well as the zero clock. -/
theorem checked_scheduler_slots (priority : A → Nat)
    (accepted : checkSnapshot clock slots = true) :
    clock = 0 ∧ ∃ messages padding, slots = packed messages padding ∧
      scanTimed priority slots =
        AriaUntimedNative.scanPacked priority (messages.map some ++ List.replicate padding none) := by
  obtain ⟨clockOK, messages, padding, shape⟩ := checked_snapshot accepted
  exact ⟨clockOK, messages, padding, shape, by rw [shape]; exact slots_exact priority messages padding⟩

theorem checked_dispatch (select : SelectLayouts) (candidate : Candidate lookup S)
    (slot : Slot A) (accepted : checkSnapshot candidate.clock [some slot] = true)
    (deadline : candidate.deadline = slot.deadline) :
    nativeDispatch select candidate = referenceBody candidate.body := by
  have facts : candidate.clock = 0 ∧ checkStamp slot = true := by
    simpa [checkSnapshot, checkSlots, Bool.and_eq_true, beq_iff_eq] using accepted
  refine zero_time_dispatch select candidate facts.1 ?_
  rw [deadline, checked_stamp facts.2]
  rfl

#print axioms checked_scheduler_slots
#print axioms checked_dispatch

end AriaJournalRuntimeBoundary
