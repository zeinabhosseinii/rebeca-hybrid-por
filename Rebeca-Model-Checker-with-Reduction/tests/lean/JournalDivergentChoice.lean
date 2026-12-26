import JournalHandlerControl

namespace AriaJournalDivergentChoice

open AriaJournalHandlerControl AriaTimedJournalProof

def lookup : String → Option AriaResolvedSend.Binding := fun _ => none

def spin : Body lookup Nat :=
  .loop (fun _ => .ok true) (.primitive fun _ => .terminal (.advance 0))

def handler : Body lookup Nat :=
  .seq (.primitive fun _ => .choose (.terminal (.advance 0)) (.terminal (.advance 1)))
    (.seq (.branch (fun route => .ok (route == 0)) spin
      (.primitive fun route => .terminal (.advance route)))
      (.primitive fun _ => .terminal (.fault .assertion)))

theorem spin_has_no_bounded_outcome (budget source : Nat) :
    execute referenceBody budget spin source = [] := by
  induction budget generalizing source with
  | zero => rfl
  | succ budget ih =>
    cases budget with
    | zero => rfl
    | succ budget =>
      change execute referenceBody (budget + 2) spin source = []
      simp only [spin, execute, referenceBody, List.flatMap_cons, List.flatMap_nil,
        afterSuccess, List.append_nil]
      exact ih 0

theorem spin_has_no_finite_outcome (source : Nat) (result : Outcome Nat) :
    ¬ Finite spin source result := by
  intro run
  obtain ⟨bound, ready⟩ := finite_complete run
  have item := ready bound (Nat.le_refl _)
  rw [spin_has_no_bounded_outcome] at item
  exact List.not_mem_nil item

theorem sibling_reaches_assertion : Finite handler 0 (.fault .assertion) :=
  finite_sound 5 (by decide)

#print axioms spin_has_no_finite_outcome
#print axioms sibling_reaches_assertion

end AriaJournalDivergentChoice
