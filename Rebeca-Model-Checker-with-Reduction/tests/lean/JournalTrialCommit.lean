import PorActionSets

namespace AriaJournalTrialCommit

open AriaCond (Path)
open AriaPorSafety AriaPorActionSets

structure Trial (State Action : Type) where
  chosen : Action → Bool
  staged : List (Action × State)
  allows : Action × State → Bool

variable {State Action : Type}

def Trial.passes (trial : Trial State Action) : Bool :=
  trial.staged.all trial.allows

def publish (complete : List (Action × State)) (trial : Option (Trial State Action)) :
    List (Action × State) :=
  match trial with
  | none => complete
  | some attempt => if attempt.passes then attempt.staged else complete

theorem rejected_batch_uses_complete (complete : List (Action × State))
    (trial : Trial State Action) {outcome : Action × State}
    (staged : outcome ∈ trial.staged) (rejected : trial.allows outcome = false) :
    publish complete (some trial) = complete := by
  have failed : trial.passes ≠ true := by
    intro passed
    have allowed := List.all_eq_true.mp passed outcome staged
    simp [rejected] at allowed
  simp [publish, failed]

/-- An outcome cannot be published merely because it was staged before
    an outcome that failed the proviso. -/
theorem rejected_batch_has_no_extra_edges (complete : List (Action × State))
    (trial : Trial State Action) {outcome : Action × State}
    (staged : outcome ∈ trial.staged) (rejected : trial.allows outcome = false)
    (edge : Action × State) :
    edge ∈ publish complete (some trial) ↔ edge ∈ complete := by
  rw [rejected_batch_uses_complete complete trial staged rejected]

def relation (rows : State → List (Action × State)) : Transition State Action :=
  fun source action target => (action, target) ∈ rows source

def selected (complete : List (Action × State)) (trial : Trial State Action) :
    List (Action × State) :=
  complete.filter fun edge => trial.chosen edge.1

def publishRows (complete : State → List (Action × State))
    (proposed : State → Option (Trial State Action)) : State → List (Action × State) :=
  fun source => publish (complete source) (proposed source)

/-- The scheduler only has to certify commits. Failed trials contribute
    the complete reference row with no additional transitions. -/
theorem checked_batches_preserve_errors
    (complete : State → List (Action × State))
    (proposed : State → Option (Trial State Action))
    (bad : State → Prop) (rank : State → Nat) (ceiling : Nat)
    (bounded : ∀ s, rank s ≤ ceiling)
    (certificate : ∀ s trial, proposed s = some trial → trial.passes = true →
      trial.staged = selected (complete s) trial ∧
      PersistentSet (relation complete) bad s (fun a => trial.chosen a = true) ∧
      ∀ a t, (a, t) ∈ trial.staged → rank t < rank s)
    (initial : State) :
    (∃ t, Path (Erase (relation complete)) initial t ∧ bad t) ↔
      ∃ t, Path (Erase (relation (publishRows complete proposed))) initial t ∧ bad t := by
  apply certified_action_set_preserves_errors ?_ initial
  refine ⟨?_, rank, ceiling, bounded, ?_⟩
  · intro s t a edge
    change (a, t) ∈ publish (complete s) (proposed s) at edge
    change (a, t) ∈ complete s
    cases decision : proposed s with
    | none => simpa [publish, decision] using edge
    | some trial =>
      by_cases good : trial.passes = true
      · have row := (certificate s trial decision good).1
        simp only [publish, decision, good, if_true, row, selected, List.mem_filter] at edge
        exact edge.1
      · simpa [publish, decision, good] using edge
  · intro s
    cases decision : proposed s with
    | none =>
      exact Or.inl (fun _ _ edge => by simpa [relation, publishRows, publish, decision] using edge)
    | some trial =>
      by_cases good : trial.passes = true
      · obtain ⟨row, persistent, lowers⟩ := certificate s trial decision good
        apply Or.inr
        refine ⟨(fun a => trial.chosen a = true), persistent, ?_⟩
        intro a t chosen edge
        have retained : (a, t) ∈ trial.staged := by
          rw [row]
          exact List.mem_filter.mpr ⟨edge, chosen⟩
        exact ⟨by simpa [relation, publishRows, publish, decision, good] using retained,
          lowers a t retained⟩
      · exact Or.inl (fun _ _ edge => by
          simpa [relation, publishRows, publish, decision, good] using edge)

#print axioms rejected_batch_has_no_extra_edges
#print axioms checked_batches_preserve_errors

end AriaJournalTrialCommit
