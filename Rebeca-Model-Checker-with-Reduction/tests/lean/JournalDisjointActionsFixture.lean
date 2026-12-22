import JournalDisjointActions

namespace AriaJournalDisjointActionsFixture

open AriaJournalDisjointActions AriaTimedJournalProof AriaPorSafety
open AriaCond (Path)

def good : Local Bool Unit :=
  fun done _ result => done = false ∧ result = .advance true

def badActor : Local Unit Unit :=
  fun _ _ result => result = .fault .assertion

def reduced : Transition (Node Bool Unit) (Unit ⊕ Unit) :=
  fun source action target =>
    Step good badActor source action target ∧
      (source = .live (false, ()) → ∃ a, action = .inl a)

def rank : Node Bool Unit → Nat
  | .live (false, _) => 1
  | _ => 0

def assertion (reason : Failure) : Prop := reason = .assertion

theorem chooses_good_before_bad :
    (∃ t, Path (Erase (Step good badActor)) (.live (false, ())) t ∧ bad assertion t) ↔
      ∃ t, Path (Erase reduced) (.live (false, ())) t ∧ bad assertion t := by
  apply disjoint_policy_preserves_faults good badActor reduced rank 1
  · intro s
    cases s with
    | observed reason => simp [rank]
    | live config =>
      obtain ⟨done, ⟨⟩⟩ := config
      cases done <;> decide
  · intro _ _ _ edge
    exact edge.1
  · intro done r
    cases r
    cases done with
    | false =>
      apply Or.inr
      refine ⟨⟨(), true, rfl, rfl⟩, ?_⟩
      intro a t step
      refine ⟨⟨step, fun _ => ⟨a, rfl⟩⟩, ?_⟩
      cases step with
      | leftAdvance effect =>
        obtain ⟨_, same⟩ := effect
        cases same
        decide
      | leftFault effect =>
        have impossible := effect.2
        cases impossible
    | true =>
      apply Or.inl
      intro a t step
      exact ⟨step, fun impossible => by cases impossible⟩

example : ∃ t, Path (Erase reduced) (.live (false, ())) t ∧ bad assertion t :=
  chooses_good_before_bad.mp ⟨.observed .assertion,
    .cons ⟨.inr (), .rightFault rfl⟩ (.refl _), rfl⟩

end AriaJournalDisjointActionsFixture
