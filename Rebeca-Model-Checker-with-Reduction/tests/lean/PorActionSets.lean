import PorSafety

namespace AriaPorActionSets

open AriaCond AriaPorSafety

variable {State Action : Type}

/-- Omitted work is executed before the first retained action. Labels are
    the semantic dispatch identities, including distinct queue occurrences. -/
inductive AvoidsSet (step : Transition State Action) (chosen : Action → Prop) :
    State → State → Prop where
  | refl (s : State) : AvoidsSet step chosen s s
  | snoc {s t u : State} {a : Action} :
      AvoidsSet step chosen s t → ¬ chosen a → step t a u → AvoidsSet step chosen s u

structure PersistentSet (full : Transition State Action) (bad : State → Prop)
    (start : State) (chosen : Action → Prop) : Prop where
  enabled : ∀ {s}, AvoidsSet full chosen start s → ∃ a t, chosen a ∧ full s a t
  commuteBack : ∀ {s t finish a c}, AvoidsSet full chosen start s →
    ¬ chosen a → chosen c → full s a t → full t c finish →
    ∃ next, full s c next ∧ full next a finish
  preservesError : ∀ {s t a}, AvoidsSet full chosen start s →
    chosen a → full s a t → bad s → bad t

/-- Only the first retained member of the error witness is moved. It is
    allowed to depend on the witness, rather than being fixed at source. -/
theorem replay_after_member {full : Transition State Action} {bad : State → Prop}
    {start : State} {chosen : Action → Prop} (cert : PersistentSet full bad start chosen)
    {s finish : State} {n : Nat} (trace : Trace full n s finish) (error : bad finish) :
    AvoidsSet full chosen start s →
    ∃ action next, chosen action ∧ full s action next ∧
      ∃ m ≤ n, ∃ target, Trace full m next target ∧ bad target := by
  induction trace with
  | refl s =>
    intro skipped
    obtain ⟨action, target, selected, step⟩ := cert.enabled skipped
    exact ⟨action, target, selected, step, 0, Nat.le_refl _, target, Trace.refl _,
      cert.preservesError skipped selected step error⟩
  | @cons n s next u action first rest ih =>
    intro skipped
    by_cases keep : chosen action
    · exact ⟨action, next, keep, first, n, Nat.le_succ _, u, rest, error⟩
    · obtain ⟨selected, later, member, step, m, bounded, target, replay, found⟩ :=
        ih error (AvoidsSet.snoc skipped keep first)
      obtain ⟨early, take, other⟩ := cert.commuteBack skipped keep member first step
      exact ⟨selected, early, member, take, m + 1, Nat.succ_le_succ bounded,
        target, Trace.cons other replay, found⟩

structure SetPolicy (full reduced : Transition State Action) (bad : State → Prop) where
  legal : ∀ {s t a}, reduced s a t → full s a t
  rank : State → Nat
  ceiling : Nat
  rank_le : ∀ s, rank s ≤ ceiling
  choose : ∀ s,
    (∀ a t, full s a t → reduced s a t) ∨
    (∃ chosen, PersistentSet full bad s chosen ∧
      ∀ a t, chosen a → full s a t → reduced s a t ∧ rank t < rank s)

def SetPolicy.asReplay {full reduced : Transition State Action} {bad : State → Prop}
    (policy : SetPolicy full reduced bad) : ReplayPolicy full reduced bad where
  legal := policy.legal
  rank := policy.rank
  ceiling := policy.ceiling
  rank_le := policy.rank_le
  choose source := by
    rcases policy.choose source with expand | ⟨chosen, cert, cover⟩
    · exact Or.inl expand
    · apply Or.inr
      intro _ _ trace error
      obtain ⟨action, successor, member, actual, m, bounded, target, replay, reached⟩ :=
        replay_after_member cert trace error (AvoidsSet.refl source)
      obtain ⟨take, lowers⟩ := cover action successor member actual
      exact ⟨action, successor, take, lowers, m, bounded, target, replay, reached⟩

theorem certified_action_set_preserves_errors
    {full reduced : Transition State Action} {bad : State → Prop}
    (policy : SetPolicy full reduced bad) (initial : State) :
    (∃ t, Path (Erase full) initial t ∧ bad t) ↔
    (∃ t, Path (Erase reduced) initial t ∧ bad t) := by
  constructor
  · intro ⟨t, path, error⟩
    obtain ⟨_, trace⟩ := path_has_trace path
    exact replay_policy_reaches_error policy.asReplay trace error
  · intro ⟨t, path, error⟩
    refine ⟨t, ?_, error⟩
    clear error
    induction path with
    | refl => exact Path.refl _
    | cons edge _ ih =>
      obtain ⟨action, step⟩ := edge
      exact Path.cons ⟨action, policy.legal step⟩ ih

#print axioms replay_after_member
#print axioms certified_action_set_preserves_errors

end AriaPorActionSets
