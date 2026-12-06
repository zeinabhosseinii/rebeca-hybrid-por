import PorSafety

/- Instantiate the generic certified POR theorem with the product model
   of a closed inactive message region. True guards do not trigger this
   policy; the state takes its full set of modeled steps. -/
namespace AriaCondPolicy

open AriaCond AriaPorSafety

variable {Outside : Type}

inductive Label where
  | outside | consume

inductive FullStep (next : Outside → Outside → Prop) (guard : Int → Bool) :
    State Outside → Label → State Outside → Prop where
  | outside {a b : Outside} (frame : Option Int) :
      next a b → FullStep next guard ⟨a, frame⟩ .outside ⟨b, frame⟩
  | consume (a : Outside) (arg : Int) :
      guard arg = false → FullStep next guard ⟨a, some arg⟩ .consume ⟨a, none⟩

def ActiveOrEmpty (guard : Int → Bool) (state : State Outside) : Prop :=
  match state.pending with
  | none => True
  | some arg => guard arg ≠ false

def CondStep (next : Outside → Outside → Prop) (guard : Int → Bool)
    (s : State Outside) (label : Label) (t : State Outside) : Prop :=
  FullStep next guard s label t ∧ (label = .consume ∨ ActiveOrEmpty guard s)

def rank (state : State Outside) : Nat :=
  match state.pending with
  | none => 0
  | some _ => 1

theorem avoiding_consumption_keeps_argument {next : Outside → Outside → Prop}
    {guard : Int → Bool} {s t : State Outside}
    (path : Avoids (FullStep next guard) .consume s t) : t.pending = s.pending := by
  induction path with
  | refl => rfl
  | snoc _ different step ih =>
    cases step with
    | outside => exact ih
    | consume => exact (different rfl).elim

theorem consume_is_persistent (next : Outside → Outside → Prop) (guard : Int → Bool)
    (bad : Outside → Prop) (start : Outside) (arg : Int) (inactive : guard arg = false) :
    PersistentChoice (FullStep next guard) (fun s => bad s.outside) ⟨start, some arg⟩ .consume := by
  constructor
  · intro s avoided
    have remaining := avoiding_consumption_keeps_argument avoided
    cases s with
    | mk outside pending =>
      change pending = some arg at remaining
      subst pending
      exact ⟨⟨outside, none⟩, FullStep.consume outside arg inactive⟩
  · intro _ _ _ _ _ different other later
    cases other with
    | outside frame outsideMove =>
      cases later with
      | consume _ arg inactive =>
        exact ⟨_, FullStep.consume _ arg inactive, FullStep.outside none outsideMove⟩
    | consume => exact (different rfl).elim
  · intro _ _ _ take error
    cases take
    exact error

def condPolicy (next : Outside → Outside → Prop) (guard : Int → Bool) (bad : Outside → Prop) :
    Policy (FullStep next guard) (CondStep next guard) (fun s => bad s.outside) where
  legal := And.left
  rank := rank
  ceiling := 1
  rank_le := by
    intro state
    cases state with
    | mk outside pending => cases pending <;> simp [rank]
  choose := by
    intro s
    cases s with
    | mk outside pending =>
      cases pending with
      | none =>
        exact Or.inl (fun _ _ step => ⟨step, Or.inr True.intro⟩)
      | some argument =>
        by_cases inactive : guard argument = false
        · apply Or.inr
          refine ⟨.consume, consume_is_persistent next guard bad outside argument inactive, ?_⟩
          intro target step
          cases step with
          | consume => exact ⟨⟨FullStep.consume _ _ inactive, Or.inl rfl⟩, by simp [rank]⟩
        · exact Or.inl (fun _ _ step => ⟨step, Or.inr inactive⟩)

theorem cond_policy_preserves_errors (next : Outside → Outside → Prop) (guard : Int → Bool)
    (bad : Outside → Prop) (start : State Outside) :
    (∃ t, Path (Erase (FullStep next guard)) start t ∧ bad t.outside) ↔
    (∃ t, Path (Erase (CondStep next guard)) start t ∧ bad t.outside) :=
  certified_por_preserves_errors (condPolicy next guard bad) start

#print axioms consume_is_persistent
#print axioms cond_policy_preserves_errors

end AriaCondPolicy
