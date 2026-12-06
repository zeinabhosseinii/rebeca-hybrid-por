import ClosedRegion

/- Deadlock is a global property of enabled steps. We relate it to
   the outside relation only after justifying the extra consume step. -/
namespace AriaCondDeadlock

open AriaClosedRegion AriaCond

variable {Actor Outside : Type}

def Deadlocked {S : Type} (step : S → S → Prop) (s : S) : Prop :=
  ∀ t, ¬ step s t

theorem reduced_deadlock_with_empty_queue
    {next : Outside → Outside → Prop} {guard : Int → Bool} {a : Outside} :
    Deadlocked (Reduced next guard) ⟨a, none⟩ ↔ Deadlocked next a := by
  constructor
  · intro dead b step
    exact dead ⟨b, none⟩ (Reduced.outside step)
  · intro dead _ step
    cases step with
    | outside run => exact dead _ run

theorem concrete_deadlock_with_empty_queue {maySend : Actor → Actor → Prop}
    {receiver : Actor} {outsideStep : Actor → Outside → Outside → Prop}
    {guard : Int → Bool} {active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop}
    {a : Outside} :
    Deadlocked (Step maySend receiver outsideStep (guardedHandler guard active)) ⟨a, []⟩ ↔
      Deadlocked (OutsideNext maySend receiver outsideStep) a := by
  constructor
  · intro dead b run
    have lifted := encode_full_step (receiver := receiver) (active := active)
      (AriaCond.Full.outside (guard := guard) none run)
    exact dead ⟨b, []⟩ lifted
  · intro dead _ step
    cases step with
    | external external work _ => exact dead _ ⟨_, external, work⟩

theorem outside_deadlock_of_concrete {maySend : Actor → Actor → Prop}
    {receiver : Actor} {outsideStep : Actor → Outside → Outside → Prop}
    {guard : Int → Bool} {active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop}
    {s : AriaCond.State Outside}
    (stuck : Deadlocked (Step maySend receiver outsideStep (guardedHandler guard active))
      (encode receiver s)) : Deadlocked (OutsideNext maySend receiver outsideStep) s.outside := by
  intro b work
  have move : AriaCond.Full (OutsideNext maySend receiver outsideStep) guard s ⟨b, s.pending⟩ := by
    cases s
    exact AriaCond.Full.outside _ work
  exact stuck _ (encode_full_step move)

/-- In this closed fragment, forcing consumption of one false frame
    preserves the existence of a globally deadlocked configuration. -/
theorem closed_region_preserves_deadlock
    (maySend : Actor → Actor → Prop) (receiver : Actor)
    (outsideStep : Actor → Outside → Outside → Prop)
    (guard : Int → Bool) (active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop)
    (start : Outside) (arg : Int) (inactive : guard arg = false) :
    (∃ t, Path (Step maySend receiver outsideStep (guardedHandler guard active))
        ⟨start, [⟨receiver, arg⟩]⟩ t ∧
        Deadlocked (Step maySend receiver outsideStep (guardedHandler guard active)) t) ↔
    (∃ t, Path (Reduced (OutsideNext maySend receiver outsideStep) guard) ⟨start, some arg⟩ t ∧
      Deadlocked (Reduced (OutsideNext maySend receiver outsideStep) guard) t) := by
  constructor
  · intro ⟨target, path, stuck⟩
    obtain ⟨abstractTarget, abstractPath, equal⟩ :=
      reflect_inactive_path inactive path ⟨start, some arg⟩ rfl (Or.inr rfl)
    rw [← equal] at stuck
    have outsideStuck := outside_deadlock_of_concrete stuck
    exact ⟨⟨abstractTarget.outside, none⟩, Path.cons (Reduced.consume start arg inactive)
      (lift_outside (project_full abstractPath)), reduced_deadlock_with_empty_queue.mpr outsideStuck⟩
  · intro ⟨target, path, stuck⟩
    cases target with
    | mk outside pending =>
      cases pending with
      | none =>
        exact ⟨⟨outside, []⟩, encode_full_path (reduced_is_full path),
          concrete_deadlock_with_empty_queue.mpr (reduced_deadlock_with_empty_queue.mp stuck)⟩
      | some argument =>
        -- No transition writes a pending frame; a reachable pending
        -- frame is the original one, and that frame can be consumed.
        have same : argument = arg := by
          have preserved {s t : AriaCond.State Outside}
              (p : Path (Reduced (OutsideNext maySend receiver outsideStep) guard) s t) :
              ∀ x, t.pending = some x → s.pending = some x := by
            induction p with
            | refl => intro _ h; exact h
            | cons step _ ih =>
              intro x arrives
              have prev := ih x arrives
              cases step <;> simp at prev
          exact (Option.some.inj (preserved path argument rfl)).symm
        subst argument
        exact (stuck ⟨outside, none⟩ (Reduced.consume outside arg inactive)).elim

#print axioms closed_region_preserves_deadlock

end AriaCondDeadlock
