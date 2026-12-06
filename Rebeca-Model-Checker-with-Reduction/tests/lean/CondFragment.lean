/- A first proof for ARIA's false-guard rule in a closed one-message region.
   The rest of the system has an arbitrary (possibly nondeterministic) relation.
   Its steps preserve the queued frame and do not depend on its presence.
   Timing, error observations, and correspondence to the generator are separate. -/
namespace AriaCond

structure State (Outside : Type) where
  outside : Outside
  pending : Option Int

inductive Path {A : Type} (step : A → A → Prop) : A → A → Prop where
  | refl (a : A) : Path step a a
  | cons {a b c : A} : step a b → Path step b c → Path step a c

inductive Full {Outside : Type} (next : Outside → Outside → Prop)
    (guard : Int → Bool) : State Outside → State Outside → Prop where
  | outside {a b : Outside} (frame : Option Int) :
      next a b → Full next guard ⟨a, frame⟩ ⟨b, frame⟩
  | consume (a : Outside) (arg : Int) :
      guard arg = false → Full next guard ⟨a, some arg⟩ ⟨a, none⟩

-- The tested reduction consumes an inactive frame before outside work.
inductive Reduced {Outside : Type} (next : Outside → Outside → Prop)
    (guard : Int → Bool) : State Outside → State Outside → Prop where
  | outside {a b : Outside} :
      next a b → Reduced next guard ⟨a, none⟩ ⟨b, none⟩
  | consume (a : Outside) (arg : Int) :
      guard arg = false → Reduced next guard ⟨a, some arg⟩ ⟨a, none⟩

theorem false_guard_diamond {Outside : Type} {next : Outside → Outside → Prop}
    {guard : Int → Bool} {a b : Outside} {arg : Int}
    (inactive : guard arg = false) (other : next a b) :
    (Full next guard ⟨a, some arg⟩ ⟨a, none⟩ ∧
     Full next guard ⟨a, none⟩ ⟨b, none⟩) ∧
    (Full next guard ⟨a, some arg⟩ ⟨b, some arg⟩ ∧
     Full next guard ⟨b, some arg⟩ ⟨b, none⟩) :=
  ⟨⟨Full.consume a arg inactive, Full.outside none other⟩,
   ⟨Full.outside (some arg) other, Full.consume b arg inactive⟩⟩

theorem project_full {Outside : Type} {next : Outside → Outside → Prop}
    {guard : Int → Bool} {s t : State Outside} (run : Path (Full next guard) s t) :
    Path next s.outside t.outside := by
  induction run with
  | refl s => exact Path.refl s.outside
  | cons edge _ ih =>
    cases edge with
    | outside _ other => exact Path.cons other ih
    | consume _ _ _ => exact ih

theorem lift_outside {Outside : Type} {next : Outside → Outside → Prop}
    {guard : Int → Bool} {a b : Outside} (run : Path next a b) :
    Path (Reduced next guard) ⟨a, none⟩ ⟨b, none⟩ := by
  induction run with
  | refl a => exact Path.refl (State.mk a none)
  | cons step _ ih => exact Path.cons (Reduced.outside step) ih

theorem reduced_is_full {Outside : Type} {next : Outside → Outside → Prop}
    {guard : Int → Bool} {s t : State Outside} (run : Path (Reduced next guard) s t) :
    Path (Full next guard) s t := by
  induction run with
  | refl s => exact Path.refl s
  | cons edge _ ih =>
    cases edge with
    | outside other => exact Path.cons (Full.outside none other) ih
    | consume a arg inactive => exact Path.cons (Full.consume a arg inactive) ih

/-- An error determined entirely by the outside state is reachable in the full
    system iff it is reachable when the inactive message is consumed first. -/
theorem preserves_outside_errors {Outside : Type} (next : Outside → Outside → Prop)
    (guard : Int → Bool) (bad : Outside → Prop) (start : Outside) (arg : Int)
    (inactive : guard arg = false) :
    (∃ t, Path (Full next guard) ⟨start, some arg⟩ t ∧ bad t.outside) ↔
    (∃ t, Path (Reduced next guard) ⟨start, some arg⟩ t ∧ bad t.outside) := by
  constructor
  · intro ⟨t, run, error⟩
    exact ⟨⟨t.outside, none⟩,
      Path.cons (Reduced.consume start arg inactive) (lift_outside (project_full run)), error⟩
  · intro ⟨t, run, error⟩
    exact ⟨t, reduced_is_full run, error⟩

#print axioms false_guard_diamond
#print axioms preserves_outside_errors

end AriaCond
