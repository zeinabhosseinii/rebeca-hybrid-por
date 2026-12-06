import CondFragment

/- The checked fragment for the closed-region COND rule. A send graph
   overapproximates runtime sends. Outside handlers work on the outside
   component, and their attempted sends into the region must follow that
   graph. The bounds on constructors and handlers are certificate inputs. -/
namespace AriaClosedRegion

variable {Actor Outside : Type}

inductive InRegion (maySend : Actor → Actor → Prop) (receiver : Actor) : Actor → Prop where
  | receiver : InRegion maySend receiver receiver
  | predecessor {sender target : Actor} :
      maySend sender target → InRegion maySend receiver target → InRegion maySend receiver sender

structure Frame (Actor : Type) where
  target : Actor
  argument : Int

def RegionSends (maySend : Actor → Actor → Prop) (receiver source : Actor)
    (frames : List (Frame Actor)) : Prop :=
  ∀ frame ∈ frames, maySend source frame.target ∧ InRegion maySend receiver frame.target

theorem no_incoming_from_outside {maySend : Actor → Actor → Prop}
    {receiver source : Actor} {frames : List (Frame Actor)}
    (external : ¬ InRegion maySend receiver source)
    (sends : RegionSends maySend receiver source frames) : frames = [] := by
  cases frames with
  | nil => rfl
  | cons frame tail =>
    have ⟨edge, inside⟩ := sends frame (by simp)
    exact (external (InRegion.predecessor edge inside)).elim

structure Configuration (Actor Outside : Type) where
  outside : Outside
  frames : List (Frame Actor)

-- A region step consumes one frame and can update the outside component.
-- Its outgoing frames below include only messages addressed into the region.
inductive Step (maySend : Actor → Actor → Prop) (receiver : Actor)
    (outsideStep : Actor → Outside → Outside → Prop)
    (handler : Frame Actor → Outside → Outside → List (Frame Actor) → Prop) :
    Configuration Actor Outside → Configuration Actor Outside → Prop where
  | external {source : Actor} {a b : Outside} {frames emitted : List (Frame Actor)} :
      ¬ InRegion maySend receiver source →
      outsideStep source a b →
      RegionSends maySend receiver source emitted →
      Step maySend receiver outsideStep handler ⟨a, frames⟩ ⟨b, frames ++ emitted⟩
  | internal {a b : Outside} {frame : Frame Actor} {tail emitted : List (Frame Actor)} :
      InRegion maySend receiver frame.target →
      handler frame a b emitted →
      Step maySend receiver outsideStep handler ⟨a, frame :: tail⟩ ⟨b, tail ++ emitted⟩

theorem one_frame_step {maySend : Actor → Actor → Prop} {receiver : Actor}
    {outsideStep : Actor → Outside → Outside → Prop}
    {handler : Frame Actor → Outside → Outside → List (Frame Actor) → Prop}
    (bounded : ∀ frame a b emitted, InRegion maySend receiver frame.target →
      handler frame a b emitted → emitted.length ≤ 1)
    {s t : Configuration Actor Outside} (step : Step maySend receiver outsideStep handler s t)
    (before : s.frames.length ≤ 1) : t.frames.length ≤ 1 := by
  cases step with
  | external external _ sends =>
    simp [no_incoming_from_outside external sends] at *
    exact before
  | internal inside run =>
    have after := bounded _ _ _ _ inside run
    simp only [Configuration.frames, List.length_cons, List.length_append] at *
    omega

theorem one_frame_reachable {maySend : Actor → Actor → Prop} {receiver : Actor}
    {outsideStep : Actor → Outside → Outside → Prop}
    {handler : Frame Actor → Outside → Outside → List (Frame Actor) → Prop}
    (bounded : ∀ frame a b emitted, InRegion maySend receiver frame.target →
      handler frame a b emitted → emitted.length ≤ 1)
    {start finish : Configuration Actor Outside} (initial : start.frames.length ≤ 1)
    (path : AriaCond.Path (Step maySend receiver outsideStep handler) start finish) :
    finish.frames.length ≤ 1 := by
  induction path with
  | refl => exact initial
  | cons step _ ih => exact ih (one_frame_step bounded step initial)

-- A receiver's occupancy is bounded by the total, including during enqueue
-- before dequeue. At most one existing frame and one new frame can coexist.
theorem enqueue_before_dequeue_bound {existing emitted : List (Frame Actor)}
    (oldBound : existing.length ≤ 1) (newBound : emitted.length ≤ 1) :
    (existing ++ emitted).length ≤ 2 := by
  simp only [List.length_append]
  omega

theorem chosen_is_only_frame {frames : List (Frame Actor)} {chosen : Frame Actor}
    (bound : frames.length ≤ 1) (present : chosen ∈ frames) : frames = [chosen] := by
  cases frames with
  | nil => simp at present
  | cons frame tail =>
    cases tail with
    | nil =>
      have equal : chosen = frame := by simpa using present
      rw [equal]
    | cons other rest =>
      simp only [List.length_cons] at bound
      omega

/-- Select the guard branch in the fragment with an empty false branch.
    The active branch is arbitrary. A false branch leaves outside state as
    it was and issues no sends. Its triggering frame is consumed by Step. -/
def guardedHandler (guard : Int → Bool)
    (active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop)
    (frame : Frame Actor) (a b : Outside) (emitted : List (Frame Actor)) : Prop :=
  if guard frame.argument then active frame a b emitted else b = a ∧ emitted = []

theorem inactive_handler {guard : Int → Bool}
    {active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop}
    {frame : Frame Actor} {a b : Outside} {emitted : List (Frame Actor)}
    (inactive : guard frame.argument = false) :
    guardedHandler guard active frame a b emitted ↔ b = a ∧ emitted = [] := by
  simp [guardedHandler, inactive]

def OutsideNext (maySend : Actor → Actor → Prop) (receiver : Actor)
    (outsideStep : Actor → Outside → Outside → Prop) (a b : Outside) : Prop :=
  ∃ source, ¬ InRegion maySend receiver source ∧ outsideStep source a b

def encode (receiver : Actor) (state : AriaCond.State Outside) : Configuration Actor Outside :=
  ⟨state.outside, state.pending.toList.map (Frame.mk receiver)⟩

theorem encode_full_step {maySend : Actor → Actor → Prop} {receiver : Actor}
    {outsideStep : Actor → Outside → Outside → Prop} {guard : Int → Bool}
    {active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop}
    {s t : AriaCond.State Outside}
    (step : AriaCond.Full (OutsideNext maySend receiver outsideStep) guard s t) :
    Step maySend receiver outsideStep (guardedHandler guard active)
      (encode receiver s) (encode receiver t) := by
  cases step with
  | outside frame work =>
    obtain ⟨source, external, run⟩ := work
    have result := Step.external (frames := frame.toList.map (Frame.mk receiver))
      (emitted := []) (handler := guardedHandler guard active)
      external run (by simp [RegionSends])
    simpa [encode] using result
  | consume a arg inactive =>
    have run : guardedHandler guard active ⟨receiver, arg⟩ a a [] :=
      (inactive_handler inactive).2 ⟨rfl, rfl⟩
    have result := Step.internal (outsideStep := outsideStep) (tail := [])
      (InRegion.receiver (maySend := maySend) (receiver := receiver)) run
    simpa [encode, Option.toList] using result

-- While this false frame is pending, the only concrete successors are
-- outside work that leaves the frame intact, or its effect-free consumption.
-- After consumption, the closed region remains empty.
theorem reflect_inactive_step {maySend : Actor → Actor → Prop} {receiver : Actor}
    {outsideStep : Actor → Outside → Outside → Prop} {guard : Int → Bool}
    {active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop}
    {a : Outside} {arg : Int} {pending : Option Int} {target : Configuration Actor Outside}
    (shape : pending = none ∨ pending = some arg) (inactive : guard arg = false)
    (step : Step maySend receiver outsideStep (guardedHandler guard active)
      (encode receiver ⟨a, pending⟩) target) :
    ∃ t, AriaCond.Full (OutsideNext maySend receiver outsideStep) guard ⟨a, pending⟩ t ∧
      encode receiver t = target ∧ (t.pending = none ∨ t.pending = some arg) := by
  rcases shape with rfl | rfl
  · cases step with
    | external external work sends =>
      have empty := no_incoming_from_outside external sends
      exact ⟨⟨_, none⟩, AriaCond.Full.outside none ⟨_, external, work⟩,
        by simp [empty, encode, Option.toList], Or.inl rfl⟩
  · cases step with
    | external external work sends =>
      have empty := no_incoming_from_outside external sends
      exact ⟨⟨_, some arg⟩, AriaCond.Full.outside (some arg) ⟨_, external, work⟩,
        by simp [empty, encode, Option.toList], Or.inr rfl⟩
    | internal _ run =>
      obtain ⟨equalOutside, noSends⟩ := (inactive_handler inactive).1 run
      exact ⟨⟨a, none⟩, AriaCond.Full.consume a arg inactive,
        by simp [encode, Option.toList, equalOutside, noSends], Or.inl rfl⟩

theorem encode_full_path {maySend : Actor → Actor → Prop} {receiver : Actor}
    {outsideStep : Actor → Outside → Outside → Prop} {guard : Int → Bool}
    {active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop}
    {s t : AriaCond.State Outside}
    (path : AriaCond.Path (AriaCond.Full (OutsideNext maySend receiver outsideStep) guard) s t) :
    AriaCond.Path (Step maySend receiver outsideStep (guardedHandler guard active))
      (encode receiver s) (encode receiver t) := by
  induction path with
  | refl => exact AriaCond.Path.refl _
  | cons step _ ih => exact AriaCond.Path.cons (encode_full_step step) ih

theorem reflect_inactive_path {maySend : Actor → Actor → Prop} {receiver : Actor}
    {outsideStep : Actor → Outside → Outside → Prop} {guard : Int → Bool}
    {active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop}
    {arg : Int} {start finish : Configuration Actor Outside}
    (inactive : guard arg = false)
    (path : AriaCond.Path (Step maySend receiver outsideStep (guardedHandler guard active)) start finish) :
    ∀ s, encode receiver s = start → (s.pending = none ∨ s.pending = some arg) →
      ∃ t, AriaCond.Path (AriaCond.Full (OutsideNext maySend receiver outsideStep) guard) s t ∧
        encode receiver t = finish := by
  induction path with
  | refl =>
    intro s equal _
    exact ⟨s, AriaCond.Path.refl s, equal⟩
  | cons step _ ih =>
    intro s equal shape
    cases s with
    | mk a pending =>
      rw [← equal] at step
      obtain ⟨middle, first, equalMiddle, shapeMiddle⟩ :=
        reflect_inactive_step shape inactive step
      obtain ⟨finish, rest, equalFinish⟩ := ih middle equalMiddle shapeMiddle
      exact ⟨finish, AriaCond.Path.cons first rest, equalFinish⟩

/-- Connect the concrete checked fragment to the previous false-guard
    reduction. The error observer is defined entirely on the outside state. -/
theorem closed_region_preserves_outside_errors
    (maySend : Actor → Actor → Prop) (receiver : Actor)
    (outsideStep : Actor → Outside → Outside → Prop)
    (guard : Int → Bool)
    (active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop)
    (bad : Outside → Prop) (start : Outside) (arg : Int)
    (inactive : guard arg = false) :
    (∃ t, AriaCond.Path (Step maySend receiver outsideStep (guardedHandler guard active))
        ⟨start, [⟨receiver, arg⟩]⟩ t ∧ bad t.outside) ↔
    (∃ t, AriaCond.Path (AriaCond.Reduced (OutsideNext maySend receiver outsideStep) guard)
        ⟨start, some arg⟩ t ∧ bad t.outside) := by
  have preserve := AriaCond.preserves_outside_errors
    (OutsideNext maySend receiver outsideStep) guard bad start arg inactive
  constructor
  · intro ⟨target, path, error⟩
    obtain ⟨abstractTarget, abstractPath, equal⟩ :=
      reflect_inactive_path inactive path ⟨start, some arg⟩ rfl (Or.inr rfl)
    apply preserve.mp
    refine ⟨abstractTarget, abstractPath, ?_⟩
    rw [← equal] at error
    exact error
  · intro reduced
    obtain ⟨target, path, error⟩ := preserve.mpr reduced
    exact ⟨encode receiver target, encode_full_path path, error⟩

/-- Use the invariant from initialization to justify selecting a pending
    receiver frame. No singleton queue premise is needed at selection time. -/
theorem reachable_false_frame_preserves_outside_errors
    (maySend : Actor → Actor → Prop) (receiver : Actor)
    (outsideStep : Actor → Outside → Outside → Prop)
    (guard : Int → Bool)
    (active : Frame Actor → Outside → Outside → List (Frame Actor) → Prop)
    (bad : Outside → Prop) (arg : Int)
    (bounded : ∀ frame a b emitted, InRegion maySend receiver frame.target →
      guardedHandler guard active frame a b emitted → emitted.length ≤ 1)
    {initial current : Configuration Actor Outside}
    (initialBound : initial.frames.length ≤ 1)
    (runToCurrent : AriaCond.Path (Step maySend receiver outsideStep (guardedHandler guard active))
      initial current)
    (present : (⟨receiver, arg⟩ : Frame Actor) ∈ current.frames)
    (inactive : guard arg = false) :
    (∃ t, AriaCond.Path (Step maySend receiver outsideStep (guardedHandler guard active))
        current t ∧ bad t.outside) ↔
    (∃ t, AriaCond.Path (AriaCond.Reduced (OutsideNext maySend receiver outsideStep) guard)
        ⟨current.outside, some arg⟩ t ∧ bad t.outside) := by
  have only := chosen_is_only_frame (one_frame_reachable bounded initialBound runToCurrent) present
  cases current with
  | mk a frames =>
    simp only [Configuration.frames] at only
    subst frames
    exact closed_region_preserves_outside_errors
      maySend receiver outsideStep guard active bad a arg inactive

#print axioms no_incoming_from_outside
#print axioms one_frame_reachable
#print axioms encode_full_step
#print axioms reachable_false_frame_preserves_outside_errors

end AriaClosedRegion
