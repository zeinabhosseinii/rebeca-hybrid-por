import UntimedHandlerReplay
import UntimedExpansionFixture

namespace AriaUntimedReplayFixture

open AriaUntimed AriaUntimedNative AriaUntimedReplay AriaExpansionReference AriaUntimedFixture

def addValue (offset : Nat) : Command 2 Bool Nat Store :=
  .update fun (value, bit) => (value + offset, bit)

def workerBody (payload : Nat) : Command 2 Bool Nat Store :=
  .seq (addValue payload)
    (.choose (.choose (addValue 0) (addValue 1))
      (.choose (addValue 10) (.choose (addValue 20) (addValue 30))))

def model : Model 2 Bool Nat Store :=
  { AriaUntimedFixture.model with
    handler := fun actor frame =>
      if frame.message then AriaUntimedFixture.model.handler actor frame
      else workerBody frame.payload }

def referenceOutcomes (s : State) : List (AriaUntimed.Slot 2 × Result 2 Bool Nat Store) :=
  expand model (adapt s)

/-- Use the structurally recursive reference enumerator for kernel
    evaluation of the finite C++ witness. It has the same outcome set as
    the adapted replay engine on capacity-valid snapshots. -/
theorem reference_matches_replay (s : State) (fits : s.queue.length ≤ 6)
    (slot : AriaUntimed.Slot 2) (outcome : Result 2 Bool Nat Store) :
    (slot, outcome) ∈ referenceOutcomes s ↔
      (slot, outcome) ∈ nativeExpansion model (adapt s) 0 (replayDispatch model (adapt s)) := by
  have within : ∀ a, ((adapt s).queue a).length ≤ model.capacity a := by
    intro a
    by_cases w : a = worker
    · simp [adapt, model, AriaUntimedFixture.model, w, fits]
    · simp [adapt, model, AriaUntimedFixture.model, w]
  exact (full_expand_exact _ _ _ _).trans
    (replay_expansion_exact _ _ _ (by intro a; exact Nat.le_refl 0) within _ _).symm

def expected (s : State) : List (Option AriaExpansionReference.Outcome) :=
  (referenceOutcomes s).map fun (slot, outcome) => project slot outcome

def expectedSelected (s : State) (selected : List Choice) : List (Option ChosenOutcome) :=
  (referenceOutcomes s).filterMap fun (slot, outcome) => do
    let key ← choice s (slotKey slot)
    if key ∈ selected then
      some ((project slot outcome).map fun (_, snapshot) => (key, snapshot))
    else none

end AriaUntimedReplayFixture
