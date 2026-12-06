import ArgumentBridge

/- A reference gate for the closed-region COND candidate, before the
   search proviso. The AST certificate and the current frame are supplied
   separately: the Boolean test does not certify the graph or the frame. -/
namespace AriaCondSelection

open AriaClosedRegion AriaSendAnalysis AriaArgumentBridge

structure GuardRow where
  actor : Nat
  message : Nat
  comparison : Comparison
  bound : Int

structure QueueHead where
  actor : Nat
  message : Nat
  currentTime : Nat
  actorTime : Nat
  arrival : Nat
  executionTime : Nat
  noDeadline : Bool
  paramBytes : Nat
  readyAlternatives : Nat
  hasNext : Bool
  payload : Bytes

def eligible (row : GuardRow) (head : QueueHead) : Prop :=
  row.actor = head.actor ∧ row.message = head.message ∧
  head.executionTime = head.currentTime ∧ head.actorTime = head.executionTime ∧
  head.arrival = head.executionTime ∧ head.noDeadline = true ∧
  head.paramBytes = 4 ∧ head.readyAlternatives = 1 ∧ head.hasNext = false

def admits (row : GuardRow) (head : QueueHead) : Bool :=
  (row.actor == head.actor) && (row.message == head.message) &&
  (head.executionTime == head.currentTime) && (head.actorTime == head.executionTime) &&
  (head.arrival == head.executionTime) && head.noDeadline &&
  (head.paramBytes == 4) && (head.readyAlternatives == 1) && !head.hasNext &&
  !runMask row.comparison (signed head.payload) row.bound

theorem admits_iff (row : GuardRow) (head : QueueHead) :
    admits row head = true ↔ eligible row head ∧
      runMask row.comparison (signed head.payload) row.bound = false := by
  simp [admits, eligible, Bool.and_eq_true, and_assoc]

theorem admitted_head_is_inactive {row : GuardRow} {head : QueueHead} {argument : Int}
    (accepted : admits row head = true)
    (matchesPayload : head.payload = AriaArgumentBridge.encode argument)
    (lower : -2147483648 ≤ argument) (upper : argument < 2147483648) :
    eligible row head ∧ ¬ row.comparison.holds argument row.bound := by
  obtain ⟨ready, guardFalse⟩ := (admits_iff row head).mp accepted
  refine ⟨ready, fun active => ?_⟩
  rw [matchesPayload, signed_encode argument lower upper] at guardFalse
  have guardTrue := (mask_matches_comparison row.comparison argument row.bound).mpr active
  rw [guardTrue] at guardFalse
  contradiction

/-- Put the reference runtime decision and closed-region theorem together.
    The trusted interface ties the row to the handler and the head to
    the current frame, and supplies the static send certificate. -/
theorem admitted_cond_preserves_outside_errors {Outside : Type}
    (maySend : Nat → Nat → Prop) (outsideStep : Nat → Outside → Outside → Prop)
    (row : GuardRow) (head : QueueHead) (argument : Int)
    (active : Frame Nat → Outside → Outside → List (Frame Nat) → Prop)
    (bad : Outside → Prop) (guard : Int → Bool)
    (guardAgrees : ∀ arg, guard arg = true ↔ row.comparison.holds arg row.bound)
    (accepted : admits row head = true) (payload : head.payload = AriaArgumentBridge.encode argument)
    (lower : -2147483648 ≤ argument) (upper : argument < 2147483648)
    (bounded : ∀ frame a b emitted, InRegion maySend row.actor frame.target →
      guardedHandler guard active frame a b emitted → emitted.length ≤ 1)
    {initial current : Configuration Nat Outside}
    (initialBound : initial.frames.length ≤ 1)
    (runToCurrent : AriaCond.Path (Step maySend row.actor outsideStep (guardedHandler guard active))
      initial current)
    (selected : (⟨row.actor, argument⟩ : Frame Nat) ∈ current.frames) :
    (∃ t, AriaCond.Path (Step maySend row.actor outsideStep (guardedHandler guard active))
        current t ∧ bad t.outside) ↔
    (∃ t, AriaCond.Path (AriaCond.Reduced (OutsideNext maySend row.actor outsideStep) guard)
        ⟨current.outside, some argument⟩ t ∧ bad t.outside) := by
  have falseComparison := (admitted_head_is_inactive accepted payload lower upper).2
  have inactive : guard argument = false := by
    cases decision : guard argument with
    | false => rfl
    | true => exact (falseComparison ((guardAgrees argument).mp decision)).elim
  exact reachable_false_frame_preserves_outside_errors
    maySend row.actor outsideStep guard active bad argument
    bounded initialBound runToCurrent selected inactive

#print axioms admitted_head_is_inactive
#print axioms admitted_cond_preserves_outside_errors

end AriaCondSelection
