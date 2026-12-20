import JournalProofChain
import NativeEmptyStorage
import NativeCheckedFloatCast

namespace AriaTimedJournalProof

open AriaCond AriaPorSafety AriaPorActionSets
open AriaCertifiedFttsHandler AriaFttsTimingCertificate
open AriaCheckedSendExpression (Fault)
open AriaNativeCheckedIntOps (Op)

inductive Failure where
  | assertion
  | queueOverflow
  | numericOverflow
  | zeroDivisor
  | invalidShift
  | clockOverflow
  | deadlineMissed
  | deadlock
  | arrayBounds
  deriving DecidableEq

inductive Outcome (S : Type) where
  | advance (state : S)
  | fault (reason : Failure)
  deriving DecidableEq

def integerFailure : AriaNativeCheckedIntOps.Fault → Failure
  | .overflow => .numericOverflow
  | .zeroDivisor => .zeroDivisor
  | .invalidShift => .invalidShift

structure SendContext where
  now : Int
  maxTime : Int
  priority : Int
  tag : Nat
  sender : Nat
  capacity : Nat
  state : State
  clockFits : AriaScalarSnapshot.fitsInt now
  maxFits : AriaScalarSnapshot.fitsInt maxTime

inductive Handler (lookup : String → Option AriaResolvedSend.Binding) (S : Type) where
  | terminal (outcome : Outcome S)
  | arithmetic (op : Op) (left right : Int32) (resume : Int → Handler lookup S)
  | delay (now offset : Int32) (resume : Int → Handler lookup S)
  | waitingTime (now arrival : Int32) (resume : Int → Handler lookup S)
  | cast (target : AriaNativeCheckedFloatCast.Target) (value : AriaNativeCheckedFloatCast.Value)
      (resume : Int → Handler lookup S)
  | sends (context : SendContext) (actions : List (CheckedAction lookup)) (resume : State → Handler lookup S)
  | choose (left right : Handler lookup S)

def continueSends (resume : State → List (Outcome S)) : CheckedRun.Outcome → List (Outcome S)
  | .complete state => resume state
  | .queueOverflow _ => [.fault .queueOverflow]
  | .clockOverflow _ => [.fault .clockOverflow]
  | .argumentFault .overflow => [.fault .numericOverflow]
  | .argumentFault .bounds => [.fault .arrayBounds]

abbrev SelectLayouts :=
  (a b : AriaNativeFttsInsertion.Frame) → Option (AriaExecutableLayout.SourcePair a b)

def nativeBody (select : SelectLayouts) : Handler lookup S → List (Outcome S)
  | .terminal result => [result]
  | .arithmetic op left right resume =>
    match (AriaNativeCheckedIntOps.execute op left right).map Int32.toInt with
    | .ok value => nativeBody select (resume value)
    | .error fault => [.fault (integerFailure fault)]
  | .delay now offset resume =>
    match AriaNativeCheckedIntAdd.referenceResult (AriaNativeCheckedIntAdd.execute offset now) with
    | some result => nativeBody select (resume result)
    | none => [.fault .clockOverflow]
  | .waitingTime now arrival resume =>
    match (AriaNativeCheckedIntOps.execute .subtract now arrival).map Int32.toInt with
    | .ok result => nativeBody select (resume result)
    | .error _ => [.fault .clockOverflow]
  | .cast target value resume =>
    match AriaNativeCheckedFloatCast.observedFor target
        (AriaNativeCheckedFloatCast.executeFor target value) with
    | some result => nativeBody select (resume result)
    | none => [.fault .numericOverflow]
  | .sends c actions resume =>
    (CheckedRun.execute AriaCheckedSendExpression.emitted checkedTimes nativeBytes
      (AriaLayoutCheckedHandler.insert (fun a b =>
        (select a b).map AriaExecutableLayout.SourcePair.certificate))
      c.now c.maxTime c.priority c.tag c.sender c.capacity c.state actions).flatMap (continueSends fun state => nativeBody select (resume state))
  | .choose left right => nativeBody select left ++ nativeBody select right

def referenceBody : Handler lookup S → List (Outcome S)
  | .terminal result => [result]
  | .arithmetic op left right resume =>
    match AriaNativeCheckedIntOps.reference op left.toInt right.toInt with
    | .ok value => referenceBody (resume value)
    | .error fault => [.fault (integerFailure fault)]
  | .delay now offset resume =>
    match AriaScalarAst.checkedInt (offset.toInt + now.toInt) with
    | some result => referenceBody (resume result)
    | none => [.fault .clockOverflow]
  | .waitingTime now arrival resume =>
    match AriaNativeCheckedIntOps.reference .subtract now.toInt arrival.toInt with
    | .ok result => referenceBody (resume result)
    | .error _ => [.fault .clockOverflow]
  | .cast target value resume =>
    match AriaNativeCheckedFloatCast.referenceFor target value with
    | some result => referenceBody (resume result)
    | none => [.fault .numericOverflow]
  | .sends c actions resume =>
    (CheckedRun.execute AriaCheckedSendExpression.reference CheckedRun.referenceTimes
      referenceBytes insertReference c.now c.maxTime c.priority c.tag c.sender
      c.capacity c.state actions).flatMap (continueSends fun state => referenceBody (resume state))
  | .choose left right => referenceBody left ++ referenceBody right

theorem body_exact (select : SelectLayouts) (body : Handler lookup S) :
    nativeBody select body = referenceBody body := by
  induction body with
  | terminal => rfl
  | arithmetic op left right resume ih =>
    rw [nativeBody, referenceBody, AriaNativeCheckedIntOps.execute_matches_reference]
    split <;> simp_all
  | delay now offset resume ih =>
    rw [nativeBody, referenceBody, AriaNativeCheckedIntAdd.execute_matches_reference]
    split <;> simp_all
  | waitingTime now arrival resume ih =>
    rw [nativeBody, referenceBody, AriaNativeCheckedIntOps.execute_matches_reference]
    split <;> simp_all
  | cast target value resume ih =>
    rw [nativeBody, referenceBody, AriaNativeCheckedFloatCast.execute_for_matches_reference]
    split <;> simp_all
  | sends c actions resume ih =>
    simp only [nativeBody, referenceBody]
    rw [AriaExecutableLayout.source_layout_handler_exact select actions c.now c.maxTime c.priority
      c.tag c.sender c.capacity c.state c.clockFits c.maxFits]
    rw [show (fun state => nativeBody select (resume state)) =
      (fun state => referenceBody (resume state)) from funext ih]
  | choose _ _ hl hr => simp [nativeBody, referenceBody, hl, hr]

structure Candidate (lookup : String → Option AriaResolvedSend.Binding) (S : Type) where
  label : Nat
  clock : Int32
  deadline : Int32
  body : Handler lookup S

/-- Generated FTTS checks deadline[0] < currentTime after promoting the
    selected occurrence, before attempting any choice in the body. -/
def nativeDispatch (select : SelectLayouts) (slot : Candidate lookup S) : List (Outcome S) :=
  if slot.deadline.toInt < slot.clock.toInt then [.fault .deadlineMissed]
  else nativeBody select slot.body

def referenceDispatch (slot : Candidate lookup S) : List (Outcome S) :=
  if slot.clock.toInt ≤ slot.deadline.toInt then referenceBody slot.body
  else [.fault .deadlineMissed]

theorem dispatch_exact (select : SelectLayouts) (slot : Candidate lookup S) :
    nativeDispatch select slot = referenceDispatch slot := by
  by_cases onTime : slot.clock.toInt ≤ slot.deadline.toInt
  · have notLate : ¬ slot.deadline.toInt < slot.clock.toInt := by omega
    simp [nativeDispatch, referenceDispatch, onTime, notLate, body_exact]
  · have late : slot.deadline.toInt < slot.clock.toInt := by omega
    simp [nativeDispatch, referenceDispatch, onTime, late]

abbrev Expansion (S : Type) := S → List (Nat × Outcome S)

/-- The generated scheduler supplies the selected slots. A drained
    actor system is a separate observation, with no handler attempt. -/
def batch (dispatch : Candidate lookup S → List (Outcome S))
    (schedule : S → List (Candidate lookup S)) (drained : S → Bool) : Expansion S :=
  fun s => if drained s then [(0, .fault .deadlock)] else
    (schedule s).flatMap fun slot => (dispatch slot).map (slot.label, ·)

theorem batch_exact (select : SelectLayouts) (schedule : S → List (Candidate lookup S))
    (drained : S → Bool) :
    batch (nativeDispatch select) schedule drained = batch referenceDispatch schedule drained := by
  rw [show nativeDispatch select = (referenceDispatch : Candidate lookup S → List (Outcome S)) from
    funext (dispatch_exact select)]

inductive Vertex (S : Type) where
  | live (state : S)
  | observed (fault : Failure)

def graph (expand : Expansion S) : Transition (Vertex S) Nat
  | .live s, label, .live t => (label, .advance t) ∈ expand s
  | .live s, label, .observed fault => (label, .fault fault) ∈ expand s
  | .observed _, _, _ => False

def bad (category : Failure → Prop) : Vertex S → Prop
  | .live _ => False
  | .observed fault => category fault

/-- Equality of checked native attempt outcomes composes with the journal
    policy on a graph with explicit terminal fault edges. -/
theorem timed_journal_observations_exact (select : SelectLayouts)
    (schedule : S → List (Candidate lookup S)) (drained : S → Bool)
    (initial : S) (category : Failure → Prop)
    (policy : SetPolicy (graph (batch (nativeDispatch select) schedule drained)) reduced (bad category)) :
    (∃ t, Path (Erase (graph (batch referenceDispatch schedule drained))) (.live initial) t ∧ bad category t) ↔
      ∃ t, Path (Erase reduced) (.live initial) t ∧ bad category t := by
  rw [← batch_exact select schedule drained]
  exact certified_action_set_preserves_errors policy (.live initial)

/-- A finite export is checked against the executable native model at
    every listed source, comparing both successes and terminal faults. -/
def checkRows [DecidableEq S] (states : List S) (emitted modeled : Expansion S) : Bool :=
  states.all fun s => decide (emitted s = modeled s)

theorem checked_rows_exact [DecidableEq S] (states : List S) (emitted : Expansion S)
    (select : SelectLayouts) (schedule : S → List (Candidate lookup S)) (drained : S → Bool)
    (checked : checkRows states emitted (batch (nativeDispatch select) schedule drained) = true)
    (s : S) (member : s ∈ states) :
    emitted s = batch referenceDispatch schedule drained s := by
  have observed : emitted s = batch (nativeDispatch select) schedule drained s :=
    of_decide_eq_true (List.all_eq_true.mp checked s member)
  rw [observed, batch_exact select schedule drained]

private def Covered (states : List S) : Vertex S → Prop
  | .live s => s ∈ states
  | .observed _ => True

private theorem row_step_exact (emitted modeled : Expansion S)
    (rowExact : ∀ s ∈ states, emitted s = modeled s)
    (source : Covered states a) : graph emitted a label b ↔ graph modeled a label b := by
  cases a with
  | observed _ => rfl
  | live s => cases b <;> simp only [graph, rowExact s source]

private theorem next_covered (modeled : Expansion S)
    (closed : ∀ s ∈ states, ∀ label t, (label, .advance t) ∈ modeled s → t ∈ states)
    (source : Covered states a) (edge : graph modeled a label b) : Covered states b := by
  cases a with
  | observed _ => contradiction
  | live s =>
    cases b with
    | observed _ => trivial
    | live t => exact closed s source label t edge

private theorem finite_paths_exact (emitted modeled : Expansion S)
    (rowExact : ∀ s ∈ states, emitted s = modeled s)
    (closed : ∀ s ∈ states, ∀ label t, (label, .advance t) ∈ modeled s → t ∈ states)
    (source : Covered states a) :
    Path (Erase (graph emitted)) a b ↔ Path (Erase (graph modeled)) a b := by
  constructor
  · intro run
    induction run with
    | refl => exact .refl _
    | cons edge _ ih =>
      obtain ⟨label, native⟩ := edge
      have reference := (row_step_exact emitted modeled rowExact source).mp native
      exact .cons ⟨label, reference⟩ (ih (next_covered modeled closed source reference))
  · intro run
    induction run with
    | refl => exact .refl _
    | cons edge _ ih =>
      obtain ⟨label, reference⟩ := edge
      have native := (row_step_exact emitted modeled rowExact source).mpr reference
      exact .cons ⟨label, native⟩ (ih (next_covered modeled closed source reference))

/-- The state list is closed just under successful reference dispatches.
    Fault edges are compared in the rows and need no further expansion. -/
theorem checked_journal_observations_exact [DecidableEq S]
    (states : List S) (emitted : Expansion S)
    (select : SelectLayouts) (schedule : S → List (Candidate lookup S)) (drained : S → Bool)
    (initial : S) (initialListed : initial ∈ states) (category : Failure → Prop)
    (checked : checkRows states emitted (batch (nativeDispatch select) schedule drained) = true)
    (closed : ∀ s ∈ states, ∀ label t,
      (label, .advance t) ∈ batch referenceDispatch schedule drained s → t ∈ states)
    (policy : SetPolicy (graph emitted) reduced (bad category)) :
    (∃ t, Path (Erase (graph (batch referenceDispatch schedule drained))) (.live initial) t ∧ bad category t) ↔
      ∃ t, Path (Erase reduced) (.live initial) t ∧ bad category t := by
  have rowExact : ∀ s ∈ states, emitted s = batch referenceDispatch schedule drained s :=
    checked_rows_exact states emitted select schedule drained checked
  rw [← certified_action_set_preserves_errors policy (.live initial)]
  constructor
  · rintro ⟨t, path, classified⟩
    exact ⟨t, (finite_paths_exact emitted _ rowExact closed (a := .live initial) initialListed).mpr path, classified⟩
  · rintro ⟨t, path, classified⟩
    exact ⟨t, (finite_paths_exact emitted _ rowExact closed (a := .live initial) initialListed).mp path, classified⟩

#print axioms timed_journal_observations_exact
#print axioms checked_journal_observations_exact
#print axioms checked_rows_exact

end AriaTimedJournalProof
