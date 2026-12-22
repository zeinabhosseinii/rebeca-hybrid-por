import TimedJournalProof

namespace AriaJournalOrderedEvaluation

open AriaTimedJournalProof

abbrev Eval (Value : Type) := Except Failure Value

/-- The declarations emitted in the comparison lambda evaluate in this order.
    Upon either fault the return statement is unreachable. -/
def compare (operation : Left → Right → Bool) (left : Eval Left) (right : Eval Right) :
    Eval Bool := do
  let a ← left
  let b ← right
  return operation a b

inductive Comparison (operation : Left → Right → Bool) :
    Eval Left → Eval Right → Eval Bool → Prop where
  | leftFault (reason) (right) : Comparison operation (.error reason) right (.error reason)
  | rightFault (a) (reason) : Comparison operation (.ok a) (.error reason) (.error reason)
  | value (a) (b) : Comparison operation (.ok a) (.ok b) (.ok (operation a b))

theorem comparison_exact (operation : Left → Right → Bool)
    (left : Eval Left) (right : Eval Right) (outcome : Eval Bool) :
    compare operation left right = outcome ↔ Comparison operation left right outcome := by
  constructor
  · intro nativeResult
    cases left with
    | error fault =>
      cases nativeResult
      exact .leftFault fault right
    | ok a =>
      cases right with
      | error fault =>
        cases nativeResult
        exact .rightFault a fault
      | ok b =>
        cases nativeResult
        exact .value a b
  · intro referenceResult
    cases referenceResult <;> rfl

/-- The indexed lvalue is checked while binding the reference. The RHS
    can only be evaluated once this check succeeds. -/
def assign (array : List Value) (index : Eval Int) (value : Eval Value) : Eval (List Value) :=
  match index with
  | .error reason => .error reason
  | .ok i =>
    if i < 0 ∨ (array.length : Int) ≤ i then .error .arrayBounds
    else
      match value with
      | .error reason => .error reason
      | .ok x => .ok (array.set i.toNat x)

inductive Assignment (array : List Value) : Eval Int → Eval Value → Eval (List Value) → Prop where
  | indexFault (reason) (value) : Assignment array (.error reason) value (.error reason)
  | outOfBounds (i : Int) (value) (outside : i < 0 ∨ (array.length : Int) ≤ i) :
      Assignment array (.ok i) value (.error .arrayBounds)
  | valueFault (i : Int) (reason) (inside : 0 ≤ i ∧ i < (array.length : Int)) :
      Assignment array (.ok i) (.error reason) (.error reason)
  | stored (i : Int) (value) (inside : 0 ≤ i ∧ i < (array.length : Int)) :
      Assignment array (.ok i) (.ok value) (.ok (array.set i.toNat value))

theorem assignment_exact (array : List Value) (index : Eval Int) (value : Eval Value)
    (outcome : Eval (List Value)) :
    assign array index value = outcome ↔ Assignment array index value outcome := by
  constructor
  · intro nativeResult
    cases index with
    | error reason =>
      cases nativeResult
      exact .indexFault reason value
    | ok i =>
      by_cases outside : i < 0 ∨ (array.length : Int) ≤ i
      · simp [assign, Except.bind, outside] at nativeResult
        subst outcome
        exact .outOfBounds i value outside
      · have inside : 0 ≤ i ∧ i < (array.length : Int) := by omega
        cases value with
        | error reason =>
          simp [assign, Except.bind, outside] at nativeResult
          subst outcome
          exact .valueFault i reason inside
        | ok value =>
          simp [assign, Except.bind, outside] at nativeResult
          subst outcome
          exact .stored i value inside
  · intro referenceResult
    cases referenceResult with
    | indexFault => rfl
    | outOfBounds _ _ outside => simp [assign, Except.bind, outside]
    | valueFault i _ inside =>
      have valid : ¬(i < 0 ∨ (array.length : Int) ≤ i) := by omega
      simp [assign, valid]
    | stored i _ inside =>
      have valid : ¬(i < 0 ∨ (array.length : Int) ≤ i) := by omega
      simp [assign, valid]

/-- Evaluate before the rest of the handler; a fault is a terminal outcome. -/
def resume (outcome : Eval Value) (next : Value → List (Outcome State)) : List (Outcome State) :=
  match outcome with
  | .error reason => [.fault reason]
  | .ok value => next value

theorem handler_continuation_exact (select : SelectLayouts) (outcome : Eval Value)
    (next : Value → Handler lookup State) :
    resume outcome (fun value => nativeBody select (next value)) =
      resume outcome (fun value => referenceBody (next value)) := by
  cases outcome with
  | error => rfl
  | ok value => exact body_exact select (next value)

theorem comparison_handler_exact (select : SelectLayouts) (operation : Left → Right → Bool)
    (left : Eval Left) (right : Eval Right) (outcome : Eval Bool)
    (reference : Comparison operation left right outcome) (next : Bool → Handler lookup State) :
    resume (compare operation left right) (fun value => nativeBody select (next value)) =
      resume outcome (fun value => referenceBody (next value)) := by
  rw [(comparison_exact operation left right outcome).mpr reference]
  exact handler_continuation_exact select outcome next

theorem assignment_handler_exact (select : SelectLayouts) (array : List Value)
    (index : Eval Int) (value : Eval Value) (outcome : Eval (List Value))
    (reference : Assignment array index value outcome) (next : List Value → Handler lookup State) :
    resume (assign array index value) (fun stored => nativeBody select (next stored)) =
      resume outcome (fun stored => referenceBody (next stored)) := by
  rw [(assignment_exact array index value outcome).mpr reference]
  exact handler_continuation_exact select outcome next

example : compare (· < ·) (.error .arrayBounds : Eval Int) (.error .numericOverflow : Eval Int) =
    .error .arrayBounds := rfl
example : assign [8] (.ok 1) (.error .numericOverflow) = .error .arrayBounds := rfl

#print axioms comparison_exact
#print axioms assignment_exact
#print axioms comparison_handler_exact
#print axioms assignment_handler_exact

end AriaJournalOrderedEvaluation
