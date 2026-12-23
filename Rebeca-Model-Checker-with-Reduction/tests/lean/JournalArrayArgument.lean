import JournalOrderedEvaluation
import ScalarSnapshot

namespace AriaJournalArrayArgument

open AriaTimedJournalProof AriaJournalOrderedEvaluation AriaScalarSnapshot

def checkedRead (array : List Value) (index : Eval Int) : Eval Value :=
  match index with
  | .error reason => .error reason
  | .ok i =>
    if i < 0 then .error .arrayBounds
    else
      match array[i.toNat]? with
      | none => .error .arrayBounds
      | some value => .ok value

inductive Read (array : List Value) : Eval Int → Eval Value → Prop where
  | indexFault (reason) : Read array (.error reason) (.error reason)
  | negative (i : Int) (outside : i < 0) : Read array (.ok i) (.error .arrayBounds)
  | pastEnd (i : Int) (safe : 0 ≤ i) (absent : array[i.toNat]? = none) :
      Read array (.ok i) (.error .arrayBounds)
  | loaded (i : Int) (value : Value) (safe : 0 ≤ i) (found : array[i.toNat]? = some value) :
      Read array (.ok i) (.ok value)

theorem read_exact (array : List Value) (index : Eval Int) (outcome : Eval Value) :
    checkedRead array index = outcome ↔ Read array index outcome := by
  constructor
  · intro nativeResult
    cases index with
    | error reason =>
      cases nativeResult
      exact .indexFault reason
    | ok i =>
      by_cases negative : i < 0
      · simp [checkedRead, negative] at nativeResult
        subst outcome
        exact .negative i negative
      · have nonneg := Int.le_of_not_gt negative
        cases found : array[i.toNat]? with
        | none =>
          simp [checkedRead, negative, found] at nativeResult
          subst outcome
          exact .pastEnd i nonneg found
        | some value =>
          simp [checkedRead, negative, found] at nativeResult
          subst outcome
          exact .loaded i value nonneg found
  · intro referenceResult
    cases referenceResult with
    | indexFault => rfl
    | negative _ outside => simp [checkedRead, outside]
    | pastEnd _ inside absent => simp [checkedRead, Int.not_lt.mpr inside, absent]
    | loaded _ _ inside found => simp [checkedRead, Int.not_lt.mpr inside, found]

/-- The queued value is a snapshot of the array at send time. Reads
    in the receiver see those words and have the reference fault order. -/
theorem queued_read_exact (width : Nat) (sent : List Int) (index : Eval Int)
    (fits : ∀ value ∈ sent, fitsInt value) (outcome : Eval Int) :
    checkedRead (readInts sent.length ((wordBytes (payload width sent)).map Int.ofNat)) index =
      outcome ↔ Read sent index outcome := by
  rw [queue_words_decode width sent fits]
  exact read_exact sent index outcome

theorem queued_read_handler_exact (select : SelectLayouts) (width : Nat) (sent : List Int)
    (index : Eval Int) (fits : ∀ value ∈ sent, fitsInt value) (outcome : Eval Int)
    (reference : Read sent index outcome) (next : Int → Handler lookup State) :
    resume (checkedRead (readInts sent.length ((wordBytes (payload width sent)).map Int.ofNat))
      index) (fun value => nativeBody select (next value)) =
      resume outcome (fun value => referenceBody (next value)) := by
  rw [(queued_read_exact width sent index fits outcome).mpr reference]
  exact handler_continuation_exact select outcome next

#print axioms queued_read_handler_exact

end AriaJournalArrayArgument
