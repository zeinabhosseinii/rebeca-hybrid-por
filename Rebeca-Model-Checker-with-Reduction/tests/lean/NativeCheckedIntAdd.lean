import ScalarHandlerAst

namespace AriaNativeCheckedIntAdd

inductive Error where
  | overflow
  deriving DecidableEq

/-- The generated helper widens both input values before adding. -/
def wideSum (left right : Int32) : Int64 :=
  Int64.ofInt left.toInt + Int64.ofInt right.toInt

def execute (left right : Int32) : Except Error Int32 :=
  let sum := (wideSum left right).toInt
  if sum < -2147483648 ∨ 2147483647 < sum then
    .error .overflow
  else
    .ok (Int32.ofInt sum)

def referenceResult : Except Error Int32 → Option Int
  | .ok value => some value.toInt
  | .error _ => none

theorem wide_sum_exact (left right : Int32) :
    (wideSum left right).toInt = left.toInt + right.toInt := by
  have ll := left.toInt_le
  have lr := right.toInt_le
  change left.toInt ≤ 2147483647 at ll
  change right.toInt ≤ 2147483647 at lr
  have bl := left.le_toInt
  have br := right.le_toInt
  rw [wideSum, ← Int64.ofInt_add, Int64.toInt_ofInt_of_le] <;> omega

/-- Normal results are exact and the native overflow report corresponds
    to the reference model's rejected addition. -/
theorem execute_matches_reference (left right : Int32) :
    referenceResult (execute left right) =
      AriaScalarAst.checkedInt (left.toInt + right.toInt) := by
  rw [execute, wide_sum_exact]
  generalize left.toInt + right.toInt = sum
  by_cases overflow : sum < -2147483648 ∨ 2147483647 < sum
  · have outside : ¬ (-2147483648 ≤ sum ∧ sum < 2147483648) := by omega
    simp [overflow, outside, referenceResult, AriaScalarAst.checkedInt]
  · have lower : -2147483648 ≤ sum := by omega
    have upper : sum < 2147483648 := by omega
    simp only [overflow, if_false, referenceResult, AriaScalarAst.checkedInt, lower, upper,
      and_self, if_true]
    rw [Int32.toInt_ofInt_of_le lower upper]

theorem reports_overflow_iff (left right : Int32) :
    execute left right = .error .overflow ↔
      AriaScalarAst.checkedInt (left.toInt + right.toInt) = none := by
  rw [← execute_matches_reference]
  cases execute left right with
  | ok v => simp [referenceResult]
  | error e => cases e; simp [referenceResult]

private theorem valid_int32_operand (value : Int32) :
    AriaScalarAst.checkedInt value.toInt = some value.toInt := by
  have upper := value.toInt_le
  change value.toInt ≤ 2147483647 at upper
  have lower := value.le_toInt
  have fits : -2147483648 ≤ value.toInt ∧ value.toInt < 2147483648 := by omega
  simp [AriaScalarAst.checkedInt, fits]

/-- The actual expression rule can consume the helper's result, including
    rejection, for any pair of evaluated int operands. -/
theorem reference_add_expression (args : AriaScalarAst.Arguments) (state : AriaScalarAst.Store)
    (left right : Int32) :
    (AriaScalarAst.Expr.add (.literal left.toInt) (.literal right.toInt)).evaluate state args =
      [referenceResult (execute left right)] := by
  simp [AriaScalarAst.Expr.evaluate, AriaScalarAst.binary, valid_int32_operand,
    execute_matches_reference]

#print axioms wide_sum_exact
#print axioms execute_matches_reference
#print axioms reports_overflow_iff
#print axioms reference_add_expression

end AriaNativeCheckedIntAdd
