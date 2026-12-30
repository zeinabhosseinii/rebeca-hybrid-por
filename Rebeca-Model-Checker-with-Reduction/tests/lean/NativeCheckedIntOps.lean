import NativeCheckedIntAdd

namespace AriaNativeCheckedIntOps

inductive Op where
  | add | subtract | multiply | divide | remainder | leftShift | rightShift
  deriving DecidableEq

inductive Fault where
  | overflow | zeroDivisor | invalidShift
  deriving DecidableEq

def shiftScale (count : Int) : Int := ((2 ^ count.toNat : Nat) : Int)

/-- Signed right shift rounds toward negative infinity. Division itself
    truncates toward zero, and the remainder has the dividend's sign. -/
def referenceWide (op : Op) (left right : Int) : Except Fault Int :=
  match op with
  | .add => .ok (left + right)
  | .subtract => .ok (left - right)
  | .multiply => .ok (left * right)
  | .divide => if right = 0 then .error .zeroDivisor else .ok (left.tdiv right)
  | .remainder => if right = 0 then .error .zeroDivisor else .ok (left.tmod right)
  | .leftShift => if right < 0 ∨ 32 ≤ right then .error .invalidShift
                  else .ok (left * shiftScale right)
  | .rightShift => if right < 0 ∨ 32 ≤ right then .error .invalidShift
                   else .ok (left / shiftScale right)

def reference (op : Op) (left right : Int) : Except Fault Int := do
  let mathematical ← referenceWide op left right
  match AriaScalarAst.checkedInt mathematical with
  | some value => .ok value
  | none => .error .overflow

def nativeRightShift (left scale : Int) : Int :=
  if 0 ≤ left then left.tdiv scale else -1 - (-1 - left).tdiv scale

theorem right_shift_value (left scale : Int) (positive : 0 < scale) :
    nativeRightShift left scale = left / scale := by
  cases left with
  | ofNat n =>
    have nonneg : 0 ≤ (Int.ofNat n) := Int.ofNat_nonneg _
    rw [nativeRightShift, if_pos nonneg, Int.tdiv_eq_ediv_of_nonneg nonneg]
  | negSucc n =>
    have complement : -1 - Int.negSucc n = (n : Int) := by omega
    rw [nativeRightShift, if_neg (by omega), complement,
      Int.tdiv_eq_ediv_of_nonneg (by omega), Int.negSucc_ediv n positive]
    change -1 - Int.ediv (n : Int) scale = -(Int.ediv (n : Int) scale + 1)
    omega

/-- Corresponds to ariaIntDivide after both operands have been widened.
    The zero test precedes either truncating operation. -/
def nativeDivide (left right : Int) (rem : Bool) : Except Fault Int :=
  if right == 0 then .error .zeroDivisor
  else .ok (if rem then left.tmod right else left.tdiv right)

def nativeWide (op : Op) (left right : Int) : Except Fault Int :=
  match op with
  | .rightShift => if right < 0 ∨ 32 ≤ right then .error .invalidShift
                   else .ok (nativeRightShift left (shiftScale right))
  | .add => .ok (left + right)
  | .subtract => .ok (left - right)
  | .multiply => .ok (left * right)
  | .divide => nativeDivide left right false
  | .remainder => nativeDivide left right true
  | .leftShift => if right < 0 ∨ 32 ≤ right then .error .invalidShift
                  else .ok (left * shiftScale right)

private theorem scale_positive (count : Int) : 0 < shiftScale count := by
  exact Int.ofNat_lt.mpr (Nat.pow_pos (by decide))

theorem native_formula_exact (op : Op) (left right : Int) :
    nativeWide op left right = referenceWide op left right := by
  cases op <;> try rfl
  all_goals simp [nativeWide, nativeDivide, referenceWide, right_shift_value _ _ (scale_positive _)]

private theorem abs_from_bounds {value : Int} {bound : Nat}
    (lo : -(bound : Int) ≤ value) (hi : value ≤ bound) : value.natAbs ≤ bound := by
  omega

private theorem operand_abs (v : Int32) : v.toInt.natAbs ≤ 2147483648 := by
  have lower := v.le_toInt
  have upper := v.toInt_le
  change v.toInt ≤ 2147483647 at upper
  exact abs_from_bounds (by omega) (by omega)

private theorem scale_abs {count : Int} (valid : count < 32) :
    (shiftScale count).natAbs ≤ 2147483648 := by
  simp only [shiftScale, Int.natAbs_ofNat]
  change 2 ^ count.toNat ≤ 2 ^ 31
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every allowed wide calculation fits in the intermediate signed word. -/
theorem wide_abs_bound (op : Op) (left right : Int32) {out : Int}
    (calculated : referenceWide op left.toInt right.toInt = .ok out) : out.natAbs ≤ 4611686018427387904 := by
  have l := operand_abs left
  have r := operand_abs right
  cases op with
  | add =>
    simp [referenceWide] at calculated
    subst out
    exact Nat.le_trans (Int.natAbs_add_le ..) (by omega)
  | subtract =>
    simp [referenceWide] at calculated
    subst out
    exact Nat.le_trans (Int.natAbs_sub_le ..) (by omega)
  | multiply =>
    simp [referenceWide] at calculated
    subst out
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul l r
  | divide =>
    simp only [referenceWide] at calculated
    split at calculated
    · contradiction
    · injection calculated with eq
      subst out
      exact Nat.le_trans (Int.natAbs_tdiv_le_natAbs ..) (by omega)
  | remainder =>
    simp only [referenceWide] at calculated
    split at calculated
    · contradiction
    · injection calculated with eq
      subst out
      rw [Int.natAbs_tmod]
      exact Nat.le_trans (Nat.mod_le ..) (by omega)
  | leftShift =>
    simp only [referenceWide] at calculated
    split at calculated
    · contradiction
    · rename_i count
      injection calculated with eq
      subst out
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul l (scale_abs (by omega))
  | rightShift =>
    simp only [referenceWide] at calculated
    split at calculated
    · contradiction
    · injection calculated with eq
      subst out
      exact Nat.le_trans (Int.natAbs_ediv_le_natAbs ..) (by omega)

def narrow (value : Int) : Except Fault Int32 :=
  if value < -2147483648 ∨ 2147483647 < value then .error .overflow
  else .ok (Int32.ofInt value)

def execute (op : Op) (left right : Int32) : Except Fault Int32 := do
  let value ← nativeWide op left.toInt right.toInt
  narrow (Int64.ofInt value).toInt

private theorem narrow_exact (value : Int) :
    (narrow value).map Int32.toInt =
      (match AriaScalarAst.checkedInt value with
       | some result => .ok result
       | none => .error .overflow) := by
  unfold narrow AriaScalarAst.checkedInt
  by_cases bound : -2147483648 ≤ value ∧ value < 2147483648
  · have ok : ¬ (value < -2147483648 ∨ 2147483647 < value) := by omega
    rw [if_neg ok, if_pos bound]
    change Except.ok (Int32.ofInt value).toInt = Except.ok value
    rw [Int32.toInt_ofInt_of_le bound.1 bound.2]
  · have overflow : value < -2147483648 ∨ 2147483647 < value := by omega
    rw [if_pos overflow, if_neg bound]
    rfl

theorem execute_matches_reference (op : Op) (left right : Int32) :
    (execute op left right).map Int32.toInt = reference op left.toInt right.toInt := by
  unfold execute reference
  rw [native_formula_exact]
  cases observed : referenceWide op left.toInt right.toInt with
  | error error => rfl
  | ok value =>
    have abs := wide_abs_bound op left right observed
    have exactWord : (Int64.ofInt value).toInt = value :=
      Int64.toInt_ofInt_of_le (by omega) (by omega)
    change (narrow (Int64.ofInt value).toInt).map Int32.toInt = _
    rw [exactWord]
    exact narrow_exact value

/-- A failed update produces a fault before committing the new value.
    On success the prefix and returnOld forms differ only by the result
    they expose. Both start with the saved lvalue read. -/
def executeUpdate (returnOld : Bool) (op : Op) (old right : Int32) :
    Except Fault (Int32 × Int32) := do
  let next ← execute op old right
  pure (next, if returnOld then old else next)

def referenceUpdate (returnOld : Bool) (op : Op) (old right : Int) :
    Except Fault (Int × Int) := do
  let next ← reference op old right
  pure (next, if returnOld then old else next)

theorem update_matches_reference (returnOld : Bool) (op : Op) (old right : Int32) :
    (executeUpdate returnOld op old right).map (fun (stored, result) => (stored.toInt, result.toInt)) =
      referenceUpdate returnOld op old.toInt right.toInt := by
  have agreement := (execute_matches_reference op old right).symm
  unfold executeUpdate referenceUpdate
  rw [agreement]
  cases execute op old right <;> cases returnOld <;> rfl

/-- Arithmetic subexpressions compose without introducing a different
    result or exposing a later fault before an earlier one. Choices can
    supply the inputs on each handler attempt independently. -/
inductive Expression where
  | input (index : Nat)
  | constant (value : Int32)
  | binary (op : Op) (left right : Expression)

def nativeEval (args : Nat → Int32) : Expression → Except Fault Int32
  | .input index => .ok (args index)
  | .constant value => .ok value
  | .binary op left right => do
    let l ← nativeEval args left
    let r ← nativeEval args right
    execute op l r

def referenceEval (args : Nat → Int) : Expression → Except Fault Int
  | .input index => .ok (args index)
  | .constant value => .ok value.toInt
  | .binary op left right => do
    let l ← referenceEval args left
    let r ← referenceEval args right
    reference op l r

theorem expression_matches_reference (args : Nat → Int32) (expression : Expression) :
    (nativeEval args expression).map Int32.toInt =
      referenceEval (fun i => (args i).toInt) expression := by
  induction expression with
  | input | constant => rfl
  | binary op left right ihLeft ihRight =>
    simp only [nativeEval, referenceEval, ← ihLeft, ← ihRight]
    cases nativeEval args left <;> cases nativeEval args right <;>
      first | rfl | exact execute_matches_reference _ _ _

#print axioms right_shift_value
#print axioms wide_abs_bound
#print axioms execute_matches_reference
#print axioms update_matches_reference
#print axioms expression_matches_reference

end AriaNativeCheckedIntOps
