import NativeCheckedIntOps
import NativeHandlerConformance

namespace AriaNativeCheckedFloatCast

/-- Represent finite IEEE values by their exact numerator and positive
    denominator. This covers subnormals and both representations of zero. -/
inductive Value where
  | finite (numerator denominator : Int) (positive : 0 < denominator)
  | infinity
  | nan

def reference : Value → Option Int
  | .finite numerator denominator _ => AriaScalarAst.checkedInt (numerator.tdiv denominator)
  | .infinity | .nan => none

/-- The comparisons in the C++ helper use exactly representable double
    constants. Cross-multiplication uses the positive denominator. -/
def fitsBeforeTruncation : Value → Prop
  | .finite numerator denominator _ =>
    (-2147483649 : Int) * denominator < numerator ∧ numerator < 2147483648 * denominator
  | .infinity | .nan => False

instance (value : Value) : Decidable (fitsBeforeTruncation value) := by
  cases value <;> unfold fitsBeforeTruncation <;> infer_instance

def execute (value : Value) : Except AriaNativeCheckedIntOps.Fault Int32 :=
  if fitsBeforeTruncation value then
    match value with
    | .finite numerator denominator _ => .ok (Int32.ofInt (numerator.tdiv denominator))
    | .infinity | .nan => .error .overflow
  else .error .overflow

def observed : Except AriaNativeCheckedIntOps.Fault Int32 → Option Int
  | .ok value => some value.toInt
  | .error _ => none

/-- Both endpoints are open. In particular a finite value just below
    the minimum int can truncate to that minimum, so checking the
    closed int range before truncation would reject valid operations. -/
theorem finite_guard_exact (n d : Int) (positive : 0 < d) :
    ((-2147483649 : Int) * d < n ∧ n < 2147483648 * d) ↔
      (-2147483648 ≤ n.tdiv d ∧ n.tdiv d < 2147483648) := by
  by_cases nonnegative : 0 ≤ n
  · rw [Int.tdiv_eq_ediv_of_nonneg nonnegative]
    have lower := Int.ediv_nonneg nonnegative (Int.le_of_lt positive)
    rw [Int.ediv_lt_iff_lt_mul positive]
    omega
  · have negNonnegative : 0 ≤ -n := by omega
    have trunc : n.tdiv d = -((-n) / d) := by
      have negated := Int.neg_tdiv (-n) d
      rw [Int.neg_neg, Int.tdiv_eq_ediv_of_nonneg negNonnegative] at negated
      exact negated
    have upper := Int.ediv_nonneg negNonnegative (Int.le_of_lt positive)
    have threshold : (-n) / d < 2147483649 ↔ -n < 2147483649 * d :=
      Int.ediv_lt_iff_lt_mul positive
    rw [trunc]
    constructor
    · intro comparisons
      have fits : (-n) / d < 2147483649 := threshold.mpr (by omega)
      omega
    · intro result
      have fits : -n < 2147483649 * d := threshold.mp (by omega)
      omega

theorem execute_matches_reference (value : Value) : observed (execute value) = reference value := by
  cases value with
  | infinity => rfl
  | nan => rfl
  | finite n d positive =>
    have agreement := finite_guard_exact n d positive
    by_cases before : fitsBeforeTruncation (.finite n d positive)
    · have after := agreement.mp before
      rw [execute, if_pos before]
      simp only [observed, reference, AriaScalarAst.checkedInt, if_pos after]
      rw [Int32.toInt_ofInt_of_le after.1 after.2]
    · have after : ¬ (-2147483648 ≤ n.tdiv d ∧ n.tdiv d < 2147483648) :=
        fun fits => before (agreement.mpr fits)
      simp [execute, before, observed, reference, AriaScalarAst.checkedInt, after]

theorem reports_overflow_iff (value : Value) :
    execute value = .error .overflow ↔ reference value = none := by
  cases value with
  | infinity => simp [execute, fitsBeforeTruncation, reference]
  | nan => simp [execute, fitsBeforeTruncation, reference]
  | finite n d positive =>
    have agreement := execute_matches_reference (.finite n d positive)
    rw [← agreement]
    by_cases fits : fitsBeforeTruncation (.finite n d positive)
    · simp [execute, fits, observed]
    · simp [execute, fits, observed]

/-- Integer operations following two conversions preserve the same
    left-to-right fault propagation and the exact successful result. -/
theorem cast_operands_agree (op : AriaNativeCheckedIntOps.Op) (left right : Value) :
    let native : Except AriaNativeCheckedIntOps.Fault Int32 := do
      let l ← execute left
      let r ← execute right
      AriaNativeCheckedIntOps.execute op l r
    let castReference := fun v => match reference v with
      | some value => Except.ok value
      | none => Except.error AriaNativeCheckedIntOps.Fault.overflow
    let expected : Except AriaNativeCheckedIntOps.Fault Int := do
      let l ← castReference left
      let r ← castReference right
      AriaNativeCheckedIntOps.reference op l r
    native.map Int32.toInt = expected := by
  dsimp only
  rw [← execute_matches_reference left, ← execute_matches_reference right]
  have onlyOverflow (value : Value) (fault : AriaNativeCheckedIntOps.Fault)
      (err : execute value = .error fault) : fault = .overflow := by
    cases value <;> simp_all [execute]
    rename_i n d positive
    split at err <;> simp_all
  cases l : execute left with
  | error fault =>
    have same := onlyOverflow left fault l
    subst fault
    rfl
  | ok leftValue =>
    cases r : execute right with
    | error fault =>
      have same := onlyOverflow right fault r
      subst fault
      rfl
    | ok rightValue =>
      exact AriaNativeCheckedIntOps.execute_matches_reference op leftValue rightValue

/-- Replay can select a floating operand from any finite reference
    choice tree. The result (including a failed conversion) belongs
    precisely to a leaf of that tree. -/
theorem cast_replay_outcomes_exact
    (tree : AriaUntimedReplay.Tree Value) (result : Option Int) :
    (∃ path, (AriaNativeHandlerConformance.attempt tree path).map
        (fun value => observed (execute value)) = some result) ↔
      ∃ value ∈ AriaUntimedReplay.replay tree, reference value = result := by
  constructor
  · rintro ⟨path, ran⟩
    cases attempt : AriaNativeHandlerConformance.attempt tree path with
    | none => simp [attempt] at ran
    | some value =>
      have leaf := (AriaNativeHandlerConformance.attempt_outcomes_exact tree value).mp ⟨path, attempt⟩
      exact ⟨value, leaf, by simpa [attempt, execute_matches_reference] using ran⟩
  · rintro ⟨value, leaf, rfl⟩
    obtain ⟨path, ran⟩ := (AriaNativeHandlerConformance.attempt_outcomes_exact tree value).mpr leaf
    exact ⟨path, by simp [ran, execute_matches_reference]⟩

#print axioms finite_guard_exact
#print axioms execute_matches_reference
#print axioms reports_overflow_iff
#print axioms cast_operands_agree
#print axioms cast_replay_outcomes_exact

end AriaNativeCheckedFloatCast
