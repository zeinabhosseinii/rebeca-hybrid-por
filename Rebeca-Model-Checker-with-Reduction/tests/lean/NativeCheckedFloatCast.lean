import NativeCheckedIntOps
import NativeHandlerConformance

namespace AriaNativeCheckedFloatCast

/-- Represent finite IEEE values by their exact numerator and positive
    denominator. This covers subnormals and both representations of zero. -/
inductive Value where
  | finite (numerator denominator : Int) (positive : 0 < denominator)
  | infinity
  | nan

/-- Signed destinations supported by the emitted floating cast. -/
inductive Target where
  | byte | short | int

def Target.limit : Target → Int
  | .byte => 128
  | .short => 32768
  | .int => 2147483648

def Target.Word : Target → Type
  | .byte => Int8
  | .short => Int16
  | .int => Int32

def Target.encode : (target : Target) → Int → target.Word
  | .byte => Int8.ofInt
  | .short => Int16.ofInt
  | .int => Int32.ofInt

def Target.decode : (target : Target) → target.Word → Int
  | .byte => Int8.toInt
  | .short => Int16.toInt
  | .int => Int32.toInt

theorem encode_decode (target : Target) (value : Int)
    (lo : -target.limit ≤ value) (hi : value < target.limit) :
    target.decode (target.encode value) = value := by
  cases target with
  | byte => exact Int8.toInt_ofInt_of_le lo hi
  | short => exact Int16.toInt_ofInt_of_le lo hi
  | int => exact Int32.toInt_ofInt_of_le lo hi

def referenceFor (target : Target) : Value → Option Int
  | .finite numerator denominator _ =>
    let result := numerator.tdiv denominator
    if -target.limit ≤ result ∧ result < target.limit then some result else none
  | .infinity | .nan => none

/-- Cross-multiplication of the double comparisons by a positive
    denominator. The integer endpoints are exactly representable. -/
def fitsBeforeTruncation (target : Target) : Value → Prop
  | .finite numerator denominator _ =>
    -((target.limit + 1) * denominator) < numerator ∧ numerator < target.limit * denominator
  | .infinity | .nan => False

instance (target : Target) (value : Value) : Decidable (fitsBeforeTruncation target value) := by
  cases value <;> unfold fitsBeforeTruncation <;> infer_instance

def executeFor (target : Target) (value : Value) :
    Except AriaNativeCheckedIntOps.Fault target.Word :=
  if fitsBeforeTruncation target value then
    match value with
    | .finite numerator denominator _ => .ok (target.encode (numerator.tdiv denominator))
    | .infinity | .nan => .error .overflow
  else .error .overflow

def observedFor (target : Target) : Except AriaNativeCheckedIntOps.Fault target.Word → Option Int
  | .ok value => some (target.decode value)
  | .error _ => none

theorem finite_guard_exact (target : Target) (n d : Int) (positive : 0 < d) :
    fitsBeforeTruncation target (.finite n d positive) ↔
      (-target.limit ≤ n.tdiv d ∧ n.tdiv d < target.limit) := by
  have limitPositive : 0 < target.limit := by cases target <;> decide
  have upperProduct : 0 < target.limit * d := Int.mul_pos limitPositive positive
  have lowerProduct : 0 < (target.limit + 1) * d := Int.mul_pos (by omega) positive
  unfold fitsBeforeTruncation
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
    have threshold : (-n) / d < target.limit + 1 ↔ -n < (target.limit + 1) * d :=
      Int.ediv_lt_iff_lt_mul positive
    rw [trunc]
    constructor
    · intro comparisons
      have fits := threshold.mpr (by omega)
      omega
    · intro result
      have fits := threshold.mp (by omega)
      omega

theorem execute_for_matches_reference (target : Target) (value : Value) :
    observedFor target (executeFor target value) = referenceFor target value := by
  cases value with
  | infinity => rfl
  | nan => rfl
  | finite n d positive =>
    have agreement := finite_guard_exact target n d positive
    by_cases before : fitsBeforeTruncation target (.finite n d positive)
    · have after := agreement.mp before
      simp [executeFor, before, observedFor, referenceFor, after,
        encode_decode target _ after.1 after.2]
    · have after : ¬ (-target.limit ≤ n.tdiv d ∧ n.tdiv d < target.limit) :=
        fun fits => before (agreement.mpr fits)
      simp [executeFor, before, observedFor, referenceFor, after]

theorem reports_overflow_iff (target : Target) (value : Value) :
    executeFor target value = .error .overflow ↔ referenceFor target value = none := by
  rw [← execute_for_matches_reference]
  cases value with
  | infinity => simp [executeFor, fitsBeforeTruncation, observedFor]
  | nan => simp [executeFor, fitsBeforeTruncation, observedFor]
  | finite n d positive =>
    by_cases fits : fitsBeforeTruncation target (.finite n d positive) <;>
      simp [executeFor, fits, observedFor]

abbrev reference := referenceFor .int
abbrev execute := executeFor .int
abbrev observed := observedFor .int

theorem execute_matches_reference (value : Value) : observed (execute value) = reference value :=
  execute_for_matches_reference .int value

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
    cases value <;> simp_all [execute, executeFor]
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
    (target : Target) (tree : AriaUntimedReplay.Tree Value) (result : Option Int) :
    (∃ path, (AriaNativeHandlerConformance.attempt tree path).map
        (fun value => observedFor target (executeFor target value)) = some result) ↔
      ∃ value ∈ AriaUntimedReplay.replay tree, referenceFor target value = result := by
  constructor
  · rintro ⟨path, ran⟩
    cases attempt : AriaNativeHandlerConformance.attempt tree path with
    | none => simp [attempt] at ran
    | some value =>
      have leaf := (AriaNativeHandlerConformance.attempt_outcomes_exact tree value).mp ⟨path, attempt⟩
      exact ⟨value, leaf, by simpa [attempt, execute_for_matches_reference] using ran⟩
  · rintro ⟨value, leaf, rfl⟩
    obtain ⟨path, ran⟩ := (AriaNativeHandlerConformance.attempt_outcomes_exact tree value).mpr leaf
    exact ⟨path, by simp [ran, execute_for_matches_reference]⟩

inductive Format where
  | binary32 | binary64

def Format.byteWidth : Format → Nat
  | .binary32 => 4
  | .binary64 => 8

def Format.fractionWidth : Format → Nat
  | .binary32 => 23
  | .binary64 => 52

def Format.exponentWidth : Format → Nat
  | .binary32 => 8
  | .binary64 => 11

def Format.bias : Format → Int
  | .binary32 => 127
  | .binary64 => 1023

def readLittleEndian : List Nat → Nat
  | [] => 0
  | byte :: rest => byte + 256 * readLittleEndian rest

def exactDyadic (significand exponent : Int) : Value :=
  if 0 ≤ exponent then
    .finite (significand * 2 ^ exponent.toNat) 1 (by decide)
  else
    .finite significand (2 ^ (-exponent).toNat) (Int.pow_pos (by decide))

/-- Interpret bytes of a little-endian IEEE parameter. Subnormal
    significands have no implicit leading bit. -/
def decodeParameter (format : Format) (bytes : List Nat) : Value :=
  let word := readLittleEndian (bytes.take format.byteWidth)
  let fractionBase := 2 ^ format.fractionWidth
  let exponentBase := 2 ^ format.exponentWidth
  let fraction := word % fractionBase
  let exponent := (word / fractionBase) % exponentBase
  let negative := word / (fractionBase * exponentBase) % 2 = 1
  if exponent = exponentBase - 1 then
    if fraction = 0 then .infinity else .nan
  else
    let significand : Int := if exponent = 0 then fraction else fractionBase + fraction
    let power := (if exponent = 0 then 1 else (exponent : Int)) -
      format.bias - format.fractionWidth
    exactDyadic (if negative then -significand else significand) power

open AriaLocalSviStorage AriaNativeRuntimeRefinement AriaNativeRuntimeInvariants in
/-- Connect byte-table restoration to a checked conversion of a selected
    floating parameter. The payload offset is supplied by the layout. -/
theorem restored_parameter_cast_exact (target : Target) (format : Format)
    {order : List Nat → List Nat} {before after : Table}
    {saved : Words} {slots width index slot offset : Nat} {row : List Nat}
    (layout : WellPacked saved slots width)
    (stored : probe before (pack saved) (order (pack saved)) = some index)
    (later : InternRun order (writeBytes before (pack saved) index) after)
    (selected : saved.payloads[slot]? = some row)
    (inPayload : offset + format.byteWidth ≤ width) :
    let restored := restore slots width ((after index).getD [])
    ∃ bytes, restored.payloads[slot]? = some bytes ∧
      format.byteWidth ≤ (bytes.drop offset).length ∧
      observedFor target (executeFor target (decodeParameter format (bytes.drop offset))) =
        referenceFor target (decodeParameter format (row.drop offset)) := by
  dsimp only
  rw [intern_restores_after_any_later_stores layout stored later]
  have rowWidth := layout.2.2.2 row (List.mem_of_getElem? selected)
  refine ⟨row, selected, ?_, execute_for_matches_reference _ _⟩
  rw [List.length_drop, rowWidth]
  omega

#print axioms finite_guard_exact
#print axioms execute_for_matches_reference
#print axioms reports_overflow_iff
#print axioms cast_operands_agree
#print axioms cast_replay_outcomes_exact
#print axioms restored_parameter_cast_exact

end AriaNativeCheckedFloatCast
