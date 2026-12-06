import LocalSviBody
import ArgumentBridge

namespace AriaLocalSviScalars

open AriaSendAnalysis AriaArgumentBridge AriaLocalSviGate AriaLocalSviBody

/-- Scalar values are represented by their promoted integer values.
    A Boolean is represented by 0 or 1. -/
def boolWord (b : Bool) : Int := if b then 1 else 0
def truth (n : Int) : Bool := n != 0

@[simp] theorem truth_boolWord (b : Bool) : truth (boolWord b) = b := by
  cases b <;> decide

def sourceCompare : Comparison → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .ge, a, b => decide (a ≥ b)
  | .gt, a, b => decide (a > b)

theorem source_compare_true (op : Comparison) (a b : Int) :
    sourceCompare op a b = true ↔ op.holds a b := by
  cases op <;> simp [sourceCompare, Comparison.holds]

theorem compiled_compare_agrees (op : Comparison) (a b : Int) :
    runMask op a b = sourceCompare op a b := by
  exact Bool.eq_iff_iff.mpr ((mask_matches_comparison op a b).trans (source_compare_true op a b).symm)

inductive Expr (Field Param : Type) where
  | literal (value : Int)
  | field (key : Field)
  | param (key : Param)
  | compare (op : Comparison) (left right : Expr Field Param)
  | not (arg : Expr Field Param)
  | and (left right : Expr Field Param)
  | or (left right : Expr Field Param)
  | positive (arg : Expr Field Param)

variable {Field Param : Type}

def Expr.source (fields : Field → Int) (params : Param → Int) : Expr Field Param → Int
  | .literal v => v
  | .field key => fields key
  | .param key => params key
  | .compare op left right =>
    boolWord (sourceCompare op (left.source fields params) (right.source fields params))
  | .not arg => boolWord (!truth (arg.source fields params))
  | .and left right => boolWord (truth (left.source fields params) && truth (right.source fields params))
  | .or left right => boolWord (truth (left.source fields params) || truth (right.source fields params))
  | .positive arg => arg.source fields params

/-- Reference for the lowered operand evaluator. The C++ control flow
    short-circuits logical operators. All admitted operands are pure
    and total, so reading the RHS cannot change the result or store. -/
def Expr.lowered (fields : Field → Int) (params : Param → Int) : Expr Field Param → Int
  | .literal v => v
  | .field key => fields key
  | .param key => params key
  | .compare op left right =>
    boolWord (runMask op (left.lowered fields params) (right.lowered fields params))
  | .not arg => boolWord (!truth (arg.lowered fields params))
  | .and left right =>
    if truth (left.lowered fields params) then boolWord (truth (right.lowered fields params)) else 0
  | .or left right =>
    if truth (left.lowered fields params) then 1 else boolWord (truth (right.lowered fields params))
  | .positive arg => arg.lowered fields params

theorem scalar_operands_agree (e : Expr Field Param) (fields : Field → Int) (params : Param → Int) :
    e.lowered fields params = e.source fields params := by
  induction e with
  | literal | field | param => rfl
  | compare op left right ihL ihR =>
    simp [Expr.lowered, Expr.source, ihL, ihR, compiled_compare_agrees]
  | not arg ih => simp [Expr.lowered, Expr.source, ih]
  | and left right ihL ihR =>
    simp only [Expr.lowered, ihL, ihR, Expr.source]
    cases truth (left.source fields params) <;> simp [boolWord]
  | or left right ihL ihR =>
    simp only [Expr.lowered, ihL, ihR, Expr.source]
    cases truth (left.source fields params) <;> simp [boolWord]
  | positive arg ih => exact ih

/-- Signed values reconstructed from their bit pattern. These functions
    describe little-endian bytes after projecting the native object
    representation into significance order. -/
def signed8 (word : Int) : Int := if word ≥ 128 then word - 256 else word
def signed16 (low high : Int) : Int :=
  let word := low + 256 * high
  if word ≥ 32768 then word - 65536 else word

theorem byte_roundtrip (n : Int) (lower : -128 ≤ n) (upper : n < 128) :
    signed8 (n % 256) = n := by
  unfold signed8
  split <;> omega

theorem short_roundtrip (n : Int) (lower : -32768 ≤ n) (upper : n < 32768) :
    signed16 (n % 256) (n / 256 % 256) = n := by
  dsimp only [signed16]
  split <;> omega

theorem int_roundtrip (n : Int) (lower : -2147483648 ≤ n) (upper : n < 2147483648) :
    signed (encode n) = n :=
  signed_encode n lower upper

inductive ScalarKind where
  | byte | short | int | boolean

def ScalarKind.representable : ScalarKind → Int → Prop
  | .byte, n => -128 ≤ n ∧ n < 128
  | .short, n => -32768 ≤ n ∧ n < 32768
  | .int, n => -2147483648 ≤ n ∧ n < 2147483648
  | .boolean, n => n = 0 ∨ n = 1

/-- Write/read convention of the signed fixed-width reference ABI.
    Out-of-range C++ signed assignments are a separate ABI obligation. -/
def ScalarKind.write : ScalarKind → Int → Int
  | .byte, n => signed8 (n % 256)
  | .short, n => signed16 (n % 256) (n / 256 % 256)
  | .int, n => signed (encode n)
  | .boolean, n => boolWord (truth n)

theorem scalar_write_roundtrip (kind : ScalarKind) (n : Int)
    (fits : kind.representable n) : kind.write n = n := by
  cases kind with
  | byte => exact byte_roundtrip n fits.1 fits.2
  | short => exact short_roundtrip n fits.1 fits.2
  | int => exact int_roundtrip n fits.1 fits.2
  | boolean =>
    rcases fits with zero | one
    · rw [zero]; decide
    · rw [one]; decide

/-- The order of the coefficient table used for packed Boolean fields. -/
def packBits : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * packBits rest

def unpackBits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, word => (word % 2 != 0) :: unpackBits n (word / 2)

theorem packed_boolean_roundtrip (bits : List Bool) :
    unpackBits bits.length (packBits bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp only [packBits, List.length_cons, unpackBits]
    · have low : (0 + 2 * packBits rest) % 2 = 0 := by omega
      have high : (0 + 2 * packBits rest) / 2 = packBits rest := by omega
      simp [low, high, ih]
    · have low : (1 + 2 * packBits rest) % 2 = 1 := by omega
      have high : (1 + 2 * packBits rest) / 2 = packBits rest := by omega
      simp [low, high, ih]

/-- The mask used by the native Boolean reader isolates one bit. -/
theorem boolean_mask_reads_bit (word slot : Nat) :
    ((word &&& 2 ^ slot) != 0) = word.testBit slot := by
  have isolated : word &&& 2 ^ slot = (if word.testBit slot then 2 ^ slot else 0) := by
    apply Nat.eq_of_testBit_eq
    intro bit
    simp only [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases same : slot = bit
    · subst bit
      cases word.testBit slot <;> simp
    · cases word.testBit slot <;> simp [same]
  rw [isolated]
  have nonzero : 2 ^ slot ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  cases word.testBit slot <;> simp [nonzero]

theorem decoded_bit_at (slots word slot : Nat) (inside : slot < slots) :
    (unpackBits slots word)[slot]? = some (word.testBit slot) := by
  induction slots generalizing word slot with
  | zero => omega
  | succ slots ih =>
    cases slot with
    | zero =>
      simp only [unpackBits, List.getElem?_cons_zero, Nat.testBit_zero]
      have residue : word % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases zero : word % 2 = 0
      · simp [zero]
      · have one : word % 2 = 1 := by omega
        simp [one]
    | succ slot =>
      have within : slot < slots := by omega
      simpa [unpackBits, Nat.testBit_div_two] using ih (word / 2) slot within

theorem packed_boolean_fits_byte (bits : List Bool) (atMostEight : bits.length ≤ 8) :
    packBits bits < 256 := by
  have bound (xs : List Bool) : packBits xs < 2 ^ xs.length := by
    induction xs with
    | nil => decide
    | cons h t ih =>
      cases h <;> simp [packBits, Nat.pow_succ] <;> omega
  calc
    packBits bits < 2 ^ bits.length := bound bits
    _ ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) atMostEight
    _ = 256 := rfl

/-- The admitted body grammar after Java has resolved the field/parameter
    bindings and established that all expressions are scalar. -/
inductive Body (Field Param : Type) where
  | skip
  | assign (field : Field) (expression : Expr Field Param)
  | seq (first second : Body Field Param)
  | branch (test : Expr Field Param) (yes no : Body Field Param)
  | parameterBranch (op : Comparison) (bound : Int) (body : Body Field Param)

abbrev Store (Field : Type) := Field → Int

def Body.toProgram [DecidableEq Field]
    (evaluate : Store Field → (Param → Int) → Expr Field Param → Int)
    (parameters : Int → Param → Int) (convert : Field → Int → Int) :
    Body Field Param → Program (Store Field)
  | .skip => .skip
  | .assign field expression => .assign (fun arg store key =>
      if key = field then convert field (evaluate store (parameters arg) expression) else store key)
  | .seq first second =>
    .seq (first.toProgram evaluate parameters convert) (second.toProgram evaluate parameters convert)
  | .branch test yes no =>
    .branch (fun arg store => truth (evaluate store (parameters arg) test))
      (yes.toProgram evaluate parameters convert) (no.toProgram evaluate parameters convert)
  | .parameterBranch op bound body => .parameterBranch op bound (body.toProgram evaluate parameters convert)

theorem normalized_body_is_local [DecidableEq Field] (body : Body Field Param)
    (evaluate : Store Field → (Param → Int) → Expr Field Param → Int)
    (parameters : Int → Param → Int) (convert : Field → Int → Int) :
    (body.toProgram evaluate parameters convert).localOnly = true := by
  induction body <;> simp_all [Body.toProgram, Program.localOnly]

theorem normalized_expressions_agree [DecidableEq Field] (body : Body Field Param)
    (parameters : Int → Param → Int) (convert : Field → Int → Int) :
    body.toProgram Expr.lowered parameters convert = body.toProgram Expr.source parameters convert := by
  have evaluators : (Expr.lowered : Store Field → (Param → Int) → Expr Field Param → Int) =
      Expr.source := by
    funext fields params e
    exact scalar_operands_agree e fields params
  rw [evaluators]

/-- Composes the operand proof with the local-body compiler theorem.
    The scalar assignment conversion is shared by the two semantics. -/
theorem compiled_typed_body_agrees [DecidableEq Field] (body : Body Field Param)
    (parameters : Int → Param → Int) (convert : Field → Int → Int)
    (arg : Int) (store : Store Field) :
    (body.toProgram Expr.source parameters convert).execute arg store =
      some ((compileInto (body.toProgram Expr.lowered parameters convert) .finish).run arg store) := by
  rw [normalized_expressions_agree]
  exact compiled_handler_agrees (normalized_body_is_local _ _ _ _) arg store

/-- Restoring each typed variable leaves the handler's outcome intact.
    This is the scalar-store boundary of the byte-layout round trip. -/
theorem restored_store_executes_same_body [DecidableEq Field]
    (body : Body Field Param) (parameters : Int → Param → Int) (kind : Field → ScalarKind)
    (arg : Int) (store : Store Field) (inRange : ∀ key, (kind key).representable (store key)) :
    let restored : Store Field := fun key => (kind key).write (store key)
    let convert := fun key value => (kind key).write value
    (body.toProgram Expr.source parameters convert).execute arg restored =
      some ((compileInto (body.toProgram Expr.lowered parameters convert) .finish).run arg store) := by
  dsimp only
  have exactStore : (fun key => (kind key).write (store key)) = store := by
    funext key
    exact scalar_write_roundtrip (kind key) (store key) (inRange key)
  rw [exactStore]
  exact compiled_typed_body_agrees body parameters _ arg store

#print axioms scalar_operands_agree
#print axioms byte_roundtrip
#print axioms short_roundtrip
#print axioms int_roundtrip
#print axioms packed_boolean_roundtrip
#print axioms packed_boolean_fits_byte
#print axioms boolean_mask_reads_bit
#print axioms decoded_bit_at
#print axioms compiled_typed_body_agrees
#print axioms restored_store_executes_same_body

end AriaLocalSviScalars
