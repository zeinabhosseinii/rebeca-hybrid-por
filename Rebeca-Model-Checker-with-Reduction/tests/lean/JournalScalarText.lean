import ScalarRebecaSource
import JournalDispatchSymbols

namespace AriaJournalScalarText

open AriaScalarAst AriaScalarCppText

/-- The journal uses a case-sensitive return symbol and a dynamic
    choice cursor. Check both the choice widths and the replay tail. -/
def tokens (actor handler : String) (names : Names) (body : Statement) : Option (List String) :=
  handlerTokens actor handler names body true
    (some ("_RETURN_POINT_" ++ AriaJournalDispatchSymbols.symbol handler))

def matchesCpp (cpp actor handler : String) (names : Names) (native : Statement) : Bool :=
  match tokens actor handler names native with
  | none => false
  | some expected => matchesTokens cpp (signature actor handler) expected

def check (source cpp actor handler : String) (native : Statement) : Bool :=
  match AriaScalarRebecaSource.parseHandler source actor handler with
  | none => false
  | some (names, reference) =>
    matchesCpp cpp actor handler names native &&
      AriaScalarTranslationCertificate.check reference native.lower

/-- An accepted handler has the expected full C++ token segment and
    agrees with the independently parsed source for every scalar store. -/
theorem accepted_source_cpp_run {source cpp actor handler : String} {native : Statement}
    (accepted : check source cpp actor handler native = true) :
    ∃ names reference items expected before after,
      AriaScalarRebecaSource.parseHandler source actor handler = some (names, reference) ∧
      lex cpp = some items ∧ tokens actor handler names native = some expected ∧
      items = before ++ expected ++ after ∧
      ∀ args store, run args reference store = run args native.lower store := by
  cases parsed : AriaScalarRebecaSource.parseHandler source actor handler with
  | none => simp [check, parsed] at accepted
  | some handlerBody =>
    obtain ⟨names, reference⟩ := handlerBody
    simp only [check, parsed, Bool.and_eq_true] at accepted
    cases rendered : tokens actor handler names native with
    | none => simp [matchesCpp, rendered] at accepted
    | some expected =>
      have exactText := checked_tokens_segment
        (sig := signature actor handler) (expected := expected)
        (by simpa only [matchesCpp, rendered] using accepted.1)
      obtain ⟨items, before, after, lexical, segment⟩ := exactText
      exact ⟨names, reference, items, expected, before, after, rfl, lexical, rendered, segment,
        AriaScalarTranslationCertificate.accepted_same_run accepted.2⟩

/-- Normalize the line continuations used by generated header macros.
    Ordinary handler text still uses the stricter unnormalized lexer. -/
def normalizeHeader (header : String) : String :=
  String.join ((header.replace "\r\n" "\n").splitOn "\\\n")

def additionText : String :=
  "constexpr int ariaCheckedIntAdd(AriaIntAddOperands operands) { return ariaNarrowInt(static_cast<std::int64_t>(operands.left) + operands.right, \"Signed 32-bit integer addition overflow\"); }"

def narrowingText : String :=
  "constexpr int ariaNarrowInt(std::int64_t value, const char* message) { return value < std::numeric_limits<int>::min() || value > std::numeric_limits<int>::max() ? throw IntOverflowException(message) : static_cast<int>(value); }"

def integerDefinitions : List (List String × String) :=
  [(["struct", "AriaIntAddOperands", "{"],
    "struct AriaIntAddOperands { int left; int right; };"),
   (["enum", "class", "AriaIntOp", "{"],
    "enum class AriaIntOp { add, subtract, multiply, divide, remainder, leftShift, rightShift };"),
   (["constexpr", "int", "ariaCheckedIntAdd", "("], additionText),
   (["constexpr", "int", "ariaNarrowInt", "("], narrowingText),
   (["constexpr", "std", "::", "int64_t", "ariaIntDivide", "("],
    "constexpr std::int64_t ariaIntDivide(std::int64_t left, std::int64_t right, bool remainder) { return right == 0 ? throw InvalidIntOperationException(\"Integer division or remainder by zero\") : (remainder ? left % right : left / right); }"),
   (["constexpr", "std", "::", "int64_t", "ariaIntShiftScale", "("],
    "constexpr std::int64_t ariaIntShiftScale(std::int64_t count) { return count < 0 || count >= 32 ? throw InvalidIntOperationException(\"Integer shift count outside [0, 31]\") : std::int64_t(1) << count; }"),
   (["constexpr", "std", "::", "int64_t", "ariaIntShiftRight", "("],
    "constexpr std::int64_t ariaIntShiftRight(std::int64_t left, std::int64_t scale) { return left >= 0 ? left / scale : -1 - ((-1 - left) / scale); }"),
   (["constexpr", "std", "::", "int64_t", "ariaWideInt", "("],
    "constexpr std::int64_t ariaWideInt(std::int64_t left, std::int64_t right, AriaIntOp operation) {
      return operation == AriaIntOp::add ? left + right
        : operation == AriaIntOp::subtract ? left - right
        : operation == AriaIntOp::multiply ? left * right
        : operation == AriaIntOp::divide ? ariaIntDivide(left, right, false)
        : operation == AriaIntOp::remainder ? ariaIntDivide(left, right, true)
        : operation == AriaIntOp::leftShift ? left * ariaIntShiftScale(right)
        : ariaIntShiftRight(left, ariaIntShiftScale(right)); }"),
   (["constexpr", "int", "ariaCheckedInt", "("],
    "constexpr int ariaCheckedInt(AriaIntAddOperands operands, AriaIntOp operation) {
      return ariaNarrowInt(ariaWideInt(operands.left, operands.right, operation),
                          \"Signed 32-bit integer arithmetic overflow\"); }"),
   (["struct", "AriaIntTarget", "{"],
    "struct AriaIntTarget { int* address; int original; };"),
   (["inline", "AriaIntTarget", "ariaIntTarget", "("],
    "inline AriaIntTarget ariaIntTarget(int& destination) { return {&destination, destination}; }"),
   (["struct", "AriaIntUpdate", "{"],
    "struct AriaIntUpdate { AriaIntTarget target; int right; };"),
   (["inline", "int", "&", "ariaUpdateInt", "("],
    "inline int& ariaUpdateInt(AriaIntUpdate update, AriaIntOp operation) {
      const int result = ariaCheckedInt({update.target.original, update.right}, operation);
      return *update.target.address = result; }"),
   (["inline", "int", "ariaPostUpdateInt", "("],
    "inline int ariaPostUpdateInt(int& destination, AriaIntOp operation) {
      const int original = destination;
      destination = ariaCheckedInt({original, 1}, operation);
      return original; }")]

def checkArithmeticHeader (header : String) : Bool :=
  let normalized := normalizeHeader header
  integerDefinitions.all fun (signature, text) =>
    match lex text with
    | some expected => matchesTokens normalized signature expected
    | none => false

def checkWithArithmetic (header source cpp actor handler : String) (native : Statement) : Bool :=
  checkArithmeticHeader header && check source cpp actor handler native

theorem checked_arithmetic_handler
    (accepted : checkWithArithmetic header source cpp actor handler native = true) :
    checkArithmeticHeader header = true ∧ check source cpp actor handler native = true := by
  simpa only [checkWithArithmetic, Bool.and_eq_true] using accepted

/-- Pair the successful check of the emitted helper text with the
    arithmetic model's statement for every signed operand. -/
theorem checked_header_addition_exact
    (accepted : checkArithmeticHeader header = true) :
    checkArithmeticHeader header = true ∧
    (∀ left right : Int32,
      AriaNativeCheckedIntAdd.referenceResult (AriaNativeCheckedIntAdd.execute left right) =
        checkedInt (left.toInt + right.toInt)) :=
  ⟨accepted, AriaNativeCheckedIntAdd.execute_matches_reference⟩

/-- Pair the checked generated definitions with the existing arithmetic
    and update models, including all modeled fault results. -/
theorem checked_integer_helpers_exact
    (accepted : checkArithmeticHeader header = true) :
    checkArithmeticHeader header = true ∧
    (∀ op (left right : Int32),
      (AriaNativeCheckedIntOps.execute op left right).map Int32.toInt =
        AriaNativeCheckedIntOps.reference op left.toInt right.toInt) ∧
    (∀ returnOld op (old right : Int32),
      (AriaNativeCheckedIntOps.executeUpdate returnOld op old right).map
        (fun (stored, value) => (stored.toInt, value.toInt)) =
      AriaNativeCheckedIntOps.referenceUpdate returnOld op old.toInt right.toInt) :=
  ⟨accepted, AriaNativeCheckedIntOps.execute_matches_reference,
    AriaNativeCheckedIntOps.update_matches_reference⟩

end AriaJournalScalarText
