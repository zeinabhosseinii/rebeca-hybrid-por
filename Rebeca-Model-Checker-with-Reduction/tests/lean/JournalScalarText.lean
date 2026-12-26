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

def checkArithmeticHeader (header : String) : Bool :=
  let normalized := normalizeHeader header
  match lex additionText, lex narrowingText with
  | some addTokens, some narrowTokens =>
    matchesTokens normalized ["constexpr", "int", "ariaCheckedIntAdd", "("] addTokens &&
      matchesTokens normalized ["constexpr", "int", "ariaNarrowInt", "("] narrowTokens
  | _, _ => false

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

end AriaJournalScalarText
