import ScalarRebecaSource
import JournalDispatchSymbols

namespace AriaJournalScalarText

open AriaScalarAst AriaScalarCppText

/-- This text checker covers the deterministic scalar grammar. The
    journal backend uses a case-sensitive return symbol. Its dynamic
    choice cursor needs its own text-level model. -/
def tokens (actor handler : String) (names : Names) (body : Statement) : Option (List String) := do
  let (_, sites) ← (body.render names).run []
  if !sites.isEmpty then failure
  let emitted ← handlerTokens actor handler names body
  let oldLabel := "_RETURN_POINT_" ++ handler.toUpper
  let journalLabel := "_RETURN_POINT_" ++ AriaJournalDispatchSymbols.symbol handler
  pure (emitted.map fun item => if item = oldLabel then journalLabel else item)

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

end AriaJournalScalarText
