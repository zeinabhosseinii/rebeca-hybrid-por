import NativeEmptyStorage

namespace AriaNativeSendText

open AriaResolvedSend AriaScalarCppText AriaVerifiedSendExport AriaSendSourceAudit
open AriaFttsTimingCertificate AriaFttsTimingCertificate.CheckedRun

structure Call where
  receiverLine : Nat
  emitted : Emitted

private def temp (index : Nat) : String := "temp" ++ toString index

def callTokens (index : Nat) (entry : Entry) (call : Call) : Option (List String) := do
  let .selfSend target args := entry.source | none
  let receiver := temp index
  let arguments ← lex call.emitted.arguments
  let timing ← lex call.emitted.timing
  let operands := (List.range args.length).flatMap fun n =>
    [",", "__aria_send_arg_" ++ toString n]
  pure (["(", "[", "&", "]", "(", ")", "{", "auto", "__aria_send_receiver", "=", "(",
    receiver, "=", "_ref_self", ",", "assertion", "(", receiver, "!", "=", "null", ",",
    "\"Null Pointer Exception in method \"", "+", "reactiveClassName", "+", "\".\"", "+",
    "methodName", "+", "\"line " ++ toString call.receiverLine ++ "\"", ")", ",", receiver, ")", ";"] ++
    arguments ++ timing ++ ["return", "__aria_send_receiver", "->", "_timed_msg_" ++ target,
    "(", "myID"] ++ operands ++ [",", "__aria_send_after", ",", "__aria_send_deadline",
    ")", ";", "}", "(", ")", ")", ";"])

private def callsTokens (index : Nat) : List Entry → List Call → Option (List String)
  | [], [] => some []
  | entry :: entries, call :: calls => do
    let first ← callTokens index entry call
    pure (first ++ (← callsTokens (index + 1) entries calls))
  | _, _ => none

def handlerTokens (actor handler : String) (params : List String)
    (entries : List Entry) (calls : List Call) : Option (List String) := do
  let body ← callsTokens 0 entries calls
  let temps := (List.range calls.length).flatMap fun n => [actor ++ "Actor", "*", temp n, ";"]
  pure (signature actor handler ++ nativeParameterTokens params ++
    [")", "{", "long", "arrayIndexChecker", "=", "0", ";"] ++ temps ++
    ["shift", "=", "1", ";", "#", "ifdef", "SAFE_MODE", "string", "reactiveClassName",
    "=", "this", "->", "getName", "(", ")", ";", "string", "methodName", "=",
    "\"" ++ handler ++ "\"", ";", "#", "endif", "#", "ifdef", "TTS", "#", "endif", "{"] ++
    body ++ ["}", "_RETURN_POINT_" ++ handler.toUpper, ":", "return", "0", ";", "}"])

def checkNativeHandler (cpp actor handler : String) (params : List String)
    (entries : List Entry) (calls : List Call) : Bool :=
  match handlerTokens actor handler params entries calls with
  | none => false
  | some tokens => matchesTokens cpp (signature actor handler) tokens

theorem checked_native_handler {cpp actor handler : String} {params : List String}
    {entries : List Entry} {calls : List Call}
    (accepted : checkNativeHandler cpp actor handler params entries calls = true) :
    ∃ items expected before after, lex cpp = some items ∧
      handlerTokens actor handler params entries calls = some expected ∧
      items = before ++ expected ++ after := by
  cases rendered : handlerTokens actor handler params entries calls with
  | none => simp [checkNativeHandler, rendered] at accepted
  | some expected =>
    obtain ⟨items, before, after, lexical, split⟩ :=
      checked_tokens_segment (sig := signature actor handler) (expected := expected)
        (by simpa only [checkNativeHandler, rendered] using accepted)
    exact ⟨items, expected, before, after, lexical, rfl, split⟩

/-- Check the actual C++ definition as a whole, then apply the semantics of
    its checked arguments and timing clauses. Preprocessing outside that
    definition, dispatch metadata and byte storage have separate obligations. -/
theorem accepted_handler_run
    {source cpp actor handler : String} {params : List String} {fields : List Field}
    {entries : List Entry} {calls : List Call} {contents : String → Nat → Int}
    {certificate : Covered (lookupFields fields contents) entries}
    (sourceOK : checkSourceProjection source actor handler params fields entries = true)
    (nativeOK : checkNativeHandler cpp actor handler params entries calls = true)
    (lowered : certify (lookupFields fields contents) entries (calls.map Call.emitted) = some certificate)
    (now maxTime priority : Int) (tag sender capacity : Nat)
    (state : AriaCertifiedFttsHandler.State)
    (clock : AriaScalarSnapshot.fitsInt now) (maximum : AriaScalarSnapshot.fitsInt maxTime) :
    (∃ body, entries.mapM entryTokens = some body ∧
      sourceParts source actor handler params = some (fields.flatMap fieldTokens, body.flatten)) ∧
    (∃ items expected before after, lex cpp = some items ∧
      handlerTokens actor handler params entries calls = some expected ∧
      items = before ++ expected ++ after) ∧
    execute AriaCheckedSendExpression.emitted checkedTimes AriaCertifiedFttsHandler.nativeBytes
      AriaCertifiedFttsHandler.insertNative now maxTime priority tag sender capacity state certificate.val =
    execute AriaCheckedSendExpression.reference referenceTimes AriaCertifiedFttsHandler.referenceBytes
      AriaCertifiedFttsHandler.insertReference now maxTime priority tag sender capacity state certificate.val := by
  exact ⟨(source_projection_iff _ _ _ _ _ _).mp sourceOK, checked_native_handler nativeOK,
    (certified_export_handler_exact lowered now maxTime priority tag sender capacity state clock maximum).2⟩

#print axioms accepted_handler_run

end AriaNativeSendText
