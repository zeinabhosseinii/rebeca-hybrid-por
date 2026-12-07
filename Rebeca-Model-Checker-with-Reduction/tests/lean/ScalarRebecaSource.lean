import ScalarCppText

namespace AriaScalarRebecaSource

open AriaScalarAst
open AriaScalarCppText (Names)

abbrev Parser (α : Type) := List String → Option (α × List String)

private def consume (token : String) : List String → Option (List String)
  | actual :: tail => if actual == token then some tail else none
  | [] => none

private def identifier (name : String) : Bool :=
  match name.toList with
  | first :: chars => (first.isAlpha || first == '_') &&
      chars.all (fun c => c.isAlphanum || c == '_')
  | [] => false

private def literal : Parser Int
  | "true" :: tail => some (1, tail)
  | "false" :: tail => some (0, tail)
  | "-" :: digits :: tail => do
    let n ← digits.toNat?
    if toString n != digits then none else
      (checkedInt (-Int.ofNat n)).map (fun v => (v, tail))
  | digits :: tail => do
    let n ← digits.toNat?
    if toString n != digits then none else
      (checkedInt (Int.ofNat n)).map (fun v => (v, tail))
  | [] => none

private def separated (item : Parser α) (endToken : String) :
    Nat → List String → Option (List α × List String)
  | 0, _ => none
  | fuel + 1, items => do
    let (value, rest) ← item items
    match rest with
    | "," :: after =>
      let (more, tail) ← separated item endToken fuel after
      pure (value :: more, tail)
    | token :: tail => if token == endToken then some ([value], tail) else none
    | [] => none

private def nameIndex (name : String) : List String → Option Nat
  | [] => none
  | head :: rest => if head == name then some 0 else (nameIndex name rest).map Nat.succ

private def atom (nested : Parser Expr) (names : Names) : Parser Expr
  | "(" :: rest => do
    let (value, tail) ← nested rest
    pure (value, ← consume ")" tail)
  | "?" :: "(" :: rest => do
    let (values, tail) ← separated literal ")" rest.length rest
    pure (.choice values, tail)
  | token :: tail =>
    if let some i := nameIndex token names.fields then some (.field i, tail)
    else if let some i := nameIndex token names.parameters then some (.parameter i, tail)
    else (literal (token :: tail)).map (fun (n, remaining) => (.literal n, remaining))
  | [] => none

/-- Left associativity at one precedence level. The operand parser
    handles all operators with higher precedence. -/
private def foldOperator (symbol : String) (combine : Expr → Expr → Expr)
    (operand : Parser Expr) : Nat → Expr → Parser Expr
  | 0, result, input => some (result, input)
  | fuel + 1, result, input =>
    match input with
    | token :: tail =>
      if token == symbol then do
        let (right, rest) ← operand tail
        foldOperator symbol combine operand fuel (combine result right) rest
      else some (result, input)
    | [] => some (result, [])

private def precedence (symbol : String) (combine : Expr → Expr → Expr)
    (operand : Parser Expr) : Parser Expr := fun input => do
  let (left, rest) ← operand input
  foldOperator symbol combine operand rest.length left rest

private def expression (names : Names) : Nat → Parser Expr
  | 0 => fun _ => none
  | fuel + 1 => precedence "==" .equal
      (precedence "<" .less (precedence "+" .add (atom (expression names fuel) names)))

mutual
  private def statement (names : Names) : Nat → Parser Body
    | 0, _ => none
    | fuel + 1, "{" :: rest => block names fuel rest
    | _ + 1, ";" :: rest => some (.skip, rest)
    | fuel + 1, "if" :: "(" :: rest => do
      let (test, afterTest) ← expression names fuel rest
      let yesInput ← consume ")" afterTest
      let (yes, afterYes) ← statement names fuel yesInput
      match afterYes with
      | "else" :: noInput => do
        let (no, afterNo) ← statement names fuel noInput
        pure (.branch test yes no, afterNo)
      | tail => pure (.branch test yes .skip, tail)
    | fuel + 1, "assertion" :: "(" :: rest => do
      let (test, afterTest) ← expression names fuel rest
      let tail ← consume ")" afterTest >>= consume ";"
      pure (.assert test, tail)
    | fuel + 1, target :: "=" :: rest => do
      let index ← nameIndex target names.fields
      let (value, afterValue) ← expression names fuel rest
      pure (.assign index value, ← consume ";" afterValue)
    | _ + 1, _ => none

  private def block (names : Names) : Nat → Parser Body
    | 0, _ => none
    | _ + 1, "}" :: tail => some (.skip, tail)
    | fuel + 1, items => do
      let (first, rest) ← statement names fuel items
      let (next, tail) ← block names fuel rest
      pure (.seq first next, tail)
end

/-- Find candidates only at the current brace level. Nested message
    bodies cannot impersonate declarations. -/
private def candidates (signature : List String) : Nat → List String → List (List String)
  | _, [] => []
  | depth, token :: rest =>
    let found := candidates signature
      (if token == "{" then depth + 1 else if token == "}" then depth - 1 else depth) rest
    if depth == 0 && (token :: rest).take signature.length == signature then
      (token :: rest).drop signature.length :: found
    else found

private def enclosed : Nat → List String → List String → Option (List String)
  | _, [], _ => none
  | depth, "{" :: rest, acc => enclosed (depth + 1) rest ("{" :: acc)
  | 0, "}" :: _, acc => some acc.reverse
  | depth + 1, "}" :: rest, acc => enclosed depth rest ("}" :: acc)
  | depth, token :: rest, acc => enclosed depth rest (token :: acc)

private def readName : Parser String
  | name :: tail => if identifier name then some (name, tail) else none
  | [] => none

private def fields : Nat → List String → Option (List String)
  | 0, _ => none
  | _ + 1, "}" :: _ => some []
  | fuel + 1, "int" :: rest => do
    let (names, tail) ← separated readName ";" rest.length rest
    pure (names ++ (← fields fuel tail))
  | _ + 1, _ => none

private def parameters : Parser (List String)
  | ")" :: tail => some ([], tail)
  | input =>
    let parameter : Parser String := fun items => consume "int" items >>= readName
    separated parameter ")" input.length input

/-- The approved source is a single named non-inherited class and a
    finite, actor-local scalar handler. Out-of-fragment syntax inside
    the selected body is rejected. Other handlers are not interpreted. -/
def parseHandler (source actor handler : String) : Option (Names × Body) := do
  let tokens ← AriaScalarCppText.lex source
  let [capacity :: ")" :: "{" :: classTail] := candidates ["reactiveclass", actor, "("] 0 tokens | none
  let _ ← capacity.toNat?
  let memberTokens ← enclosed 0 classTail []
  let fieldNames ← match candidates ["statevars", "{"] 0 memberTokens with
    | [] => some []
    | [body] => fields body.length body
    | _ => none
  let [handlerTail] := candidates ["msgsrv", handler, "("] 0 memberTokens | none
  let (parameterNames, bodyInput) ← parameters handlerTail
  let all := fieldNames ++ parameterNames
  if all.eraseDups.length != all.length || bodyInput.head? != some "{" then none else
    let names : Names := ⟨fieldNames, parameterNames⟩
    let (body, _) ← statement names (bodyInput.length + 1) bodyInput
    pure (names, body)

def check (source cpp actor handler : String) (names : Names)
    (typed : Body) (native : AriaScalarCppText.Statement) : Bool :=
  match parseHandler source actor handler with
  | some (declared, parsed) =>
    declared.fields == names.fields && declared.parameters == names.parameters &&
      AriaScalarTranslationCertificate.check parsed typed &&
      AriaScalarCppText.check cpp actor handler names typed native
  | none => false

theorem accepted_source_run {source cpp actor handler : String} {names : Names}
    {typed : Body} {native : AriaScalarCppText.Statement}
    (accepted : check source cpp actor handler names typed native = true)
    (args : Arguments) (fields : Store) :
    ∃ parsed, parseHandler source actor handler = some (names, parsed) ∧
      AriaScalarAst.run args parsed fields = AriaScalarAst.run args native.lower fields := by
  cases h : parseHandler source actor handler with
  | none => simp [check, h] at accepted
  | some result =>
    obtain ⟨⟨actualFields, actualParams⟩, parsed⟩ := result
    obtain ⟨wantedFields, wantedParams⟩ := names
    have parts : ((actualFields == wantedFields && actualParams == wantedParams) &&
        AriaScalarTranslationCertificate.check parsed typed) = true ∧
        AriaScalarCppText.check cpp actor handler ⟨wantedFields, wantedParams⟩ typed native = true := by
      simpa only [check, h, Bool.and_eq_true] using accepted
    have inputs : (actualFields = wantedFields ∧ actualParams = wantedParams) ∧
        AriaScalarTranslationCertificate.check parsed typed = true := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using parts.1
    obtain ⟨⟨rfl, rfl⟩, reference⟩ := inputs
    exact ⟨parsed, rfl, (AriaScalarTranslationCertificate.accepted_same_run reference args fields).trans
      (AriaScalarCppText.accepted_same_run parts.2 args fields)⟩

open AriaLocalSviStorage AriaScalarSnapshot AriaScalarNative AriaUntimedReplay

/-- Compose the independent source parse with the verified snapshot
    model for any slot. The stored bytes and the native arithmetic still
    have to implement that model. -/
theorem accepted_restored_source_exact
    {source cpp actor handler : String} {names : Names} {typed : Body}
    {native : AriaScalarCppText.Statement}
    (accepted : check source cpp actor handler names typed native = true)
    (saved : Words) (slots width slot : Nat)
    (messages : saved.messages.length = slots) (senders : saved.senders.length = slots)
    (payloads : saved.payloads.length = slots)
    (fixed : ∀ row ∈ saved.payloads, row.length = width)
    (params fields : List Int) (selected : saved.payloads[slot]? = some (wordBytes (payload width params)))
    (store : saved.store = wordBytes (packInts fields))
    (fitsParams : ∀ v ∈ params, fitsInt v) (fitsFields : ∀ v ∈ fields, fitsInt v)
    (table tableAfter : Table) (index : Nat)
    (stored : SaveAt (pack saved) index table tableAfter) (out : AriaScalarAst.Result) :
    ∃ parsed, parseHandler source actor handler = some (names, parsed) ∧
      (let bytes := (tableAfter index).getD []
       let restored := restore slots width bytes
       let restoredParams := readInts params.length ((promote slot restored.payloads).headD [] |>.map Int.ofNat)
       let restoredFields := readInts fields.length (restored.store.map Int.ofNat)
       out ∈ replay (compileBody (fun i => restoredParams[i]?.getD 0) native.lower
         (fun i => restoredFields[i]?.getD 0)) ↔
         Executes (fun i => params[i]?.getD 0) parsed (fun i => fields[i]?.getD 0) out) := by
  let args : Arguments := fun i => params[i]?.getD 0
  let initial : Store := fun i => fields[i]?.getD 0
  obtain ⟨parsed, parsedSource, same⟩ := accepted_source_run accepted args initial
  refine ⟨parsed, parsedSource, ?_⟩
  apply (restored_slot_replay_exact native.lower saved slots width slot messages senders payloads fixed
    params fields selected store fitsParams fitsFields table tableAfter index stored out).trans
  change Executes args native.lower initial out ↔ Executes args parsed initial out
  rw [← scalar_body_exact args native.lower initial out, ← scalar_body_exact args parsed initial out, same]

#print axioms accepted_source_run
#print axioms accepted_restored_source_exact

end AriaScalarRebecaSource
