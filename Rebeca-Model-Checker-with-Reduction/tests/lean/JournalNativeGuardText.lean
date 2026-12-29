import JournalJavaArraySend
import ScalarCppText

namespace AriaJournalNativeGuardText

open Lean AriaJournalJavaArraySend

private def items (node : Json) : Option (List Json) := node.getArr?.toOption.map Array.toList
private def field (node : Json) (name : String) : Option Json := (node.getObjVal? name).toOption
private def nameField (node : Json) (name : String) : Option String :=
  (node.getObjValAs? String name).toOption

private def guardTokens (param : String) : LogicalTree Nat → List String
  | .leaf n => ["(", param, "==", toString n, ")"]
  | .node isAnd left right =>
    ["("] ++ guardTokens param left ++ (if isAnd then ["&", "&"] else ["|", "|"]) ++
      guardTokens param right ++ [")"]

private def guardSignature (actor handler : String) : List String :=
  ["long", actor ++ "Actor", "::", "msgsrv" ++ handler, "("]

private def definitionTokens (actor handler : String) (params body : List String) :
    List String :=
  guardSignature actor handler ++ params ++ [")", "{", "long",
    "arrayIndexChecker", "=", "0", ";", "shift", "=", "1", ";",
    "#", "ifdef", "SAFE_MODE", "string", "reactiveClassName", "=", "this", "->", "getName",
    "(", ")", ";", "string", "methodName", "=", "\"" ++ handler ++ "\"", ";", "#", "endif",
    "#", "ifdef", "TTS", "#", "endif", "{", "assertion", "("] ++
    body ++ [")", ";", "}",
      "_RETURN_POINT_ARIA_JOURNAL_MSG_" ++ handler, ":", "return", "0", ";", "}"]

private def guardDefinition (actor handler param : String) (guard : LogicalTree Nat) :=
  definitionTokens actor handler ["int", "_ref_" ++ param] (guardTokens ("_ref_" ++ param) guard)

/-- Check the complete definition of a single-int assertion handler. -/
def checkNativeGuard (cpp actor handler param : String) (guard : LogicalTree Nat) : Bool :=
  AriaScalarCppText.matchesTokens cpp (guardSignature actor handler)
    (guardDefinition actor handler param guard)

theorem checked_native_guard {cpp actor handler param guard}
    (checked : checkNativeGuard cpp actor handler param guard = true) :
    ∃ items before after, AriaScalarCppText.lex cpp = some items ∧
      items = before ++ guardDefinition actor handler param guard ++ after :=
  AriaScalarCppText.checked_tokens_segment (sig := guardSignature actor handler)
    (expected := guardDefinition actor handler param guard) checked

private def exportedGuard (param : String) : Nat → Json → Option (LogicalTree Nat)
  | 0, _ => none
  | fuel + 1, node => do
    let [.str "binary", .str op, left, right] ← items node | none
    if op == "&&" || op == "||" then
      return .node (op == "&&") (← exportedGuard param fuel left) (← exportedGuard param fuel right)
    else if op == "==" then
      let [.str "term", .str name, .str "method-param-variable", ty, indices, suffix] ← items left | none
      let [.str "literal", typeNode, .str value] ← items right | none
      let [.str "type", .str kind] ← items typeNode | none
      let n ← value.toNat?
      if !["byte", "short", "int"].contains kind || n > 2147483647 then none else
        if name == param && items ty == some [.str "type", .str "int"] &&
            items indices == some [] && items suffix == some [.str "absent"] then
          return .leaf n
        else none
    else none

termination_by structural fuel _ => fuel

private def assertionOperand (body : Json) : Option Json := do
  let [.str "block", statements] ← items body | none
  let [call] ← items statements | none
  let [.str "term", .str "assertion", .str "built-in-method", _, indices, suffix] ← items call | none
  if items indices != some [] then none else
    let [.str "args", args] ← items suffix | none
    let [guard] ← items args | none
    return guard

private def singleIntParameter (param : String) (msg : Json) : Bool :=
  (field msg "parameters" >>= items) == some [
    .arr #[.str "parameter", .str param, .arr #[.str "type", .str "int"]]]

def exportedAssertionGuard (exported actor handler param : String) : Option (LogicalTree Nat) := do
  let ast ← (Json.parse exported).toOption
  let cls ← (← items (← field ast "classes")).find? (fun row => nameField row "actor" == some actor)
  let msg ← (← items (← field cls "handlers")).find? (fun row => nameField row "name" == some handler)
  if !singleIntParameter param msg then none else
    let operand ← field msg "body" >>= assertionOperand
    exportedGuard param exported.length operand

def checkExportedGuard (exported actor handler param : String) (guard : LogicalTree Nat) : Bool :=
  (exportedAssertionGuard exported actor handler param).map (guardTokens param) ==
    some (guardTokens param guard)

private def scalarParam (node : Json) : Option (String × String) := do
  let [.str "parameter", .str name, ty] ← items node | none
  let [.str "type", .str kind] ← items ty | none
  if ["int", "boolean"].contains kind then some (name, kind) else none

private def indexTokens (bound line : Nat) : Option (List String) :=
  AriaScalarCppText.lex ("([&](long checkedIndex) { assertion(checkedIndex >= 0 && checkedIndex <" ++ toString bound ++ ", string(\"Array index out of bound: \") + to_string(checkedIndex) + \", method \\\"\" + reactiveClassName + \".\" + methodName + \"\\\" line " ++ toString line ++ "\"); return checkedIndex; })")

private def operandTokens (line : Nat) (params : List (String × String)) : Nat → Json → Option (List String)
  | 0, _ => none
  | fuel + 1, node => do
    match ← items node with
    | [.str "term", .str name, .str "method-param-variable", ty, indices, suffix] =>
      let [.str "type", .str kind] ← items ty | none
      if params.contains (name, kind) &&
          items indices == some [] && items suffix == some [.str "absent"] then
        some ["_ref_" ++ name]
      else none
    | [.str "term", .str name, .str scope, ty, indices, suffix] =>
      if items suffix != some [.str "absent"] then none else
        match ← items indices with
        | [] =>
          if scope == "known-rebec" || scope == "state-variable" ||
              (scope == "reserved-word" && name == "self") then some ["_ref_" ++ name]
          else none
        | [index] =>
          let [.str "array", _, dims] ← items ty | none
          let [size] ← items dims | none
          let bound ← size.getNat?.toOption
          let checker ← indexTokens bound line
          return ["_ref_" ++ name, "["] ++ checker ++ ["("] ++
            (← operandTokens line params fuel index) ++ [")", "]"]
        | _ => none
    | [.str "cast", ty, operand] =>
      let [.str "type", .str target] ← items ty | none
      let arg ← operandTokens line params fuel operand
      if ["short", "byte"].contains target then
        return ["ariaJournalNarrow", "<", target, ">", "("] ++ arg ++ [")"]
      if target == "int" || target == "boolean" then
        return ["(", "(", target, ")"] ++ arg ++ [")"]
      if sameActorOperand target operand then
        return ["(", "dynamic_cast", "<", target ++ "Actor", "*", ">", "("] ++ arg ++ [")", ")"]
      none
    | [.str "literal", ty, .str value] =>
      let [.str "type", .str kind] ← items ty | none
      if kind == "boolean" && ["true", "false"].contains value then return [value]
      let n ← value.toNat?
      if ["byte", "short", "int"].contains kind && n ≤ 2147483647 && toString n == value then
        some [value]
      else none
    | [.str "unary", .str "!", child] =>
      return ["(", "!"] ++ (← operandTokens line params fuel child) ++ [")"]
    | [.str "binary", .str op, left, right] =>
      if !["+", "-", "*", "/", "%", "&&", "||", "==", "!=", "<", ">", "<=", ">="].contains op then none else
        let lhs ← operandTokens line params fuel left
        let rhs ← operandTokens line params fuel right
        if op == "+" then return ["ariaCheckedIntAdd", "(", "{"] ++ lhs ++ [","] ++ rhs ++ ["}", ")"]
        if let some operation := [("-", "subtract"), ("*", "multiply"), ("/", "divide"),
            ("%", "remainder")].lookup op then
          return ["ariaCheckedInt", "(", "{"] ++ lhs ++ [","] ++ rhs ++
            ["}", ",", "AriaIntOp", "::", operation, ")"]
        let operator := if op == "==" then [op] else op.toList.map String.singleton
        return ["("] ++ lhs ++ operator ++ rhs ++ [")"]
    | _ => none
termination_by structural fuel _ => fuel

def assertionTokens (line : Nat) (exported actor handler : String) : Option (List String) := do
  let ast ← (Json.parse exported).toOption
  let cls ← (← items (← field ast "classes")).find? (fun row => nameField row "actor" == some actor)
  let msg ← (← items (← field cls "handlers")).find? (fun row => nameField row "name" == some handler)
  let params ← (← items (← field msg "parameters")).mapM scalarParam
  let operand ← field msg "body" >>= assertionOperand
  let signature := List.intercalate [","] (params.map fun (name, kind) => [kind, "_ref_" ++ name])
  return definitionTokens actor handler signature (← operandTokens line params exported.length operand)

def checkAssertionText (exported cpp actor handler : String) (line : Nat := 0) : Bool :=
  match assertionTokens line exported actor handler with
  | none => false
  | some tokens => AriaScalarCppText.matchesTokens cpp (guardSignature actor handler) tokens

theorem checked_assertion_text {exported cpp actor handler} {line : Nat}
    (ok : checkAssertionText exported cpp actor handler line = true) :
    ∃ tokens before after, assertionTokens line exported actor handler = some tokens ∧
      AriaScalarCppText.lex cpp = some (before ++ tokens ++ after) := by
  unfold checkAssertionText at ok
  split at ok
  · contradiction
  · rename_i tokens parsed
    obtain ⟨all, before, after, lexed, segment⟩ :=
      AriaScalarCppText.checked_tokens_segment (sig := guardSignature actor handler)
        (expected := tokens) ok
    exact ⟨tokens, before, after, parsed, segment ▸ lexed⟩

end AriaJournalNativeGuardText
