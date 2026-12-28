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

private def guardDefinition (actor handler param : String) (guard : LogicalTree Nat) :
    List String :=
  guardSignature actor handler ++ ["int", "_ref_" ++ param, ")", "{", "long",
    "arrayIndexChecker", "=", "0", ";", "shift", "=", "1", ";",
    "#", "ifdef", "SAFE_MODE", "string", "reactiveClassName", "=", "this", "->", "getName",
    "(", ")", ";", "string", "methodName", "=", "\"" ++ handler ++ "\"", ";", "#", "endif",
    "#", "ifdef", "TTS", "#", "endif", "{", "assertion", "("] ++
    guardTokens ("_ref_" ++ param) guard ++ [")", ";", "}",
      "_RETURN_POINT_ARIA_JOURNAL_MSG_" ++ handler, ":", "return", "0", ";", "}"]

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

end AriaJournalNativeGuardText
