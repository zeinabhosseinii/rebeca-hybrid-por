import JournalCountedLoop
import JournalJavaDispatch

namespace AriaJournalJavaCountedBody

open Lean AriaJournalHandlerControl AriaJournalScalarGuards AriaTimedJournalProof
open AriaFaultAuditCertificate AriaFinitePor AriaOnlineCommitCertificate

private def noBindings : String → Option AriaResolvedSend.Binding := fun _ => none
private abbrev LocalCode := Code noBindings Int32

private def items (json : Json) : Option (List Json) := json.getArr?.toOption.map Array.toList

private def field (json : Json) (name : String) : Option Json :=
  (json.getObjVal? name).toOption

private def intLiteral (json : Json) : Option Int32 := do
  let [.str "literal", type, .str text] ← items json | none
  let [.str "type", .str kind] ← items type | none
  if !["byte", "short", "int"].contains kind then none else
    let value ← text.toInt?
    (AriaScalarAst.checkedInt value).map Int32.ofInt

private def counterTerm (name : String) (json : Json) : Bool :=
  match items json with
  | some [.str "term", .str localName, .str label, type, .arr indexes, suffix] =>
    label == "local-variable" && localName == name && items type == some [.str "type", .str "int"] &&
      indexes.isEmpty && items suffix == some [.str "absent"]
  | _ => false

private def operand (counter : String) (json : Json) : Option (Scalar Int32) :=
  if counterTerm counter json then some (.read fun value => .ok value)
  else (intLiteral json).map fun value => .read fun _ => .ok value

private def test (counter : String) (json : Json) : Option (Guard Int32) := do
  let [.str "binary", .str op, left, right] ← items json | none
  let compare ← match op with
    | "<" => some (fun (l r : Int32) => decide (l < r))
    | "==" => some (fun l r => l == r)
    | "!=" => some (fun l r => l != r)
    | _ => none
  return .compare compare (← operand counter left) (← operand counter right)

private def skip : LocalCode := .primitive fun value => .terminal (.advance value)

private def stmt (counter : String) : Nat → Json → Option LocalCode
  | 0, _ => none
  | fuel + 1, json => do
    match ← items json with
    | [.str "absent"] => return skip
    | [.str "block", .arr body] =>
      let code ← body.toList.mapM (stmt counter fuel)
      return code.foldr .seq skip
    | [.str "while", condition, body] => return .loop (← test counter condition) (← stmt counter fuel body)
    | [.str "if", condition, yes, no] =>
      return .branch (← test counter condition) (← stmt counter fuel yes) (← stmt counter fuel no)
    | [.str form, .str "++", value] =>
      if ["postfix", "unary"].contains form && counterTerm counter value then
        return .primitive fun s => .arithmetic .add s 1 fun v => .terminal (.advance (Int32.ofInt v))
      else none
    | [.str "term", .str "assertion", .str label, _, .arr indexes, suffix] =>
      if label != "built-in-method" || !indexes.isEmpty then none else
        let [.str "args", .arr args] ← items suffix | none
        let [condition] := args.toList | none
        return .branch (← test counter condition) skip (.primitive fun _ => .terminal (.fault .assertion))
    | _ => none

termination_by structural fuel _ => fuel

private def only (xs : List α) : Option α :=
  match xs with
  | [x] => some x
  | _ => none

private def findRow (ast : Json) (key property name : String) : Option Json := do
  let rows ← items (← field ast key)
  only (rows.filter (fun row => field row property == some (.str name)))

private def initialLocal (node : Json) : Option (String × Int32) := do
  let [.str "declare", typeNode, .arr declarations] ← items node | none
  let [.str "type", .str "int"] ← items typeNode | none
  let declaration ← only declarations.toList
  let [.str "local", .str counter, initialValue] ← items declaration | none
  return (counter, ← intLiteral initialValue)

private def bodyParts (handler : Json) : Option (Json × List Json) := do
  let parameters ← items (← field handler "parameters")
  if !parameters.isEmpty then none else
    let [.str "block", .arr body] ← items (← field handler "body") | none
    match body.toList with
    | first :: tail => some (first, tail)
    | [] => none

/-- Lower a nullary, actor-local body with one int local. Unsupported
    statements or storage are rejected instead of approximated. -/
def decode (exported : String) (actor name : String) : Option (Int32 × LocalCode) := do
  let ast ← (Json.parse exported).toOption
  let cls ← findRow ast "classes" "actor" actor
  let handler ← findRow cls "handlers" "name" name
  let (first, tail) ← bodyParts handler
  let (counter, initial) ← initialLocal first
  let code ← tail.mapM (stmt counter exported.length)
  return (initial, code.foldr .seq skip)

def expansion (executeBody : Body noBindings Int32 → Int32 → List (Outcome Int32))
    (start : Int32) (code : Body noBindings Int32) (label successor : Nat) : Expansion Nat
  | 0 => (executeBody code start).map fun out =>
    (label, match out with
      | .advance _ => .advance successor
      | .fault reason => .fault reason)
  | _ => []

def checkOnline (exported actor name : String) (fuel label successor : Nat)
    (states : List Nat) (full online : List Edge) (observe : Nat → Nat)
    (seen : List Nat) (rows : List Row) : Bool :=
  match decode exported actor name with
  | none => false
  | some (start, code) => AriaJournalTranscriptProducer.checkOnline 0 states
      (expansion (execute (nativeBody (fun _ _ => none)) fuel) start (lower native code) label successor)
      full online observe seen rows

theorem checked_body_faults
    (accepted : checkOnline exported actor name fuel label successor states full online
      observe seen rows = true) :
    ∃ start code, decode exported actor name = some (start, code) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph
        (expansion (execute referenceBody fuel) start (lower reference code) label successor)))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step online)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows,
        AriaJournalFaultAwareAudit.CommitValid full online observe
          (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row) := by
  cases decoded : decode exported actor name with
  | none => simp [checkOnline, decoded] at accepted
  | some handler =>
    obtain ⟨start, code⟩ := handler
    have model := accepted
    simp only [checkOnline, decoded] at model
    rw [arithmetic_exact,
      show nativeBody (fun _ _ => none) = (referenceBody : Handler noBindings Int32 → List (Outcome Int32)) from
        funext (body_exact _)] at model
    exact ⟨start, code, rfl, AriaJournalTranscriptProducer.checked_online_faults_and_commits model⟩

open AriaJournalReadyFrames in
def checkReadyOnline (exported actor name : String) (fuel label successor : Nat)
    (states : List Nat) (expected emitted : Nat → List Frame)
    (full online : List Edge) (observe : Nat → Nat) (seen : List Nat) (rows : List Row) : Bool :=
  checkFrames states expected emitted &&
    checkOnline exported actor name fuel label successor states full online observe seen rows

open AriaJournalReadyFrames in
theorem checked_ready_body_faults
    (accepted : checkReadyOnline exported actor name fuel label successor states expected emitted
      full online observe seen rows = true) :
    (∀ s ∈ states, ∀ i : Nat, (emitted s)[i]? = (expected s)[i]?) ∧
    ∃ start code, decode exported actor name = some (start, code) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph
        (expansion (execute referenceBody fuel) start (lower reference code) label successor)))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step online)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows,
        AriaJournalFaultAwareAudit.CommitValid full online observe
          (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row) := by
  simp only [checkReadyOnline, Bool.and_eq_true] at accepted
  exact ⟨fun _ listed i => checked_occurrence_exact accepted.1 listed i, checked_body_faults accepted.2⟩

#print axioms checked_ready_body_faults
#print axioms checked_body_faults

end AriaJournalJavaCountedBody
