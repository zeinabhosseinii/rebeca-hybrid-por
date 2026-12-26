import JournalBatchAudit
import Lean.Data.Json.FromToJson

namespace AriaJournalJavaScalarBatch

open Lean AriaScalarCppText AriaJournalBatchAudit
open AriaJournalTranscriptProducer AriaFaultAuditCertificate AriaTimedJournalProof

private def items (node : Json) : Option (List Json) :=
  node.getArr?.toOption.map Array.toList

private def expr : Nat → Json → Option Expression
  | 0, _ => none
  | fuel + 1, node => do
    match ← items node with
    | [.str "literal", value] => return .literal (.integer (← (fromJson? value : Except String Int).toOption))
    | [.str "bool", .bool b] => return .literal (.boolean b)
    | [.str "field", index] => return .field (← index.getNat?.toOption)
    | [.str "parameter", index] => return .parameter (← index.getNat?.toOption)
    | [.str name, l, r] =>
      let op ← match name with
        | "add" => some Operator.add
        | "equal" => some Operator.equal
        | "less" => some Operator.less
        | _ => none
      return .binary op (← expr fuel l) (← expr fuel r)
    | _ => none

private def statement : Nat → Json → Option Statement
  | 0, _ => none
  | fuel + 1, node => do
    match ← items node with
    | [.str "skip"] => return .empty
    | [.str "block", body] => return .block (← statement fuel body)
    | [.str "seq", first, second] => return .seq (← statement fuel first) (← statement fuel second)
    | [.str "assign", index, value] => return .assign (← index.getNat?.toOption) (← expr fuel value)
    | [.str "ifOnly", test, yes] => return .ifOnly (← expr fuel test) (← statement fuel yes)
    | [.str "branch", test, yes, no] =>
      return .ifElse (← expr fuel test) (← statement fuel yes) (← statement fuel no)
    | [.str "assert", test] => return .assert (← expr fuel test)
    | _ => none

/-- Decode actual Java rows inside Lean. Check exported variable names
    against the independently parsed source before matching C++ bodies. -/
def decode (source exported : String) (cpp : String → Option String) : Option (List Handler) := do
  let rows ← items (← (Json.parse exported).toOption)
  rows.mapM fun row => do
    let actor ← (row.getObjValAs? String "actor").toOption
    let name ← (row.getObjValAs? String "name").toOption
    let fields ← (row.getObjValAs? (List String) "fields").toOption
    let parameters ← (row.getObjValAs? (List String) "parameters").toOption
    let (names, _) ← AriaScalarRebecaSource.parseHandler source actor name
    if fields != names.fields || parameters != names.parameters then none else
      return ⟨actor, name, ← cpp actor,
        ← statement exported.length (← (row.getObjVal? "body").toOption)⟩

def checkOnline (exported : String) (cpp : String → Option String) (headers : List String)
    (source : String) (inventory : List (String × String))
    (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full online : List AriaFinitePor.Edge) (observe : Nat → Nat) (seen : List Nat)
    (rows : List AriaOnlineCommitCertificate.Row) : Bool :=
  match decode source exported cpp with
  | none => false
  | some handlers =>
    checkOnlineBatch headers source inventory handlers initial states reference full online observe seen rows

theorem checked_java_batch
    (accepted : checkOnline exported cpp headers source inventory initial states reference
      full online observe seen rows = true) :
    (∀ reason : Failure,
      AriaCond.Path (AriaPorSafety.Erase (graph reference)) (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step online)) (live initial) (fault reason)) ∧
    (∀ row ∈ rows,
      AriaJournalFaultAwareAudit.CommitValid full online observe
        (proposal states full online seen rows).rank row) := by
  unfold checkOnline at accepted
  split at accepted
  · contradiction
  · exact accepted_online_batch_exact accepted

theorem checked_java_handler_runs
    (accepted : checkOnline exported cpp headers source inventory initial states reference
      full online observe seen rows = true)
    (key : String × String) (declared : key ∈ inventory) :
    ∃ handlers, decode source exported cpp = some handlers ∧
      ∃ h : Handler, h ∈ handlers ∧ h.key = key ∧
        ∃ names referenceBody,
          AriaScalarRebecaSource.parseHandler source h.actor h.name = some (names, referenceBody) ∧
          ∀ args store, AriaScalarAst.run args referenceBody store =
            AriaScalarAst.run args h.body.lower store := by
  cases decoded : decode source exported cpp with
  | none => simp [checkOnline, decoded] at accepted
  | some handlers =>
    have certified : checkAndCertify headers source inventory handlers initial states reference
        full online observe seen rows = some ⟨online, rows⟩ := by
      simpa only [checkOnline, decoded, checkOnlineBatch, beq_iff_eq] using accepted
    exact ⟨handlers, rfl, accepted_handler_runs certified key declared⟩

#print axioms checked_java_handler_runs
#print axioms checked_java_batch

end AriaJournalJavaScalarBatch
