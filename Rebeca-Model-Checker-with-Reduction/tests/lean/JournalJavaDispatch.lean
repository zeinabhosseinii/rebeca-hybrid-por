import JournalJavaScalarBatch
import JournalReadyFrames

namespace AriaJournalJavaDispatch

open Lean AriaJournalDispatchSymbols AriaTimedJournalProof AriaScalarCppText
open AriaFaultAuditCertificate AriaFinitePor AriaOnlineCommitCertificate

inductive Payload where
  | empty
  | oneInt
  | intArray (name : String) (extent : Nat)

structure Entry where
  name : String
  tag : Nat
  payload : Payload

private def arrayField (json : Json) (name : String) : Option (List Json) := do
  return (← (← (json.getObjVal? name).toOption).getArr?.toOption).toList

private def readEntry (row : Json) : Option Entry := do
  let name ← (row.getObjValAs? String "name").toOption
  let tag ← (row.getObjValAs? Nat "id").toOption
  let parameters ← arrayField row "parameters"
  match parameters with
  | [] => return ⟨name, tag, .empty⟩
  | [.arr values] =>
    match values.toList with
    | [.str "parameter", .str parameter, .arr kind] =>
      match kind.toList with
      | [.str "type", .str "int"] => some ⟨name, tag, .oneInt⟩
      | [.str "array", .str "int", .arr dimensions] =>
        match dimensions.toList with
        | [extent] => do return ⟨name, tag, .intArray parameter (← extent.getNat?.toOption)⟩
        | _ => none
      | _ => none
    | _ => none
  | _ => none

private def dispatcherTokens (actor : String) : List String :=
  ["long", actor ++ "Actor", "::", "methodSelectorAndExecutor", "(", ")"]

private def caseTokens (row : Entry) : List String :=
  let call := ["return", "msgsrv" ++ row.name, "("]
  let body := match row.payload with
    | .empty => ["int", "i", "=", "0", ";"] ++ call ++ [")", ";"]
    | .oneInt => call ++ ["readMessageInt", "(", "paramQueue", "[", "0", "]", ")", ")", ";"]
    | .intArray parameter extent =>
      let buffer := "_ref_" ++ parameter
      let width := ["(", "1", "*", "INT_SIZE", ")", "*", toString extent]
      ["int", "i", "=", "0", ";", "std", "::", "array", "<", "int", ",",
        toString extent, ">", buffer, ";", "memcpy", "(", buffer, ".", "data", "(", ")", ",",
        "&", "paramQueue", "[", "0", "]", "[", "i", "]", ","] ++ width ++ [")", ";", "i", "+", "="] ++
        width ++ [";"] ++ call ++ [buffer, ")", ";"]
  ["case", symbol row.name, ":", "{"] ++ body ++ ["}"]

def checkClass (actor cpp : String) (rows : List Entry) : Bool :=
  decide ((rows.map Entry.name).Nodup ∧ rows.map Entry.tag = List.range' 1 rows.length) &&
    rows.all (fun row =>
      let macroTokens := ["#", "define", symbol row.name]
      matchesTokens cpp macroTokens (macroTokens ++ [toString row.tag])) &&
    matchesTokens cpp (dispatcherTokens actor)
      (dispatcherTokens actor ++ ["{", "switch", "(", "messageQueue", "[", "0", "]", ")", "{"] ++
        rows.flatMap caseTokens ++ ["}", "return", "-", "1", ";", "}"])

theorem checked_class_tags (accepted : checkClass actor cpp rows = true) :
    rows.map Entry.tag = List.range' 1 rows.length := by
  simp only [checkClass, Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact accepted.1.1.2

/-- Return one declaration row per instance in AST order. The C++ switch
    and ID macros must match every class before constructing any row. -/
def decode (exported : String) (cpp : String → Option String)
    (resolve : String → String → Option H) : Option (List (List (String × H))) := do
  let ast ← (Json.parse exported).toOption
  let classes ← (← arrayField ast "classes").mapM fun cls => do
    let name ← (cls.getObjValAs? String "actor").toOption
    let rows ← (← arrayField cls "handlers").mapM readEntry
    if checkClass name (← cpp name) rows then
      return (name, ← rows.mapM fun row => do return (row.name, ← resolve name row.name))
    else none
  if !(decide (classes.map Prod.fst).Nodup) then none else
    (← arrayField ast "instances").mapM fun actorInstance => do
      let actor ← (actorInstance.getObjValAs? String "actor").toOption
      (classes.find? (fun row => row.1 == actor)).map Prod.snd

def declared (table : List (List (String × H))) (actor : Nat) : List (String × H) :=
  table[actor]?.getD []

def checkOnline (exported : String) (cpp : String → Option String)
    (resolve : String → String → Option (Handler lookup Nat))
    (initial : Nat) (states : List Nat) (ready : Nat → List Scheduled) (drained : Nat → Bool)
    (select : SelectLayouts) (full online : List Edge) (observe : Nat → Nat)
    (seen : List Nat) (rows : List Row) : Bool :=
  match decode exported cpp resolve with
  | none => false
  | some table =>
    certifyReady initial states (declared table) ready drained select full online observe seen rows
      == some ⟨online, rows⟩

theorem checked_dispatch_faults
    (accepted : checkOnline exported cpp resolve initial states ready drained select
      full online observe seen rows = true) :
    ∃ table, decode exported cpp resolve = some table ∧
    (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph (batch referenceDispatch
      (fun s => (ready s).filterMap (fromDeclarations (declared table))) drained)))
      (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (step online)) (live initial) (fault reason)) ∧
    (∀ row ∈ rows,
      AriaJournalFaultAwareAudit.CommitValid full online observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row) := by
  cases decoded : decode exported cpp resolve with
  | none => simp [checkOnline, decoded] at accepted
  | some table =>
    have certified : certifyReady initial states (declared table) ready drained select
        full online observe seen rows = some ⟨online, rows⟩ := by
      simpa only [checkOnline, decoded, beq_iff_eq] using accepted
    exact ⟨table, rfl, (certified_ready_preserves_faults certified).2⟩

#print axioms checked_dispatch_faults

end AriaJournalJavaDispatch
