import JournalJavaDispatch
import JournalArrayArgument
import JournalScalarGuards

namespace AriaJournalJavaArraySend

open Lean AriaTimedJournalProof AriaFaultAuditCertificate
open AriaFinitePor AriaOnlineCommitCertificate AriaJournalReadyFrames

private inductive Value where
  | word (n : Int32)
  | flag (b : Bool)
  | array (values : List Value)

private inductive Kind where
  | word | short | byte | flag

private inductive Shape where
  | scalar (kind : Kind)
  | array (kind : Kind) (length : Nat)

private def Kind.default : Kind → Value
  | .flag => .flag false
  | _ => .word 0

private def Kind.store : Kind → Value → Option Value
  | .flag, .flag b => some (.flag b)
  | .word, .word n => some (.word n)
  | .short, .word n => some (.word (AriaJournalScalarGuards.reference.toShort n))
  | .byte, .word n => some (.word (AriaJournalScalarGuards.reference.toByte n))
  | _, _ => none

private def Shape.default : Shape → Value
  | .scalar kind => kind.default
  | .array kind length => .array (List.replicate length kind.default)

private def Shape.store : Shape → Value → Option Value
  | .scalar kind, v => kind.store v
  | .array kind n, .array xs =>
    if xs.length == n then (xs.mapM kind.store).map Value.array else none
  | _, _ => none

private def items (node : Json) : Option (List Json) := node.getArr?.toOption.map Array.toList
private def field (node : Json) (name : String) : Option Json := (node.getObjVal? name).toOption
private def attr [FromJson α] (node : Json) (name : String) : Option α :=
  (node.getObjValAs? α name).toOption

private def kind : String → Option Kind
  | "int" => some .word
  | "short" => some .short
  | "byte" => some .byte
  | "boolean" => some .flag
  | _ => none

private def shape (node : Json) : Option Shape := do
  match ← items node with
  | [.str "type", .str base] => return .scalar (← kind base)
  | [.str "array", .str base, dimensions] =>
    let [width] ← items dimensions | none
    let size ← width.getNat?.toOption
    if size == 0 then none else return .array (← kind base) size
  | _ => none

-- none means the syntax or runtime value is outside this interpreter.
private abbrev Eval := Except (Option Failure)
private def requireValue : Option α → Eval α
  | some value => .ok value
  | none => .error none

private structure Variable where
  scope : String
  name : String
  deriving BEq

private abbrev Store := List (Variable × Shape × Value)

private def read (store : Store) (key : Variable) : Eval (Shape × Value) :=
  requireValue ((store.find? fun row => row.1 == key).map Prod.snd)

private def word : Value → Eval Int32
  | .word n => .ok n
  | _ => .error none

private def flag : Value → Eval Bool
  | .flag b => .ok b
  | _ => .error none

private def arithmetic (op : AriaNativeCheckedIntOps.Op) (a b : Int32) : Eval Int32 :=
  (AriaJournalScalarGuards.reference.binary op a b).mapError some

private def checkedIndex (xs : List Value) (idx : Int32) : Eval Nat :=
  if idx.toInt < 0 || xs.length ≤ idx.toInt.toNat then .error (some .arrayBounds)
  else .ok idx.toInt.toNat

private abbrev Expr := Store → Eval Value

private def literal (typeNode : Json) (text : String) : Option Value := do
  match ← shape typeNode with
  | .scalar .flag =>
    if text == "true" then some (.flag true)
    else if text == "false" then some (.flag false) else none
  | .scalar _ => return .word (Int32.ofInt (← AriaScalarAst.checkedInt (← text.toInt?)))
  | _ => none

private def variableRef (node : Json) : Option (Variable × List Json) := do
  let [.str "term", .str name, .str scope, _, indexes, suffix] ← items node | none
  if !["state-variable", "local-variable", "method-param-variable"].contains scope ||
      items suffix != some [.str "absent"] then none
  else return (⟨scope, name⟩, ← items indexes)

private def calcBinary (op : String) (left right : Expr) : Expr := fun vars => do
  let a ← left vars
  if op == "&&" then
    if ← flag a then return .flag (← right vars >>= flag) else return .flag false
  else
    let l ← word a
    let r ← right vars >>= word
    match op with
    | "==" => return .flag (l == r)
    | "+" => return .word (← arithmetic .add l r)
    | "-" => return .word (← arithmetic .subtract l r)
    | _ => .error none

private def expr : Nat → Json → Option Expr
  | 0, _ => none
  | fuel + 1, node => do
    match ← items node with
    | [.str "literal", typeNode, .str text] =>
      let v ← literal typeNode text
      return fun _ => .ok v
    | [.str "binary", .str op, left, right] =>
      if ["&&", "==", "+", "-"].contains op then
        return calcBinary op (← expr fuel left) (← expr fuel right)
      else none
    | [.str "unary", .str op, value] =>
      let child ← expr fuel value
      if op == "!" then return fun vars => (child vars >>= flag).map (fun b => .flag (!b))
      else if op == "-" then
        return fun vars => (child vars >>= word >>= arithmetic .subtract 0).map .word
      else none
    | _ =>
      let (key, indexes) ← variableRef node
      match indexes with
      | [] => return fun vars => (read vars key).map Prod.snd
      | [index] =>
        let atIndex ← expr fuel index
        return fun vars => do
          let i ← atIndex vars >>= word
          let (_, value) ← read vars key
          let .array xs := value | .error none
          let n ← checkedIndex xs i
          requireValue xs[n]?
      | _ => none

private abbrev Parameter := String × Shape
private structure Message where
  tag : Nat
  args : List Value

private structure Machine where
  vars : Store
  queue : List Message

private abbrev Target := String × Nat × List Parameter

private structure Context where
  capacity : Nat
  targets : List Target

private abbrev Command := Context → Machine → Eval Machine

private def write (key : Variable) (value : Value) (machine : Machine) : Machine :=
  { machine with vars := machine.vars.map fun row =>
      if row.1 == key then (key, row.2.1, value) else row }

private def assignment (fuel : Nat) (target : Json) (change : Value → Expr) : Option Command := do
  let (key, indices) ← variableRef target
  if key.scope == "method-param-variable" then none else
    match indices with
    | [] => return fun _ m => do
      let (ty, old) ← read m.vars key
      let v ← change old m.vars
      return write key (← requireValue (ty.store v)) m
    | [index] =>
      let atIndex ← expr fuel index
      return fun _ m => do
        let i ← atIndex m.vars >>= word
        let (ty, old) ← read m.vars key
        let .array element _ := ty | .error none
        let .array xs := old | .error none
        let n ← checkedIndex xs i
        let v ← change (← requireValue xs[n]?) m.vars
        let stored ← requireValue (element.store v)
        return write key (.array (xs.set n stored)) m
    | _ => none

private def declarations (fuel : Nat) (scope : String) (ty : Shape) (rows : List Json) :
    Option (List (Variable × Shape × Expr)) :=
  rows.mapM fun row => do
    let [.str "local", .str name, init] ← items row | none
    let initializer ←
      if items init == some [.str "absent"] then some (fun _ => .ok ty.default) else expr fuel init
    return (⟨scope, name⟩, ty, initializer)

private def addDeclarations (rows : List (Variable × Shape × Expr)) (machine : Machine) :
    Eval Machine :=
  rows.foldlM (fun m (key, ty, initValue) => do
    if m.vars.any (fun row => row.1 == key) then .error none
    else
      let v ← initValue m.vars
      let stored ← requireValue (ty.store v)
      return { m with vars := (key, ty, stored) :: m.vars }) machine

private def bind : List Parameter → List Value → Option Store
  | [], [] => some []
  | (name, ty) :: rest, v :: values => do
    return (⟨"method-param-variable", name⟩, ty, ← ty.store v) :: (← bind rest values)
  | _, _ => none

private def enqueue (name : String) (arguments : List Expr) : Command := fun c m => do
  let values ← arguments.mapM (fun arg => arg m.vars)
  let (_, tag, params) ← requireValue (c.targets.find? (fun row => row.1 == name))
  let bound ← requireValue (bind params values)
  if m.queue.length + 1 < c.capacity then
    return { m with queue := m.queue ++ [⟨tag, bound.map (fun entry => entry.2.2)⟩] }
  else .error (some .queueOverflow)

private def call (fuel : Nat) (node : Json) : Option Command := do
  let [.str "term", .str name, .str scope, _, indices, suffix] ← items node | none
  let [] ← items indices | none
  let [.str "args", .arr args] ← items suffix | none
  let arguments ← args.toList.mapM (expr fuel)
  if scope == "message-server" then return enqueue name arguments
  else if scope == "built-in-method" && name == "assertion" then
    let [guardValue] := arguments | none
    return fun _ m => do
      if ← guardValue m.vars >>= flag then return m else .error (some .assertion)
  else none

private def stmt (scope : String) : Nat → Json → Option Command
  | 0, _ => none
  | fuel + 1, node => do
    match ← items node with
    | [.str "block", .arr body] =>
      let code ← body.toList.mapM (stmt scope fuel)
      return fun c m => code.foldlM (fun state cmd => cmd c state) m
    | [.str "declare", typeNode, .arr rows] =>
      let entries ← declarations fuel scope (← shape typeNode) rows.toList
      return fun _ m => addDeclarations entries m
    | [.str "binary", .str "=", target, rhs] =>
      let value ← expr fuel rhs
      assignment fuel target (fun _ => value)
    | [.str form, .str "++", target] =>
      if ["unary", "postfix"].contains form then
        assignment fuel target (fun current _ => (word current >>= fun n => arithmetic .add n 1).map .word)
      else none
    | [.str "member", receiver, message] =>
      let [.str "term", .str "self", _, _, index, suffix] ← items receiver | none
      if items index == some [] && items suffix == some [.str "absent"] then call fuel message else none
    | _ => call fuel node
termination_by structural fuel _ => fuel

private structure HandlerRow where
  target : Target
  body : Command

private structure Program where
  context : Context
  initial : Machine
  handlers : List HandlerRow
  payloadWidth : Nat

private def handlerRow (fuel : Nat) (node : Json) : Option HandlerRow := do
  let name ← attr node "name"
  let tag ← attr node "id"
  let args ← items (← field node "parameters")
  let params ← args.mapM fun arg => do
    let [.str "parameter", .str parameter, typeNode] ← items arg | none
    let .array .word size ← shape typeNode | none
    return (parameter, .array .word size)
  if params.length > 1 then none
  else return ⟨(name, tag, params), ← stmt "local-variable" fuel (← field node "body")⟩

private def width (row : HandlerRow) : Nat :=
  match row.target.2.2 with
  | [(_, .array .word count)] => 4 * count
  | _ => 0

private def selectedClass (ast : Json) : Option Json := do
  let [instanceRow] ← items (← field ast "instances") | none
  let [cls] ← items (← field ast "classes") | none
  let actor : String ← attr instanceRow "actor"
  let className : String ← attr cls "actor"
  let bindings : Nat ← attr instanceRow "bindings"
  let arguments : Nat ← attr instanceRow "arguments"
  if actor == className && bindings == 0 && arguments == 0 then some cls else none

private def initializeMachine (fuel : Nat) (context : Context) (cls : Json) : Option Machine := do
  let [constructor] ← items (← field cls "constructors") | none
  let arity : Nat ← attr constructor "arity"
  if arity != 0 then none else
    let constructorCode ← stmt "local-variable" fuel (← field constructor "body")
    let fields ← items (← field cls "state")
    let setup ← fields.mapM (stmt "state-variable" fuel)
    let machine ← (setup.foldlM (fun (m : Machine) (cmd : Command) => cmd context m) ⟨[], []⟩).toOption
    (constructorCode context machine).toOption

/-- This interpreter covers straight-line single-actor handlers with
    integer-array payloads and untimed self sends. Multiple ready slots,
    unsupported syntax and exhausted exploration are rejected. -/
private def program (text : String) : Option Program := do
  let ast ← (Json.parse text).toOption
  let cls ← selectedClass ast
  let capacity ← attr cls "capacity"
  let handlerNodes ← items (← field cls "handlers")
  let handlers ← handlerNodes.mapM (handlerRow text.length)
  let targets := handlers.map HandlerRow.target
  if targets.map (fun entry => entry.2.1) != List.range' 1 targets.length ||
      !(decide (targets.map Prod.fst).Nodup) then none else
    let context : Context := ⟨capacity, targets⟩
    let initial ← initializeMachine text.length context cls
    return ⟨context, initial, handlers, handlers.foldl (fun n row => max n (width row)) 0⟩

private def packedArgs : List Value → Option (List Int)
  | [] => some []
  | [.array values] => values.mapM fun v => (word v).toOption.map Int32.toInt
  | _ => none

private structure AuditRow where
  frames : List Frame
  action : Nat
  result : Outcome Nat

private def frame (width : Nat) (message : Message) : Option Frame := do
  let args ← packedArgs message.args
  let bytes := AriaScalarSnapshot.wordBytes (AriaScalarSnapshot.payload width args)
  return ⟨⟨message.tag, 0, message.tag, 0, 2147483647⟩, 0, bytes.map UInt8.ofNat⟩

private def walk (p : Program) : Nat → Nat → Machine → Option (List AuditRow)
  | 0, _, _ => none
  | fuel + 1, index, state => do
    match state.queue with
    | [] => return [⟨[], 0, .fault .deadlock⟩]
    | [message] =>
      let occurrence ← frame p.payloadWidth message
      let handler ← p.handlers.find? (fun row => row.target.2.1 == message.tag)
      let params ← bind handler.target.2.2 message.args
      let fields := state.vars.filter (fun row => row.1.scope == "state-variable")
      match handler.body p.context ⟨params ++ fields, []⟩ with
      | .error none => none
      | .error (some reason) => return [⟨[occurrence], message.tag, .fault reason⟩]
      | .ok next =>
        let tail ← walk p fuel (index + 1) next
        return ⟨[occurrence], message.tag, .advance (index + 1)⟩ :: tail
    | _ => none

def model (exported : String) (fuel : Nat) :
    Option (List Nat × (Nat → List Frame) × Expansion Nat) := do
  let p ← program exported
  let rows ← walk p fuel 0 p.initial
  return (List.range rows.length,
    fun s => (rows[s]?.map AuditRow.frames).getD [],
    fun s => (rows[s]?.map (fun row => [(row.action, row.result)])).getD [])

def checkOnline (exported : String) (fuel : Nat) (states : List Nat)
    (emitted : Nat → List Frame) (full online : List Edge) (observe : Nat → Nat)
    (seen : List Nat) (rows : List Row) : Bool :=
  match model exported fuel with
  | none => false
  | some (visited, expected, reference) =>
    (states == visited) && checkFrames states expected emitted &&
      AriaJournalTranscriptProducer.checkOnline 0 states reference full online observe seen rows

private theorem checked_full_edges
    (accepted : AriaJournalTranscriptProducer.checkOnline initial states reference
      full online observe seen rows = true) :
    full = edgesOf states reference := by
  have certified : AriaJournalTranscriptProducer.certify initial states reference full online
      observe seen rows = some ⟨online, rows⟩ := by
    simpa only [AriaJournalTranscriptProducer.checkOnline, beq_iff_eq] using accepted
  unfold AriaJournalTranscriptProducer.certify AriaJournalFaultAwareAudit.publish at certified
  split at certified
  · rename_i fullOK
    exact (accepted_audit_preserves_observations fullOK (fun _ => False)).1
  · contradiction

theorem checked_array_send_faults
    (accepted : checkOnline exported fuel states emitted full online observe seen rows = true) :
    ∃ expected reference, model exported fuel = some (states, expected, reference) ∧
      full = edgesOf states reference ∧
      (∀ s ∈ states, ∀ i : Nat, (emitted s)[i]? = (expected s)[i]?) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step online)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows,
        AriaJournalFaultAwareAudit.CommitValid full online observe
          (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row) := by
  cases built : model exported fuel with
  | none => simp [checkOnline, built] at accepted
  | some trace =>
    obtain ⟨visited, expected, reference⟩ := trace
    simp only [checkOnline, built, Bool.and_eq_true, beq_iff_eq] at accepted
    have same := accepted.1.1
    subst visited
    exact ⟨expected, reference, rfl, checked_full_edges accepted.2,
      fun _ member i => checked_occurrence_exact accepted.1.2 member i,
      AriaJournalTranscriptProducer.checked_online_faults_and_commits accepted.2⟩

#print axioms checked_array_send_faults

end AriaJournalJavaArraySend
