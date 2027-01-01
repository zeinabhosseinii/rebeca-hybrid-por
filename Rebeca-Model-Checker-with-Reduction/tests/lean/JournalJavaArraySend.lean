import JournalInitializer
import JournalPrimitives
import JournalOrderedHandler
import JournalJavaDispatch
import JournalArrayArgument
import JournalScalarGuards

namespace AriaJournalJavaArraySend

open Lean AriaTimedJournalProof AriaFaultAuditCertificate
open AriaFinitePor AriaOnlineCommitCertificate AriaJournalReadyFrames

private inductive Atom where
  | word (n : Int32)
  | flag (b : Bool)

private inductive Value where
  | nullActor
  | actor (id : Nat)
  | word (n : Int32)
  | flag (b : Bool)
  | array (values : List Atom)

private def Atom.value : Atom → Value
  | .word n => .word n
  | .flag b => .flag b

private def Value.atom : Value → Option Atom
  | .word n => some (.word n)
  | .flag b => some (.flag b)
  | .array _ | .actor _ | .nullActor => none

private inductive Kind where
  | word | short | byte | flag | ref (cls : String)

private inductive Shape where
  | scalar (kind : Kind)
  | array (kind : Kind) (length : Nat)

private def atomEqual : Atom → Atom → Bool
  | .word a, .word b => a == b
  | .flag a, .flag b => a == b
  | _, _ => false

private def valueEqual : Value → Value → Bool
  | .nullActor, .nullActor => true
  | .actor a, .actor b => a == b
  | .word a, .word b => a == b
  | .flag a, .flag b => a == b
  | .array a, .array b => List.isEqv a b atomEqual
  | _, _ => false

private def Kind.code : Kind → Nat
  | .word => 0
  | .short => 1
  | .byte => 2
  | .flag => 3
  | .ref _ => 4

private def shapeEqual : Shape → Shape → Bool
  | .scalar (.ref a), .scalar (.ref b) => a == b
  | .scalar a, .scalar b => a.code == b.code
  | .array a n, .array b m => a.code == b.code && n == m
  | _, _ => false

private def Kind.default : Kind → Atom
  | .flag => .flag false
  | _ => .word 0

section Implementations
variable [ops : AriaJournalPrimitives.Ops]
omit ops

private def Kind.store : Kind → Value → Option Value
  | .ref _, .nullActor => some .nullActor
  | .ref _, .actor id => some (.actor id)
  | .flag, .flag b => some (.flag b)
  | .word, .word n => some (.word n)
  | .short, .word n => some (.word (ops.number.toShort n))
  | .byte, .word n => some (.word (ops.number.toByte n))
  | _, _ => none

private def Shape.default : Shape → Value
  | .scalar (.ref _) => .nullActor
  | .scalar kind => kind.default.value
  | .array kind length => .array (List.replicate length kind.default)

private def Shape.store : Shape → Value → Option Value
  | .scalar kind, v => kind.store v
  | .array kind n, .array xs =>
    if xs.length == n then
      (ops.copy kind.default (fun x => kind.store x.value >>= Value.atom) xs).map Value.array
    else none
  | _, _ => none

@[noinline] private def items (node : Json) : Option (List Json) := node.getArr?.toOption.map Array.toList
@[noinline] private def field (node : Json) (name : String) : Option Json := (node.getObjVal? name).toOption
@[noinline] private def attr [FromJson α] (node : Json) (name : String) : Option α :=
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
  (ops.number.binary op a b).mapError some

private def checkedIndex (xs : List α) (idx : Int32) : Eval Nat :=
  ops.index idx xs.length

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
  let reference := scope == "known-rebec" || (scope == "reserved-word" && ["self", "sender"].contains name)
  if !(reference || ["state-variable", "local-variable", "method-param-variable"].contains scope) ||
      items suffix != some [.str "absent"] then none
  else return (⟨scope, name⟩, ← items indexes)

/-- Live actor addresses implement logical identity when the native actor table
    maps distinct actor IDs to distinct objects. The equivalence also preserves
    the negated comparison used by inequality. -/
theorem actor_comparisons_exact (address : Nat → Nat)
    (distinct : ∀ {a b}, address a = address b → a = b) (a b : Nat) :
    (address a == address b) = (a == b) ∧
    Bool.not (address a == address b) = Bool.not (a == b) := by
  have same : (address a == address b) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨distinct, congrArg address⟩
  exact ⟨same, congrArg Bool.not same⟩

/-- The allocated objects in vector order. Each allocation adds an address
    disjoint from the other live objects. -/
inductive FreshActorTable : List Nat → Prop where
  | empty : FreshActorTable []
  | cons {address tail} :
      address ∉ tail → FreshActorTable tail → FreshActorTable (address :: tail)

theorem FreshActorTable.lookup_injective {table : List Nat} (fresh : FreshActorTable table)
    {a b address : Nat} (left : table[a]? = some address) (right : table[b]? = some address) :
    a = b := by
  induction fresh generalizing a b with
  | empty => simp at left
  | @cons head tail absent _ ih =>
    cases a <;> cases b
    · rfl
    · simp at left right
      subst address
      exact False.elim (absent (List.mem_of_getElem? right))
    · simp at left right
      subst address
      exact False.elim (absent (List.mem_of_getElem? left))
    · exact congrArg Nat.succ (ih (by simpa using left) (by simpa using right))

/-- The uint32_t counter selects the original vector slot for every index
    representable by the size of the Java main-instance list. -/
theorem actor_id_slot (count id : Nat) (javaBound : count ≤ 2147483647)
    (inRange : id < count) : (UInt32.ofNat id).toNat = id := by
  apply UInt32.toNat_ofNat_of_lt'
  change id < 4294967296
  omega

theorem allocated_actor_comparisons {table : List Nat} (fresh : FreshActorTable table)
    (javaBound : table.length ≤ 2147483647) {a b left right : Nat}
    (aIn : a < table.length) (bIn : b < table.length)
    (aLookup : table[(UInt32.ofNat a).toNat]? = some left)
    (bLookup : table[(UInt32.ofNat b).toNat]? = some right) :
    (left == right) = (a == b) ∧ Bool.not (left == right) = Bool.not (a == b) := by
  rw [actor_id_slot _ _ javaBound aIn] at aLookup
  rw [actor_id_slot _ _ javaBound bIn] at bLookup
  have same : (left == right) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · rintro rfl
      exact fresh.lookup_injective aLookup bLookup
    · rintro rfl
      exact Option.some.inj (aLookup.symm.trans bLookup)
  exact ⟨same, congrArg Bool.not same⟩

private def equalValue (left right : Value) : Eval Bool :=
  match left, right with
  | .nullActor, .nullActor => .ok true
  | .nullActor, .actor _ | .actor _, .nullActor => .ok false
  | .actor a, .actor b => .ok (a == b)
  | .word a, .word b => .ok (a == b)
  | .flag a, .flag b => .ok (a == b)
  | _, _ => .error none

private def numericBinary (op : String) (l r : Int32) : Eval Value :=
  match op with
  | "+" => (arithmetic .add l r).map .word
  | "-" => (arithmetic .subtract l r).map .word
  | "*" => (arithmetic .multiply l r).map .word
  | "/" => (arithmetic .divide l r).map .word
  | "%" => (arithmetic .remainder l r).map .word
  | "<" => .ok (.flag (decide (l < r)))
  | "<=" => .ok (.flag (decide (l ≤ r)))
  | ">" => .ok (.flag (decide (r < l)))
  | ">=" => .ok (.flag (decide (r ≤ l)))
  | _ => .error none

def referenceLogical (isAnd : Bool) (lhs : Except ε Bool)
    (rhs : Unit → Except ε Bool) : Except ε Bool :=
  match lhs with
  | .error reason => .error reason
  | .ok left => if left == isAnd then rhs () else .ok left

private def calcBinary (op : String) (left right : Expr) : Expr := fun vars =>
  if op == "&&" || op == "||" then
    (referenceLogical (op == "&&") (left vars >>= flag)
      (fun _ => right vars >>= flag)).map Value.flag
  else do
    let a ← left vars
    let b ← right vars
    if op == "==" || op == "!=" then
      let same ← equalValue a b
      return .flag (if op == "==" then same else !same)
    else numericBinary op (← word a) (← word b)

include ops in
/-- The selected left operand determines the result independently of
    the right operand, including a right-hand array or arithmetic fault. -/
theorem short_circuit_skips_right (right : Expr) (vars : Store) :
    calcBinary "&&" (fun _ => .ok (.flag false)) right vars = .ok (.flag false) ∧
    calcBinary "||" (fun _ => .ok (.flag true)) right vars = .ok (.flag true) := by
  constructor <;> rfl

include ops in
theorem short_circuit_preserves_left_fault (reason : Failure) (right : Expr) (vars : Store) :
    calcBinary "&&" (fun _ => .error (some reason)) right vars = .error (some reason) ∧
    calcBinary "||" (fun _ => .error (some reason)) right vars = .error (some reason) := by
  constructor <;> rfl

/-- Evaluation rules for the built-in C++ logical operators on Boolean
    operands. The second operand is invoked only by the continue rule. -/
inductive CppLogical (isAnd : Bool) (rhs : Unit → Except Failure Bool) :
    Except Failure Bool → Except Failure Bool → Prop where
  | leftFault (reason : Failure) : CppLogical isAnd rhs (.error reason) (.error reason)
  | stop : CppLogical isAnd rhs (.ok (!isAnd)) (.ok (!isAnd))
  | proceed : CppLogical isAnd rhs (.ok isAnd) (rhs ())

theorem cpp_logical_exact (isAnd : Bool) (lhs : Except Failure Bool)
    (rhs : Unit → Except Failure Bool) (out : Except Failure Bool) :
    CppLogical isAnd rhs lhs out ↔ referenceLogical isAnd lhs rhs = out := by
  constructor
  · intro step
    cases step <;> cases isAnd <;> rfl
  · intro same
    subst out
    cases lhs with
    | error reason => exact .leftFault reason
    | ok left =>
      cases isAnd <;> cases left
      · exact .proceed
      · exact .stop
      · exact .stop
      · exact .proceed

/-- The Boolean connective tree shared by source and generated expressions.
    Leaves represent the operand expressions that need their own refinement. -/
inductive LogicalTree (Operand : Type) where
  | leaf (operand : Operand)
  | node (isAnd : Bool) (left right : LogicalTree Operand)

def LogicalTree.eval (operand : Operand → Except Failure Bool) :
    LogicalTree Operand → Except Failure Bool
  | .leaf value => operand value
  | .node isAnd left right =>
    referenceLogical isAnd (left.eval operand) (fun _ => right.eval operand)

inductive LogicalTree.CppEval (operand : Operand → Except Failure Bool) :
    LogicalTree Operand → Except Failure Bool → Prop where
  | leaf (value : Operand) : CppEval operand (.leaf value) (operand value)
  | node (isAnd : Bool) (left right : LogicalTree Operand) (l r result : Except Failure Bool) :
    CppEval operand left l → CppEval operand right r →
    CppLogical isAnd (fun _ => r) l result →
    CppEval operand (.node isAnd left right) result

/-- Compositional refinement for any connective tree with refined leaves.
    The right derivation describes the operand's result if evaluated. Only
    the logical operator rule can propagate it to the result of the node. -/
theorem LogicalTree.cpp_exact (tree : LogicalTree Operand)
    (native reference : Operand → Except Failure Bool)
    (leaves : ∀ atom, native atom = reference atom) (out : Except Failure Bool) :
    tree.CppEval native out ↔ tree.eval reference = out := by
  induction tree generalizing out with
  | leaf value =>
    constructor
    · intro run
      cases run
      exact (leaves value).symm
    · intro same
      change reference value = out at same
      rw [← same, ← leaves value]
      exact .leaf value
  | node isAnd left right leftIH rightIH =>
    constructor
    · intro run
      cases run with
      | node _ _ _ l r _ leftRun rightRun operator =>
        change referenceLogical isAnd (left.eval reference) (fun _ => right.eval reference) = out
        rw [(leftIH l).mp leftRun, (rightIH r).mp rightRun]
        exact (cpp_logical_exact _ _ _ _).mp operator
    · intro same
      exact .node isAnd left right _ _ out ((leftIH _).mpr rfl) ((rightIH _).mpr rfl)
        ((cpp_logical_exact _ _ _ _).mpr same)

/-- Close the operand-refinement premise for arbitrary trees of actor
    equality or inequality, using the checked representation of each slot. -/
theorem actor_table_logical_exact {table : List Nat} (fresh : FreshActorTable table)
    (javaBound : table.length ≤ 2147483647)
    (address : Fin table.length → Nat)
    (lookup : ∀ id, table[(UInt32.ofNat id.val).toNat]? = some (address id))
    (tree : LogicalTree (Bool × Fin table.length × Fin table.length))
    (out : Except Failure Bool) :
    tree.CppEval (fun (negate, a, b) =>
      .ok (if negate then Bool.not (address a == address b) else address a == address b)) out ↔
    tree.eval (fun (negate, a, b) =>
      .ok (if negate then Bool.not (a.val == b.val) else a.val == b.val)) = out := by
  apply LogicalTree.cpp_exact
  rintro ⟨negate, a, b⟩
  have cmp := allocated_actor_comparisons fresh javaBound a.isLt b.isLt (lookup a) (lookup b)
  simp only [cmp.1]

include ops in
theorem cpp_logical_handler_result (isAnd : Bool) (left right : Expr) (vars : Store)
    (lhs : Except Failure Bool) (rhs : Unit → Except Failure Bool) (out : Except Failure Bool)
    (leftExact : (left vars >>= flag) = lhs.mapError some)
    (rightExact : (right vars >>= flag) = (rhs ()).mapError some)
    (evaluated : CppLogical isAnd rhs lhs out) :
    calcBinary (if isAnd then "&&" else "||") left right vars =
      (out.map Value.flag).mapError some := by
  have same := (cpp_logical_exact isAnd lhs rhs out).mp evaluated
  subst out
  have lifted (mode : Bool) :
      (referenceLogical mode (lhs.mapError some)
        (fun _ => (rhs ()).mapError some)).map Value.flag =
      ((referenceLogical mode lhs rhs).map Value.flag).mapError some := by
    cases lhs with
    | error _ => rfl
    | ok b =>
      cases mode <;> cases b <;> simp [referenceLogical, Except.mapError, Except.map] <;>
        cases rhs () <;> rfl
  cases isAnd
  · change (referenceLogical false (left vars >>= flag)
        (fun _ => right vars >>= flag)).map Value.flag = _
    rw [leftExact, rightExact]
    exact lifted false
  · change (referenceLogical true (left vars >>= flag)
        (fun _ => right vars >>= flag)).map Value.flag = _
    rw [leftExact, rightExact]
    exact lifted true


private def integralCast (ops : AriaJournalScalarGuards.Arithmetic) :
    Kind → Int32 → Int32
  | .byte => ops.toByte
  | .short => ops.toShort
  | _ => id

private theorem integral_cast_exact (target : Kind) (operand : Eval Int32) :
    operand.map (integralCast AriaJournalScalarGuards.native target) =
    operand.map (integralCast AriaJournalScalarGuards.reference target) := by
  rw [AriaJournalScalarGuards.arithmetic_exact]

/-- Restrict actor identity casts to typed scalar references. The frontend
    excludes inheritance. No cross-class downcast is inferred here. -/
def sameActorOperand (target : String) (operand : Json) : Bool := Id.run do
  if (kind target).isSome then return false
  let some [.str "term", _, _, ty, indices, suffix] := items operand | return false
  return items ty == some [.str "type", .str target] &&
    items indices == some [] && items suffix == some [.str "absent"]

private def identityCast (actor : Bool) (x : Eval Value) : Eval Value := do
  let value ← x
  match actor, value with
  | true, .actor _ | true, .nullActor | false, .flag _ => return value
  | _, _ => .error none

private theorem identityCast_exact (actor : Bool) (x : Eval Value)
    (typed : ∀ v, x = .ok v → match actor, v with
      | true, .actor _ | true, .nullActor | false, .flag _ => True
      | _, _ => False) : identityCast actor x = x := by
  cases x with
  | error => rfl
  | ok v =>
    have h := typed v rfl
    cases actor <;> cases v <;> first | rfl | contradiction

-- In the fragment concrete classes have no inheritance. A successful
-- inner cast already establishes the class of any non-null result.
private def classCast (target actual : String) : Value → Eval Value
  | .actor id => .ok (if actual == target then .actor id else .nullActor)
  | .nullActor => .ok .nullActor
  | _ => .error none

private theorem classCast_exact (target actual : String) (id : Nat) :
    classCast target actual (.actor id) =
      .ok (if actual = target then .actor id else .nullActor) := by
  simp [classCast]

private def actorCastExpr (target : String) (operand : Json) (child : Expr) : Option Expr := do
  match ← items operand with
  | [.str "term", .str "sender", .str "reserved-word", _, _, _] =>
    return fun vars => do
      let value ← child vars
      let (.scalar (.ref actual), _) ← read vars ⟨"reserved-word","sender"⟩ | .error none
      classCast target actual value
  | [.str "cast", ty, _] =>
    let [.str "type", .str actual] ← items ty | none
    guard (kind actual).isNone
    return fun vars => child vars >>= classCast target actual
  | _ => none

private def expr : Nat → Json → Option Expr
  | 0, _ => none
  | fuel + 1, node => do
    match ← items node with
    | [.str "literal", typeNode, .str text] =>
      let v ← literal typeNode text
      return fun _ => .ok v
    | [.str "binary", .str op, left, right] =>
      if ["&&", "||", "==", "!=", "+", "-", "*", "/", "%", "<", "<=", ">", ">="].contains op then
        let l ← expr fuel left
        let r ← expr fuel right
        if op == "&&" || op == "||" then
          return fun vars => (ops.logical (op == "&&") (l vars >>= flag)
            (fun _ => r vars >>= flag)).map Value.flag
        return calcBinary op l r
      else none
    | [.str "cast", typeNode, operand] =>
      let child ← expr fuel operand
      -- Evaluate a fixed-size cast once. Shape.store checks the extent,
      -- copies all elements and performs the declared signed conversion.
      if let some (.array base n) := shape typeNode then
        return fun vars => do
          let source ← child vars
          requireValue ((Shape.array base n).store source)
      let [.str "type", .str name] ← items typeNode | none
      if sameActorOperand name operand then return fun vars => identityCast true (child vars)
      if (kind name).isNone then actorCastExpr name operand child else do
        let target ← kind name
        match target with
        | .flag => return fun vars => identityCast false (child vars)
        | .ref _ => none
        | .word | .short | .byte =>
          return fun vars => ((child vars >>= word).map
            (integralCast ops.number target)).map Value.word
    | [.str "unary", .str op, value] =>
      let child ← expr fuel value
      if op == "!" then return fun vars => (child vars >>= flag).map (fun b => .flag (!b))
      else if op == "-" then
        return fun vars => (child vars >>= word >>= arithmetic .subtract 0).map .word
      else if op == "+" then return fun vars => (child vars >>= word).map .word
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
          (requireValue (ops.load xs n)).map Atom.value
      | _ => none

private abbrev Parameter := String × Shape
private structure Message where
  tag : Nat
  priority : Int
  sender : Nat
  args : List Value
  encoded : List Nat

private structure ActorState where
  fields : Store
  queue : List Message

private def actorStateEqual (left right : ActorState) : Bool :=
  List.isEqv left.fields right.fields
    (fun (key, ty, value) (key', ty', value') =>
      key == key' && shapeEqual ty ty' && valueEqual value value') &&
  List.isEqv left.queue right.queue
    (fun a b => a.tag == b.tag && a.sender == b.sender && List.isEqv a.args b.args valueEqual)

private structure Machine where
  vars : Store
  world : List ActorState

private abbrev Target := String × Nat × List Parameter

private structure MailboxLayout where
  className : String
  capacity : Nat
  targets : List Target
  payloadWidth : Nat
  priorities : List (Nat × Int)

private structure Context where
  actor : Nat
  known : List (String × Nat)
  layouts : List MailboxLayout
  executing : Bool

-- Macros.vm putListToArray writes numeric fields first, then bits in
-- declaration order, starting at the least significant bit of each byte.
private def numericSize : Kind → Nat
  | .word => 4
  | .short => 2
  | .byte => 1
  | .flag => 0
  | .ref _ => 8

private def elements : Shape → Kind × Nat
  | .scalar k => (k, 1)
  | .array k n => (k, n)

private def packBits (bits : List Bool) : List Nat :=
  (List.range ((bits.length + 7) / 8)).map fun i =>
    ((bits.drop (8 * i)).take 8).foldr (fun b n => (if b then 1 else 0) + 2*n) 0

-- Non-null FTTS actorReferenceKey padded to the 64-bit pointer slot.
def actorSlot (id : Nat) : List Nat :=
  [1, id / 16777216 % 256, id / 65536 % 256, id / 256 % 256, id % 256, 0, 0, 0]

theorem actorSlot_exact {i j : Nat} (hi : i < 4294967296) (hj : j < 4294967296) :
    actorSlot i = actorSlot j ↔ i = j := by
  constructor
  · intro h
    simp [actorSlot] at h
    omega
  · intro h
    rw [h]

/-- For live entries of a fresh allocation table, the normalized FTTS
    slots identify exactly the same pairs as native pointer equality. -/
theorem actorSlot_native_eq {table : List Nat} (fresh : FreshActorTable table)
    (bound : table.length ≤ 2147483647) {a b left right : Nat}
    (ha : a < table.length) (hb : b < table.length)
    (la : table[(UInt32.ofNat a).toNat]? = some left)
    (lb : table[(UInt32.ofNat b).toNat]? = some right) :
    actorSlot a = actorSlot b ↔ left = right := by
  have eq := (allocated_actor_comparisons fresh bound ha hb la lb).1
  rw [actorSlot_exact (by omega) (by omega)]
  exact (by simpa only [beq_iff_eq] using (Bool.eq_iff_iff.mp eq).symm)

private def encodeFields (layouts : List MailboxLayout) (fields : Store) : Option (List Nat) := do
  let mut raw := []
  let mut bits := []
  for (_, ty, value) in fields do
    if let .scalar (.ref cls) := ty then
      if let .nullActor := value then
        raw := raw ++ List.replicate 8 0
        continue
      let .actor id := value | none
      let target ← layouts[id]?
      if target.className != cls || id ≥ 4294967296 then none
      raw := raw ++ actorSlot id
      continue
    let (k, count) := elements ty
    let atoms ← match value with
      | .array xs => some xs
      | v => v.atom.map (fun x => [x])
    if atoms.length != count then none
    for atom in atoms do
      match k, atom with
      | .flag, .flag b => bits := b :: bits
      | .flag, _ => none
      | _, .word n =>
        let bytes := AriaScalarSnapshot.wordBytes (AriaScalarSnapshot.intBytes n.toInt)
        raw := raw ++ bytes.take (numericSize k)
      | _, _ => none
  return raw ++ packBits bits.reverse

private def payload (width : Nat) (raw : List Nat) : Option (List Nat) :=
  if raw.length ≤ width then some (raw ++ List.replicate (width - raw.length) 0) else none

private theorem padded_width (width : Nat) (raw : List Nat) (fits : raw.length ≤ width) :
    ∃ bytes, payload width raw = some bytes ∧ bytes.length = width := by
  simp [payload, fits, Nat.add_sub_of_le fits]

/-- For untimed messages the FTTS queue orders by priority, tag, sender
    and unsigned payload bytes. -/
private def insertMessage (width : Nat) (item : Message) (queue : List Message) :
    Option (List Message) := do
  let bytes ← payload width item.encoded
  let keys ← queue.mapM (fun msg => do return (msg, ← payload width msg.encoded))
  let before := keys.takeWhile (fun (msg, raw) =>
    (compare (msg.priority, msg.tag, msg.sender, raw) (item.priority, item.tag, item.sender, bytes)) != .gt)
  return before.map Prod.fst ++ item :: (keys.drop before.length).map Prod.fst

-- Reference bindings are read-only and reconstructed for each handler.
private def actorReferences (c : Context) : Store :=
  let self : Variable := ⟨"reserved-word", "self"⟩
  let entry (key : Variable) (id : Nat) : Variable × Shape × Value :=
    (key, .scalar .word, .actor id)
  entry self c.actor :: c.known.map (fun (name, id) => entry ⟨"known-rebec", name⟩ id)

private abbrev Single := Context → Machine → Eval Machine

-- The store is a stack. A declaration in a nested C++ block may hide
-- another local with the same AST label, even with a different type.
private def assignFirst (key : Variable) (value : Value) : Store → Store
  | [] => []
  | row :: rest =>
    if row.1 == key then (row.1, row.2.1, value) :: rest
    else row :: assignFirst key value rest

private def write (key : Variable) (value : Value) (machine : Machine) : Machine :=
  { machine with vars := assignFirst key value machine.vars }

private theorem assign_size (key : Variable) (v : Value) (xs : Store) :
    (assignFirst key v xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [assignFirst]; split <;> simp [ih]

private def leave (depth : Nat) (xs : Store) := xs.drop (xs.length - depth)

-- A write anywhere below new bindings survives the end of the block.
private theorem outer_write (key : Variable) (v : Value) (locals outer : Store)
    (free : ∀ x ∈ locals, (x.1 == key) = false) :
    leave outer.length (assignFirst key v (locals ++ outer)) = assignFirst key v outer := by
  have eq : assignFirst key v (locals ++ outer) = locals ++ assignFirst key v outer := by
    induction locals with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.cons_append,assignFirst,free x (by simp),Bool.false_eq_true,if_false]
      rw [ih (fun y hy => free y (by simp [hy]))]
  rw [eq]
  simp [leave,assign_size]

private theorem shadow_write (key : Variable) (ty : Shape) (old v : Value) (outer : Store) :
    leave outer.length (assignFirst key v ((key,ty,old)::outer)) = outer := by
  have same : (key == key) = true := by
    cases key with
    | mk s n => change ((s == s) && (n == n)) = true; simp
  have depth : outer.length + 1 - outer.length = 1 := by omega
  simp [assignFirst,same,leave,depth]

#print axioms outer_write
#print axioms shadow_write

private def checkedStore (c : Context) (ty : Shape) (v : Value) : Eval Value := do
  if let .scalar (.ref cls) := ty then
    if let .nullActor := v then return .nullActor
    let .actor id := v | .error none
    let layout ← requireValue c.layouts[id]?
    if layout.className != cls then .error none
  requireValue (ty.store v)

private def assignment (fuel : Nat) (target : Json) (change : Value → Expr) : Option Single := do
  let (key, indices) ← variableRef target
  if !["state-variable", "local-variable", "method-param-variable"].contains key.scope then none else
    match indices with
    | [] => return fun c m => do
      let (ty, old) ← read m.vars key
      let v ← change old m.vars
      return write key (← checkedStore c ty v) m
    | [index] =>
      let atIndex ← expr fuel index
      return fun _ m => do
        let i ← atIndex m.vars >>= word
        let (ty, old) ← read m.vars key
        let .array element _ := ty | .error none
        let .array xs := old | .error none
        let n ← checkedIndex xs i
        let v ← change (← requireValue (ops.load xs n)).value m.vars
        let stored ← requireValue (element.store v >>= Value.atom)
        return write key (.array (ops.put xs n stored)) m
    | _ => none

private def addDeclarations (c : Context) (rows : List (Variable × Shape × Expr)) (machine : Machine) :
    Eval Machine :=
  rows.foldlM (fun m (key, ty, initValue) => do
    if key.scope != "local-variable" && m.vars.any (fun row => row.1 == key) then .error none
    else
      let v ← initValue m.vars
      let stored ← checkedStore c ty v
      return { m with vars := (key, ty, stored) :: m.vars }) machine

private def bind : List Parameter → List Value → Option Store
  | [], [] => some []
  | (name, ty) :: rest, v :: values => do
    return (⟨"method-param-variable", name⟩, ty, ← ty.store v) :: (← bind rest values)
  | _, _ => none

private def enqueue (receiver : Expr) (name : String) (arguments : List Expr) : Single := fun c m => do
  -- The generated lambda checks the receiver before evaluating argument zero.
  let targetValue ← receiver m.vars
  if let .nullActor := targetValue then .error (some .assertion)
  let .actor destination := targetValue | .error none
  let values ← arguments.mapM (fun arg => arg m.vars)
  let actor ← requireValue (ops.load m.world destination)
  let layout ← requireValue c.layouts[destination]?
  let (_, tag, params) ← requireValue (layout.targets.find? (fun row => row.1 == name))
  let bound ← requireValue (bind params values)
  if ops.room actor.queue.length layout.capacity (destination == c.actor && c.executing) then
    let priority := ((layout.priorities.find? (fun row => row.1 == tag)).map Prod.snd).getD 2147483647
    let encoded ← requireValue (encodeFields c.layouts bound)
    let entry : Message := ⟨tag, priority, c.actor, bound.map (fun field => field.2.2), encoded⟩
    let queue ← requireValue (insertMessage layout.payloadWidth entry actor.queue)
    return { m with world := ops.put m.world destination { actor with queue := queue } }
  else .error (some .queueOverflow)

include ops in
private theorem null_receiver_first (receiver : Expr) (name : String)
    (arguments : List Expr) (c : Context) (m : Machine)
    (null : receiver m.vars = .ok .nullActor) :
    enqueue receiver name arguments c m = .error (some .assertion) := by
  unfold enqueue
  rw [null]
  rfl

include ops in
private theorem receiver_fault_first (receiver : Expr) (name : String)
    (arguments : List Expr) (c : Context) (m : Machine)
    (fault : receiver m.vars = .error e) :
    enqueue receiver name arguments c m = .error e := by
  unfold enqueue
  rw [fault]
  rfl

-- After the receiver is evaluated the argument and queue logic depends
-- only on the resulting reference. This also covers nested actor casts.
include ops in
private theorem resolved_receiver (id : Nat) (receiver : Expr) (name : String)
    (arguments : List Expr) (c : Context) (m : Machine)
    (resolved : receiver m.vars = .ok (.actor id)) :
    enqueue receiver name arguments c m =
      enqueue (fun _ => .ok (.actor id)) name arguments c m := by
  unfold enqueue
  rw [resolved]

#print axioms receiver_fault_first
#print axioms resolved_receiver

-- For a cast of sender the runtime class determines both the destination
-- and whether any argument can be evaluated. No restriction on the payload.
include ops in
private theorem cast_sender_send (target actual : String) (sender : Nat)
    (ty : Json) (name : String) (args : List Expr) (c : Context) (m : Machine)
    (binding : read m.vars ⟨"reserved-word","sender"⟩ = .ok (.scalar (.ref actual),.actor sender)) :
    (actorCastExpr target (.arr #[.str "term",.str "sender",.str "reserved-word",ty,
       .arr #[],.arr #[.str "absent"]]) (fun vs => (read vs ⟨"reserved-word","sender"⟩).map Prod.snd)).map
      (fun recv => enqueue recv name args c m) =
    some (if actual = target then enqueue (fun _ => .ok (.actor sender)) name args c m
          else .error (some .assertion)) := by
  let recv : Expr := fun vs => do
    let value ← (read vs ⟨"reserved-word","sender"⟩).map Prod.snd
    let (.scalar (.ref cls), _) ← read vs ⟨"reserved-word","sender"⟩ | .error none
    classCast target cls value
  change some (enqueue recv name args c m) = _
  have h : recv m.vars = .ok (if actual = target then .actor sender else .nullActor) := by
    unfold recv
    rw [binding]
    exact classCast_exact target actual sender
  split
  · rename_i eq
    rw [if_pos eq] at h
    rw [resolved_receiver sender _ _ _ _ _ h]
  · rename_i ne
    rw [if_neg ne] at h
    rw [null_receiver_first _ _ _ _ _ h]

#print axioms cast_sender_send

private theorem null_distinct (id : Nat) :
    valueEqual .nullActor (.actor id) = false ∧
    equalValue .nullActor (.actor id) = .ok false ∧
    List.replicate 8 0 ≠ actorSlot id := by
  refine ⟨rfl,rfl,?_⟩
  simp [actorSlot, List.replicate_succ]

#print axioms null_receiver_first
#print axioms null_distinct

private def call (fuel : Nat) (receiver : Option Expr) (node : Json) : Option Single := do
  let [.str "term", .str name, .str scope, _, indices, suffix] ← items node | none
  let [] ← items indices | none
  let [.str "args", .arr args] ← items suffix | none
  let arguments ← args.toList.mapM (expr fuel)
  if scope == "message-server" then
    let target := receiver.getD (fun vars => (read vars ⟨"reserved-word", "self"⟩).map Prod.snd)
    return enqueue target name arguments
  else if receiver.isNone && scope == "built-in-method" && name == "assertion" then
    let [guardValue] := arguments | none
    return fun _ m => do
      ops.assertOk (← guardValue m.vars >>= flag)
      return m
  else none

theorem branchBind_exact {E A B : Type} (xs : List (Except E A))
    (k : A → List (Except E B)) (out : Except E B) :
    out ∈ branchBind xs k ↔
      (∃ e, .error e ∈ xs ∧ out = .error e) ∨ (∃ a, .ok a ∈ xs ∧ out ∈ k a) := by
  rw [branchBind, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | error e => exact .inl ⟨e, hx, List.mem_singleton.mp h⟩
    | ok a => exact .inr ⟨a, hx, h⟩
  · rintro (⟨e, h, rfl⟩ | ⟨a, h, ha⟩)
    · exact ⟨.error e, h, List.mem_singleton_self _⟩
    · exact ⟨.ok a, h, ha⟩

/-- Relational specification of a block. Errors are terminal even when
    other alternatives are still executing later commands. -/
def branchReach {E A : Type} : List (A → List (Except E A)) →
    (Except E A → Prop) → Except E A → Prop
  | [], reachable => reachable
  | cmd :: rest, reachable => branchReach rest (fun out =>
      (∃ e, reachable (.error e) ∧ out = .error e) ∨
      (∃ a, reachable (.ok a) ∧ out ∈ cmd a))

theorem all_branches_exact {E A : Type} (code : List (A → List (Except E A)))
    (initial : List (Except E A)) (out : Except E A) :
    out ∈ code.foldl branchBind initial ↔ branchReach code (· ∈ initial) out := by
  induction code generalizing initial with
  | nil => rfl
  | cons cmd rest ih =>
    rw [List.foldl_cons, ih, branchReach]
    have exactStep := fun x => propext (branchBind_exact initial cmd x)
    rw [funext exactStep]

private abbrev Command := Context → Machine → List (Eval Machine)

private def single (cmd : Single) : Command := fun c m => [cmd c m]

private def sequenceCommands (code : List Command) : Command := fun c m =>
  (code.map (fun cmd => cmd c)).foldl branchBind [.ok m]

/-- Specialize ordered dynamic replay to the exact commands used for
    decoded blocks, retaining successful worlds, faults and multiplicity. -/
private theorem sequenceCommands_ordered (code : List Command) (c : Context) (m : Machine)
    (out : List (Eval Machine)) :
    AriaNativeRuntimeInvariants.Emits
      [⟨0,[AriaOrderedHandler.plan (code.map (fun cmd => cmd c)) (.ok m)]⟩] out ↔
      out = sequenceCommands code c m :=
  AriaOrderedHandler.emitted_block _ _ _

private theorem sequenceCommands_exact (code : List Command) (c : Context) (m : Machine)
    (out : Eval Machine) :
    out ∈ sequenceCommands code c m ↔
      branchReach (code.map (fun cmd => cmd c)) (· ∈ [.ok m]) out :=
  all_branches_exact _ _ _

private def alternatives (fuel : Nat) (node : Json) : Option (List Expr) := do
  match ← items node with
  | [.str "choice", .arr values] =>
    if values.isEmpty then none else values.toList.mapM fun v => do
      let [.str "literal", _, _] ← items v | none
      expr fuel v
  | _ => return [← expr fuel node]

private def selectCommands (cmds : List Single) : Command := fun c m =>
  cmds.map fun cmd => cmd c m

private theorem selectCommands_exact (cmds : List Single) (c : Context) (m : Machine)
    (out : Eval Machine) :
    out ∈ selectCommands cmds c m ↔ ∃ cmd ∈ cmds, cmd c m = out := by
  exact List.mem_map

-- A temporary lives in the generated namespace. The source continuation
-- sees only the user binding. Resolve the initializer in the incoming
-- store and copy the already converted value (including array contents).
private def stagedLocal (name : String) (ty : Shape) (rhs : Expr) : Single := fun c m => do
  let raw ← rhs m.vars
  let saved ← checkedStore c ty raw
  let tmp : Variable := ⟨"generated", AriaInitializer.saved name⟩
  let tempStore := (tmp, ty, saved) :: m.vars
  let (_, value) ← read tempStore tmp
  return {m with vars := (⟨"local-variable",name⟩,ty,value) :: m.vars}

include ops in
private theorem staged_exact (name : String) (ty : Shape) (rhs : Expr)
    (c : Context) (m : Machine) :
    stagedLocal name ty rhs c m =
      addDeclarations c [(⟨"local-variable",name⟩,ty,rhs)] m := by
  have lookup (v : Value) :
      let tmp : Variable := ⟨"generated", AriaInitializer.saved name⟩
      read ((tmp,ty,v)::m.vars) tmp = .ok (ty,v) := by
    let tmp : Variable := ⟨"generated", AriaInitializer.saved name⟩
    have same : (tmp == tmp) = true := by
      change (("generated" == "generated") && (AriaInitializer.saved name == AriaInitializer.saved name)) = true
      simp
    change read ((tmp,ty,v)::m.vars) tmp = _
    simp [read,List.find?_cons,same,requireValue]
  unfold stagedLocal addDeclarations
  simp only [List.foldlM_cons, List.foldlM_nil,lookup]
  cases rhs m.vars with
  | error => rfl
  | ok v =>
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false, Except.bind, Bind.bind]
    cases checkedStore c ty v <;> rfl

-- Supply the type spelling, initializer and indentation at each declaration.
-- This pass checks the emitter's result. It does not validate the expression
-- renderer or the C++ compiler. Both paths share the decoded RHS semantics.
abbrev Rendering := String → Json → String × String × String
private abbrev Declare := String → String → Json → Shape → Expr → Single

private def direct : Declare := fun scope name _ ty rhs c m =>
  addDeclarations c [(⟨scope,name⟩, ty, rhs)] m

private def lowered (code : String) (render : Rendering) : Declare :=
  fun scope name init ty rhs c m =>
    if scope = "local-variable" ∧ (items init != some [.str "absent"]) = true then
      let (cppType,value,tab) := render name init
      if AriaInitializer.run code cppType name value tab =
          some (AriaInitializer.emit cppType name value tab) then
        if AriaInitializer.collision name value then stagedLocal name ty rhs c m
        else direct scope name init ty rhs c m
      else .error none
    else direct scope name init ty rhs c m

include ops in
private theorem lower_exact {code : String} (pin : code = AriaInitializer.listing AriaInitializer.method)
    (render : Rendering) : lowered code render = direct := by
  funext scope name init ty rhs c m
  unfold lowered
  split
  · rename_i h
    obtain ⟨rfl,_⟩ := h
    cases render name init with
    | mk tp rest =>
      cases rest with
      | mk text indent =>
        simp only [AriaInitializer.translation pin, ↓reduceIte]
        split
        · exact staged_exact name ty rhs c m
        · rfl
  · rfl

#print axioms lower_exact

private def withBlockScope (command : Command) : Command := fun c before =>
  (command c before).map fun result => result.map fun after =>
    { after with vars := leave before.vars.length after.vars }

private def chooseBranch (condition : Expr) (yes no : Command) : Command := fun c machine =>
  match condition machine.vars >>= flag with
  | .error e => [.error e]
  | .ok taken => withBlockScope (if taken then yes else no) c machine

private def runCounted (test : Expr) (body : Command) (c : Context) :
    Nat → Machine → List (Eval Machine)
  | remaining, m =>
    match test m.vars >>= flag with
    | .error e => [.error e]
    | .ok false => [.ok m]
    | .ok true => match remaining with
      | 0 => [.error none]
      | n + 1 => branchBind (withBlockScope body c m) (runCounted test body c n)

private def countedCommand (fuel : Nat) (condition : Json) (body : Command) :
    Option Command := do
  let [.str "binary", .str "<", counter, bound] ← items condition | none
  let (_, []) ← variableRef counter | none
  let [.str "literal", ty, .str text] ← items bound | none
  let .word limit ← literal ty text | none
  let current ← expr fuel counter
  let test ← expr fuel condition
  return fun c m =>
    match current m.vars >>= word with
    | .error e => [.error e]
    | .ok start => runCounted test body c (limit.toInt - start.toInt).toNat m

theorem counted_budget_step (limit start : Int) (enabled : start < limit) :
    (limit - start).toNat = (limit - (start + 1)).toNat + 1 := by omega

-- Evaluating an unused expression may still raise an observable fault.
private def discard (value : Expr) : Single := fun _ m =>
  (value m.vars).map (fun _ => m)

private theorem discard_exact (value : Expr) (c : Context) (m : Machine) :
    discard value c m = match value m.vars with
      | .ok _ => .ok m
      | .error e => .error e := by
  unfold discard
  cases value m.vars <;> rfl

private def stmt (declare : Declare) (scope : String) : Nat → Json → Option Command
  | 0, _ => none
  | fuel + 1, node => do
    match ← items node with
    | [.str "block", .arr body] =>
      let code ← body.toList.mapM (stmt declare scope fuel)
      return withBlockScope (sequenceCommands code)
    | [.str "absent"] => return fun _ machine => [.ok machine]
    | [.str "while", condition, body] =>
      countedCommand fuel condition (← stmt declare scope fuel body)
    | [.str "if", condition, yes, no] =>
      return chooseBranch (← expr fuel condition) (← stmt declare scope fuel yes) (← stmt declare scope fuel no)
    | [.str "declare", typeNode, .arr rows] =>
      let ty ← match shape typeNode with
        | some ty => some ty
        | none => do
          if scope != "local-variable" && scope != "state-variable" then none
          let [.str "type", .str cls] ← items typeNode | none
          some (Shape.scalar (.ref cls))
      let code ← rows.toList.mapM fun row => do
        let [.str "local", .str name, init] ← items row | none
        let values ← if items init == some [.str "absent"] then
          some [fun _ => .ok ty.default] else alternatives fuel init
        return selectCommands (values.map (declare scope name init ty))
      return sequenceCommands code
    | [.str "binary", .str "=", target, rhs] =>
      let values ← alternatives fuel rhs
      return selectCommands (← values.mapM fun value => assignment fuel target (fun _ => value))
    | [.str form, .str op, target] =>
      if ["unary", "postfix"].contains form && ["++", "--"].contains op then
        let update := if op == "++" then AriaNativeCheckedIntOps.Op.add else .subtract
        return single (← assignment fuel target (fun current _ =>
          (word current >>= fun n => arithmetic update n 1).map .word))
      else return single (discard (← expr (fuel+1) node))
    | [.str "member", receiver, message] =>
      let target ← expr fuel receiver
      return single (← call fuel (some target) message)
    | _ =>
      if let some cmd := call fuel none node then return single cmd
      return single (discard (← expr (fuel+1) node))
termination_by structural fuel _ => fuel

private structure HandlerRow where
  target : Target
  priority : Int
  globalPriority : Bool
  body : Command

private structure ClassProgram where
  name : String
  layout : MailboxLayout
  references : List (String × String)
  setup : List Command
  constructors : List (List Parameter × Command)
  handlers : List HandlerRow

private structure InstanceProgram where
  actorClass : ClassProgram
  known : List (String × Nat)
  priority : Int
  arguments : List Json
  actualTypes : Option (List Kind)
  mainVars : Store

private structure Program where
  actors : List InstanceProgram
  initial : List (Eval (List ActorState))
  globalPriority : Bool

private def handlerParameter (arg : Json) : Option Parameter := do
  let [.str "parameter", .str parameter, typeNode] ← items arg | none
  if let some ty := shape typeNode then return (parameter, ty)
  let [.str "type", .str cls] ← items typeNode | none
  return (parameter, .scalar (.ref cls))

private def handlerParameters (node : Json) : Option (List Parameter) := do
  (← items (← field node "parameters")).mapM handlerParameter

private theorem parameters_in_order (args : List Json)
    (ok : ∀ a ∈ args, ∃ p, handlerParameter a = some p) :
    ∃ params, args.mapM handlerParameter = some params ∧
      params.map some = args.map handlerParameter := by
  induction args with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a rest ih =>
    obtain ⟨p,h⟩ := ok a (by simp)
    obtain ⟨ps,tail,eq⟩ := ih (fun x hx => ok x (by simp [hx]))
    exact ⟨p :: ps, by simp [List.mapM_cons, h, tail], by simp [eq, h]⟩

private def priority (node : Json) (globalAllowed : Bool) : Option (Int × Bool) := do
  match ← items (← field node "priorities") with
  | [] => some (2147483647, false)
  | [.arr annotation] =>
    let [.str name, value] := annotation.toList | none
    if name == "priority" || (globalAllowed && name == "globalPriority") then
      return (← (fromJson? value : Except String Int).toOption, name == "globalPriority")
    else none
  | _ => none

private def handlerTarget (node : Json) : Option Target := do
  let name : String ← attr node "name"
  let tag : Nat ← attr node "id"
  return (name, tag, ← handlerParameters node)

private def handlerRow (declare : Declare) (fuel : Nat) (node : Json) : Option HandlerRow := do
  let target ← handlerTarget node
  let bodyNode ← field node "body"
  let command ← stmt declare "local-variable" fuel bodyNode
  let (rank, global) ← priority node true
  return ⟨target, rank, global, command⟩

private def width (row : HandlerRow) : Nat :=
  let sizes := row.target.2.2.map (fun p => elements p.2)
  let raw := (sizes.map fun (k,n) => numericSize k * n).sum
  let bits := (sizes.map fun (k,n) => if numericSize k == 0 then n else 0).sum
  raw + (bits + 7) / 8

private def constructorBody (declare : Declare) (fuel : Nat) (row : Json) : Option (List Parameter × Command) := do
  let arity : Nat ← attr row "arity"
  let parameters ← if arity == 0 then some [] else handlerParameters row
  if parameters.length != arity then none else
    return (parameters, ← stmt declare "local-variable" fuel (← field row "body"))

private def referenceDeclaration (row : Json) : Option (String × String) := do
  let [.str "reference", .str member, .str clsName] ← items row | none
  return (member, clsName)

private def distinctNames (names : List String) : Bool :=
  names.eraseDups.length == names.length

private def classList (cls : Json) (key : String) : Option (List Json) :=
  field cls key >>= items

private def collectHandlers (declare : Declare) (fuel : Nat) (cls : Json) : Option (List HandlerRow) :=
  (classList cls "handlers").bind (fun methods => methods.mapM (handlerRow declare fuel))

private def collectState (declare : Declare) (fuel : Nat) (cls : Json) : Option (List Command) :=
  (classList cls "state").bind (fun fields => fields.mapM (stmt declare "state-variable" fuel))

private def collectReferences (cls : Json) : Option (List (String × String)) :=
  (classList cls "known").bind (fun declarations => declarations.mapM referenceDeclaration)

private def classHeader (cls : Json) : Option (String × Nat) := do
  let annotations : Nat ← attr cls "annotations"
  if annotations == 0 then return (← attr cls "actor", ← attr cls "capacity") else none

private def classProgram (declare : Declare) (fuel : Nat) (cls : Json) : Option ClassProgram :=
  match classHeader cls, (classList cls "constructors").bind (fun cs => cs.mapM (constructorBody declare fuel)),
      collectState declare fuel cls,
      collectHandlers declare fuel cls, collectReferences cls with
  | some (name, capacity), some ctors, some setup, some handlers, some references =>
    let targets := handlers.map HandlerRow.target
    if targets.map (fun entry => entry.2.1) != List.range' 1 targets.length ||
        !distinctNames (targets.map Prod.fst) then none else
      some ⟨name, ⟨name, capacity, targets, handlers.foldl (fun n row => max n (width row)) 0,
        handlers.map (fun row => (row.target.2.1, row.priority))⟩,
        references, setup, ctors, handlers⟩
  | _, _, _, _, _ => none

private structure InstanceRow where
  name : String
  className : String
  bindings : List String
  priority : Int
  arguments : List Json
  actualTypes : Option (List Kind)

private def bindingTerm (node : Json) : Option String := do
  let [.str "term", .str target, _, _, indices, suffix] ← items node | none
  if items indices == some [] && items suffix == some [.str "absent"] then some target else none

private def instanceRow (row : Json) (readArguments : Bool := true) : Option InstanceRow := do
  let name : String ← attr row "name"
  let className : String ← attr row "actor"
  let arguments : Nat ← attr row "arguments"
  let (rank, _) ← priority row false
  let terms ← items (← field row "bindingTerms")
  let refs ← terms.mapM bindingTerm
  let args ← if !readArguments || arguments == 0 then some [] else
    field row "argumentTerms" >>= items
  guard (!readArguments || args.length == arguments)
  let mut actualTypes := none
  if readArguments then
    if let some raw := field row "argumentTypes" then
      let types ← items raw
      guard (types.length == args.length)
      for (t, arg) in types.zip args do
        match ← items arg with
        | [.str "literal", declared, _] | [.str "cast", declared, _] =>
          guard (t == declared)
        | _ => pure ()
      let kinds ← types.mapM fun t => do
        if let some (.scalar k) := shape t then return k
        let [.str "type", .str name] ← items t | none
        return Kind.ref name
      actualTypes := some kinds
  return ⟨name, className, refs, rank, args, actualTypes⟩

private def bindKnown (rows : List (InstanceRow × Nat)) :
    List (String × String) → List String → Option (List (String × Nat))
  | [], [] => some []
  | (member, expected) :: rest, target :: bindings =>
    match rows.find? (fun entry => entry.1.name == target && entry.1.className == expected) with
    | none => none
    | some (_, index) => (bindKnown rows rest bindings).map (fun known => (member, index) :: known)
  | _, _ => none

-- The template assigns known slots by instance name, in binding order.
private def nativeKnownIds (rows : List (InstanceRow × Nat)) (bindings : List String) :
    Option (List Nat) :=
  bindings.mapM fun target => (rows.find? (fun row => row.1.name == target)).map Prod.snd

private theorem native_find_of_typed {rows : List (InstanceRow × Nat)}
    {target expected : String} {entry : InstanceRow × Nat}
    (unique : ∀ a ∈ rows, ∀ b ∈ rows, a.1.name = b.1.name → a = b)
    (typed : rows.find? (fun row => row.1.name == target && row.1.className == expected) =
      some entry) :
    rows.find? (fun row => row.1.name == target) = some entry := by
  have test := List.find?_some typed
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  have named : entry.1.name = target := test.1
  have member := List.mem_of_find?_eq_some typed
  have found : ∃ hit, rows.find? (fun row => row.1.name == target) = some hit := by
    cases run : rows.find? (fun row => row.1.name == target) with
    | some hit => exact ⟨hit, rfl⟩
    | none =>
      have absent := List.find?_eq_none.mp run entry member
      simp [named] at absent
  obtain ⟨hit, hitRun⟩ := found
  have hitTest : (hit.1.name == target) = true := List.find?_some (p := fun row : InstanceRow × Nat => row.1.name == target) (a := hit) hitRun
  have hitName : hit.1.name = target := beq_iff_eq.mp hitTest
  rw [unique hit (List.mem_of_find?_eq_some hitRun) entry member (hitName.trans named.symm)] at hitRun
  exact hitRun

/-- Name-only lookup in generated slots agrees with typed AST resolution whenever
    the latter succeeds and instance names identify unique rows. -/
private theorem native_known_ids_exact (rows : List (InstanceRow × Nat))
    (unique : ∀ a ∈ rows, ∀ b ∈ rows, a.1.name = b.1.name → a = b)
    {decls : List (String × String)} {bindings : List String} {known : List (String × Nat)}
    (typed : bindKnown rows decls bindings = some known) :
    nativeKnownIds rows bindings = some (known.map Prod.snd) := by
  induction decls generalizing bindings known with
  | nil =>
    cases bindings <;> simp [bindKnown] at typed
    subst known
    rfl
  | cons decl rest ih =>
    obtain ⟨member, expected⟩ := decl
    cases bindings with
    | nil => simp [bindKnown] at typed
    | cons target targets =>
      cases resolved : rows.find? (fun row => row.1.name == target && row.1.className == expected) with
      | none => simp [bindKnown, resolved] at typed
      | some entry =>
        obtain ⟨row, id⟩ := entry
        cases tail : bindKnown rows rest targets with
        | none => simp [bindKnown, resolved, tail] at typed
        | some values =>
          simp [bindKnown, resolved, tail] at typed
          subst known
          have head := native_find_of_typed unique resolved
          have suffix := ih tail
          unfold nativeKnownIds at suffix ⊢
          simp [List.mapM_cons, head, suffix]

private def mainStore (rows : List (InstanceRow × Nat)) : Store :=
  rows.map fun (r,id) => (⟨"local-variable",r.name⟩,.scalar (.ref r.className),.actor id)

private theorem main_read_of_typed {rows : List (InstanceRow × Nat)}
    {target expected : String} {entry : InstanceRow × Nat}
    (unique : ∀ a ∈ rows, ∀ b ∈ rows, a.1.name = b.1.name → a = b)
    (typed : rows.find? (fun row => row.1.name == target && row.1.className == expected) =
      some entry) :
    read (mainStore rows) ⟨"local-variable", target⟩ =
      .ok (.scalar (.ref expected), .actor entry.2) := by
  have found := native_find_of_typed unique typed
  have test := List.find?_some typed
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  unfold read mainStore
  rw [List.find?_map]
  have pred : ((fun row : Variable × Shape × Value =>
        row.1 == (⟨"local-variable",target⟩ : Variable)) ∘
      (fun r : InstanceRow × Nat =>
        ((⟨"local-variable",r.1.name⟩ : Variable), Shape.scalar (.ref r.1.className), Value.actor r.2))) =
      (fun row => row.1.name == target) := by
    funext row
    change (true && (row.1.name == target)) = _
    simp
  rw [pred, found]
  simp [requireValue, test.2]

#print axioms main_read_of_typed

private def instantiate (classes : List ClassProgram) (rows : List (InstanceRow × Nat))
    (row : InstanceRow) : Option InstanceProgram :=
  match classes.find? (fun entry => entry.name == row.className) with
  | none => none
  | some cls => (bindKnown rows cls.references row.bindings).map (fun known => ⟨cls, known, row.priority, row.arguments, row.actualTypes, mainStore rows⟩)

private def nativeBindingTable (directory : List (InstanceRow × Nat))
    (rows : List InstanceRow) (start : Nat := 0) : Option (List (List Nat)) :=
  (rows.zipIdx start).mapM fun (row, id) =>
    (nativeKnownIds directory row.bindings).map (id :: ·)

private def referenceBindingTable (actors : List InstanceProgram) (start : Nat := 0) :
    List (List Nat) :=
  (actors.zipIdx start).map fun (actor, id) => id :: actor.known.map Prod.snd

private theorem native_instance_ids_exact
    {classes : List ClassProgram} {directory : List (InstanceRow × Nat)}
    (unique : ∀ a ∈ directory, ∀ b ∈ directory, a.1.name = b.1.name → a = b)
    {row : InstanceRow} {actor : InstanceProgram}
    (built : instantiate classes directory row = some actor) :
    nativeKnownIds directory row.bindings = some (actor.known.map Prod.snd) := by
  unfold instantiate at built
  split at built
  · contradiction
  · rename_i cls resolved
    cases checked : bindKnown directory cls.references row.bindings with
    | none => simp [checked] at built
    | some known =>
      simp [checked] at built
      subst actor
      exact native_known_ids_exact directory unique checked

/-- All rows emitted by the binding loop agree with the reference when typed
    instantiation succeeds and names in its instance directory are unique. -/
private theorem native_binding_table_exact
    {classes : List ClassProgram} {directory : List (InstanceRow × Nat)}
    (unique : ∀ a ∈ directory, ∀ b ∈ directory, a.1.name = b.1.name → a = b)
    (rows : List InstanceRow) (start : Nat) {actors : List InstanceProgram}
    (built : rows.mapM (instantiate classes directory) = some actors) :
    nativeBindingTable directory rows start = some (referenceBindingTable actors start) := by
  induction rows generalizing start actors with
  | nil =>
    simp at built
    subst actors
    rfl
  | cons row rest ih =>
    cases head : instantiate classes directory row with
    | none => simp [List.mapM_cons, head] at built
    | some actor =>
      cases tail : rest.mapM (instantiate classes directory) with
      | none => simp [List.mapM_cons, head, tail] at built
      | some others =>
        simp [List.mapM_cons, head, tail] at built
        subst actors
        have first := native_instance_ids_exact unique head
        have remaining := ih (start + 1) tail
        simp [nativeBindingTable, referenceBindingTable, List.zipIdx_cons, List.mapM_cons,
          first] at remaining ⊢
        rw [remaining]
        rfl

private def layoutFor (actors : List InstanceProgram) : List MailboxLayout :=
  actors.map (fun a => a.actorClass.layout)

private def saveActorFields (id : Nat) (machine : Machine) : Eval (List ActorState) :=
  match ops.load machine.world id with
  | none => .error none
  | some current =>
    let fields := machine.vars.filter (fun row => row.1.scope == "state-variable")
    .ok (ops.put machine.world id { current with fields := fields })

-- Constructor overload eligibility uses the original expression type,
-- before the evaluator erases byte and short to Value.word.
private def acceptsKind : Kind → Shape → Bool
  | .byte, .scalar .short | .byte, .scalar .word | .short, .scalar .word => true
  | k, ty => shapeEqual (.scalar k) ty

private def acceptsArgs : List Kind → List Parameter → Bool
  | [], [] => true
  | k::ks, (_,ty)::ps => acceptsKind k ty && acceptsArgs ks ps
  | _, _ => false

private theorem acceptsArgs_exact (ks : List Kind) (ps : List Parameter) :
    acceptsArgs ks ps = true ↔
      ks.length = ps.length ∧ ∀ pair ∈ ks.zip ps, acceptsKind pair.1 pair.2.2 = true := by
  induction ks generalizing ps with
  | nil => cases ps <;> simp [acceptsArgs]
  | cons k ks ih =>
    cases ps with
    | nil => simp [acceptsArgs]
    | cons p ps => cases p; simp [acceptsArgs, ih, and_left_comm]

-- Each actor starts from the world left by its predecessors. A failure
-- terminates only its own initialization path.
-- Do not infer overload precedence from declaration order. The value
-- representation erases numeric widths, so multiple matches must fail closed.
def selectUnique {α β : Type} (tryBind : α → Option β) (cs : List α) : Option (β × α) :=
  match cs.filterMap (fun c => (tryBind c).map (fun b => (b,c))) with
  | [hit] => some hit
  | _ => none

theorem selectUnique_exact {α β : Type} (tryBind : α → Option β) (cs : List α) (hit : β × α) :
    selectUnique tryBind cs = some hit ↔
      cs.filterMap (fun c => (tryBind c).map (fun b => (b,c))) = [hit] := by
  unfold selectUnique
  cases cs.filterMap (fun c => (tryBind c).map (fun b => (b,c))) with
  | nil => simp
  | cons a xs => cases xs <;> simp

theorem selected_binding {α β : Type} {tryBind : α → Option β} {cs : List α} {b : β} {c : α}
    (h : selectUnique tryBind cs = some (b,c)) : c ∈ cs ∧ tryBind c = some b := by
  have mem : (b,c) ∈ cs.filterMap (fun x => (tryBind x).map (fun y => (y,x))) := by
    rw [(selectUnique_exact _ _ _).mp h]
    simp
  obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp mem
  cases e : tryBind x with
  | none => simp [e] at eq
  | some y =>
    simp [e] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨hx,e⟩

#print axioms selected_binding

private def initializeActor (fuel : Nat) (layouts : List MailboxLayout)
    (actor : InstanceProgram) (id : Nat) (world : List ActorState) :
    List (Eval (List ActorState)) :=
  let c : Context := ⟨id, actor.known, layouts, false⟩
  let prepared := sequenceCommands actor.actorClass.setup c ⟨actorReferences c, world⟩
  let params : Eval (Store × (List Parameter × Command)) := do
    let arguments ← requireValue (actor.arguments.mapM (expr fuel))
    let values ← arguments.mapM (fun arg => arg actor.mainVars)
    let constructors := match actor.actualTypes with
      | none => actor.actorClass.constructors
      | some ks => actor.actorClass.constructors.filter (fun ctor => acceptsArgs ks ctor.1)
    let selected ← requireValue (selectUnique (fun ctor => bind ctor.1 values) constructors)
    for (_, ty, v) in selected.1 do
      let _ ← checkedStore c ty v
    return selected
  branchBind prepared fun m =>
    match params with
    | .error e => [.error e]
    | .ok (fields, _, construct) =>
      (construct c { m with vars := fields ++ m.vars }).map
        (fun result => result >>= saveActorFields id)

private def initialSteps (fuel : Nat) (actors : List InstanceProgram) :=
  actors.zipIdx.map fun (actor, id) => initializeActor fuel (layoutFor actors) actor id

private def emptyWorld (actors : List InstanceProgram) : List ActorState :=
  actors.map (fun _ => ⟨[], []⟩)

private def initializeWorld (fuel : Nat) (actors : List InstanceProgram) :=
  (initialSteps fuel actors).foldl branchBind [.ok (emptyWorld actors)]

include ops in
private theorem initial_worlds_exact (fuel : Nat) (actors : List InstanceProgram)
    (out : Eval (List ActorState)) :
    out ∈ initializeWorld fuel actors ↔
      branchReach (initialSteps fuel actors) (· ∈ [.ok (emptyWorld actors)]) out :=
  all_branches_exact _ _ _

/-- The interpreter schedules untimed messages and rejects worklist exhaustion. -/
private def programUsing (declare : Declare) (text : String) : Option Program := do
  let ast ← (Json.parse text).toOption
  let classes ← (← items (← field ast "classes")).mapM (classProgram declare text.length)
  let names := classes.map ClassProgram.name
  for cls in classes do
    for (parameters, _) in cls.constructors do
      for (_, ty) in parameters do
        if let .scalar (.ref name) := ty then
          if !names.contains name then none
    for handler in cls.handlers do
      for (_, ty) in handler.target.2.2 do
        if let .scalar (.ref name) := ty then
          if !names.contains name then none
  let rows ← (← items (← field ast "instances")).mapM (fun row => instanceRow row)
  if rows.isEmpty || !distinctNames (rows.map InstanceRow.name) ||
      !distinctNames (classes.map ClassProgram.name) then none else
    let actors ← rows.mapM (instantiate classes rows.zipIdx)
    return ⟨actors, initializeWorld text.length actors, classes.any (fun cls => cls.handlers.any HandlerRow.globalPriority)⟩

private def program := programUsing direct

/-- Execute the template's name-based binding loop on serialized main instances. -/
def generatedActorBindings (exported : String) : Option (List (List Nat)) := do
  let ast ← (Json.parse exported).toOption
  let rows ← (← items (← field ast "instances")).mapM (fun row => instanceRow row false)
  nativeBindingTable rows.zipIdx rows

/-- Resolve references before executing constructors or handlers. -/
def expectedActorBindings (exported : String) : Option (List (List Nat)) := do
  let ast ← (Json.parse exported).toOption
  let classes ← (← items (← field ast "classes")).mapM fun cls => do
    let name : String ← attr cls "actor"
    return (name, ← collectReferences cls)
  let rows ← (← items (← field ast "instances")).mapM (fun row => instanceRow row false)
  if !distinctNames (rows.map InstanceRow.name) || !distinctNames (classes.map Prod.fst) then
    none
  else
    let indexed := rows.zipIdx
    indexed.mapM fun (row, id) => do
      let (_, declarations) ← classes.find? (fun cls => cls.1 == row.className)
      let known ← bindKnown indexed declarations row.bindings
      return id :: known.map Prod.snd

def checkActorBindings (exported : String) (nativeRows : List (List Nat)) : Bool :=
  expectedActorBindings exported == some nativeRows

theorem checked_actor_bindings {exported : String} {nativeRows : List (List Nat)}
    (accepted : checkActorBindings exported nativeRows = true) :
    expectedActorBindings exported = some nativeRows :=
  beq_iff_eq.mp accepted

private structure AuditRow where
  widths : List (Nat × Nat)
  frames : List Frame
  outcomes : List (Nat × Outcome Nat)

private abbrev World := List ActorState

private def frame (actor width : Nat) (message : Message) : Option Frame := do
  let bytes ← payload width message.encoded
  return ⟨⟨0, actor, message.tag, 0, 2147483647⟩, message.sender, bytes.map UInt8.ofNat⟩

-- Only a dispatched message supplies sender. It is not a persistent field.
private def handlerStore (senderClass : String) (message : Message) (vars : Store) : Store :=
  (⟨"reserved-word", "sender"⟩, .scalar (.ref senderClass), .actor message.sender) :: vars

private theorem sender_lookup (senderClass : String) (message : Message) (vars : Store) :
    read (handlerStore senderClass message vars) ⟨"reserved-word", "sender"⟩ =
      .ok (.scalar (.ref senderClass), .actor message.sender) := by rfl

private def dispatch (p : Program) (world : World) (id slot : Nat)
    (message : Message) : Eval (List (Eval World)) := do
  let actor ← requireValue p.actors[id]?
  let state ← requireValue (ops.load world id)
  let handler ← requireValue (actor.actorClass.handlers.find? (fun row => row.target.2.1 == message.tag))
  let params ← requireValue (bind handler.target.2.2 message.args)
  let remaining := ops.put world id { state with queue := ops.dequeue state.queue slot }
  let context : Context := ⟨id, actor.known, layoutFor p.actors, true⟩
  let sender ← requireValue context.layouts[message.sender]?
  let results := handler.body context ⟨handlerStore sender.className message (params ++ state.fields ++ actorReferences context), remaining⟩
  return results.map (fun result => result >>= saveActorFields id)

private structure Search where
  worlds : List World
  actions : List Frame
  rows : List AuditRow

private def register (entries : List World) (entry : World) : List World × Nat :=
  match entries.findIdx? (fun world => List.isEqv world entry actorStateEqual) with
  | some id => (entries, id)
  | none => (entries ++ [entry], entries.length)

private def registerFrame (entries : List Frame) (entry : Frame) : List Frame × Nat :=
  match entries.findIdx? (fun frame => decide (frame = entry)) with
  | some id => (entries, id + 1)
  | none => (entries ++ [entry], entries.length + 1)

private def expandActor (p : Program) (world : World) (id : Nat) (mailbox : List Message)
    (search : Search) (row : AuditRow) : Option (Search × AuditRow) := do
  let actor ← p.actors[id]?
  mailbox.zipIdx.foldlM (fun (current, row) (message, slot) => do
    let raw ← frame id actor.actorClass.layout.payloadWidth message
    let (actions, label) := registerFrame current.actions raw
    let .ok results := dispatch p world id slot message | none
    if results.isEmpty then none
    let item := { raw with slot := { raw.slot with label := label } }
    let initial := ({ current with actions := actions }, { row with frames := row.frames ++ [item], widths := row.widths ++ [(label, results.length)] })
    results.foldlM (fun (acc, audit) result => do
      let (worlds, outcome) ← match result with
        | .error none => none
        | .error (some reason) => some (acc.worlds, Outcome.fault reason)
        | .ok successor =>
          let (worlds, target) := register acc.worlds successor
          some (worlds, Outcome.advance target)
      return ({ acc with worlds := worlds },
        { audit with outcomes := audit.outcomes ++ [(label, outcome)] })) initial)
    (search, row)

private def readyQueues (p : Program) (world : World) : List (Nat × Int × List Message) :=
  (world.zip p.actors).zipIdx.filterMap fun ((state, actor), id) =>
    match state.queue with
    | [] => none
    | head :: tail =>
      let rank := if p.globalPriority then head.priority else actor.priority
      some (id, rank, head :: tail.takeWhile (fun msg => msg.priority == head.priority))

/-- The same selection rule applies to priorities taken from actor
    instances or from the head message of each nonempty queue. -/
def strongest (rank : α → Int) (ready : List α) : List α :=
  let best := AriaSchedulingPriorityGate.bestPriority (ready.map rank)
  ready.filter (fun entry => rank entry == best)

theorem strongest_exact (rank : α → Int) (ready : List α)
    (fits : ∀ a ∈ ready, rank a ≤ 2147483647) (entry : α) :
    entry ∈ strongest rank ready ↔ entry ∈ ready ∧ ∀ other ∈ ready, rank entry ≤ rank other := by
  simp only [strongest, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨listed, atBest⟩
    exact ⟨listed, fun other competing =>
      atBest ▸ AriaSchedulingPriorityGate.best_le_member (List.mem_map.mpr ⟨other, competing, rfl⟩)⟩
  · rintro ⟨listed, least⟩
    have low (table : List Int) (all : ∀ n ∈ table, rank entry ≤ n) :
        rank entry ≤ AriaSchedulingPriorityGate.bestPriority table := by
      induction table with
      | nil => exact fits entry listed
      | cons n rest ih =>
        have head := all n (by simp)
        have tail := ih (fun q member => all q (by simp [member]))
        simp only [AriaSchedulingPriorityGate.bestPriority]
        omega
    have upper := AriaSchedulingPriorityGate.best_le_member
      (List.mem_map.mpr ⟨entry, listed, rfl⟩ : rank entry ∈ ready.map rank)
    exact ⟨listed, Int.le_antisymm (low _ (by
      intro n member
      obtain ⟨other, competing, rfl⟩ := List.mem_map.mp member
      exact least other competing)) upper⟩

private def expandWorld (p : Program) (world : World) (search : Search) : Option Search := do
  let queues := strongest (fun (entry : Nat × Int × List Message) => entry.2.1) (readyQueues p world)
  let (next, row) ← queues.foldlM (fun (current, row) (id, _, mailbox) =>
    expandActor p world id mailbox current row) (search, ⟨[], [], []⟩)
  let completed := if row.frames.isEmpty then ⟨[], [], [(0, .fault .deadlock)]⟩ else row
  return { next with rows := next.rows ++ [completed] }

private def finishSearch (search : Search) : Option Search :=
  if search.rows.length == search.worlds.length then some search else none

private def explore (p : Program) : Nat → Search → Option Search
  | 0, search => finishSearch search
  | fuel + 1, search => do
    match search.worlds[search.rows.length]? with
    | none => finishSearch search
    | some world => explore p fuel (← expandWorld p world search)

private theorem finishedSearch_is_complete
    (accepted : finishSearch search = some result) :
    result.rows.length = result.worlds.length := by
  unfold finishSearch at accepted
  split at accepted
  · rename_i complete
    cases accepted
    exact beq_iff_eq.mp complete
  · contradiction

include ops in
private theorem exploration_rows_cover_worlds (fuel : Nat)
    (accepted : explore p fuel search = some result) :
    result.rows.length = result.worlds.length := by
  induction fuel generalizing search with
  | zero => exact finishedSearch_is_complete accepted
  | succ fuel ih =>
    cases found : search.worlds[search.rows.length]? with
    | none => exact finishedSearch_is_complete (by simpa only [explore, found] using accepted)
    | some world =>
      cases expanded : expandWorld p world search with
      | none => simp [explore, found, expanded] at accepted
      | some next => exact ih (by simpa only [explore, found, expanded, Option.bind_some] using accepted)

-- The virtual root exists only for multiple initial outcomes. It is not
-- a scheduled message. Reserve label zero and offset all live IDs by one.
private def shiftInitial : Outcome Nat → Outcome Nat
  | .advance n => .advance (n + 1)
  | .fault e => .fault e

private def seedWorlds : List (Eval World) → List World →
    Option (List World × List (Nat × Outcome Nat))
  | [], worlds => some (worlds, [])
  | .error none :: _, _ => none
  | .error (some reason) :: rest, worlds => do
    let (final, edges) ← seedWorlds rest worlds
    return (final, (0, .fault reason) :: edges)
  | .ok world :: rest, worlds => do
    let (updated, id) := register worlds world
    let (final, edges) ← seedWorlds rest updated
    return (final, (0, .advance (id + 1)) :: edges)

-- Keep one edge per branch even when equal worlds share a search node.
-- Compare the entire ordered list of fault observations, not just its size.
private theorem seed_exact (branches : List (Eval World)) (worlds final : List World)
    (edges : List (Nat × Outcome Nat)) (ok : seedWorlds branches worlds = some (final, edges)) :
    edges.map (fun entry => match entry.2 with
      | .advance _ => none
      | .fault e => some e) =
    branches.map (fun x => match x with
      | .ok _ => none
      | .error e => e) := by
  induction branches generalizing worlds edges with
  | nil =>
    simp [seedWorlds] at ok
    simp [← ok.2]
  | cons head rest ih =>
    cases head with
    | error e =>
      cases e with
      | none => simp [seedWorlds] at ok
      | some reason =>
        cases h : seedWorlds rest worlds with
        | none => simp [seedWorlds, h] at ok
        | some pair =>
          obtain ⟨ws, es⟩ := pair
          simp [seedWorlds, h] at ok
          obtain ⟨rfl, rfl⟩ := ok
          exact congrArg (List.cons (some reason)) (ih worlds es h)
    | ok w =>
      cases h : seedWorlds rest (register worlds w).1 with
      | none => simp [seedWorlds, h] at ok
      | some pair =>
        obtain ⟨ws, es⟩ := pair
        simp [seedWorlds, h] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact congrArg (List.cons none) (ih _ es h)

/-- Branch boundaries come from dispatch, independently of native logs. -/
private def widthsFrom (compile : String → Option Program) (exported : String) (fuel : Nat) : Option (Nat → Nat → List Nat) := do
  let p ← compile exported
  let rows ← match p.initial with
    | [] | [.error none] => none
    | [.error (some _)] => some []
    | [.ok init] => do
      let result ← explore p fuel ⟨[init], [], []⟩
      some (result.rows.map AuditRow.widths)
    | branches => do
      let (seeds, _) ← seedWorlds branches []
      let result ← explore p fuel ⟨seeds, [], []⟩
      some ([] :: result.rows.map AuditRow.widths)
  return fun id act => (((rows[id]?).getD []).filter fun pair => pair.1 == act).map Prod.snd

private def modelFrom (compile : String → Option Program) (exported : String) (fuel : Nat) :
    Option (List Nat × (Nat → List Frame) × Expansion Nat) := do
  let p ← compile exported
  match p.initial with
  | [] | [.error none] => none
  | [.error (some reason)] =>
    return ([0], fun _ => [], fun s => if s == 0 then [(0, .fault reason)] else [])
  | [.ok initial] =>
    let result ← explore p fuel ⟨[initial], [], []⟩
    return (List.range result.rows.length,
      fun s => (result.rows[s]?.map AuditRow.frames).getD [],
      fun s => (result.rows[s]?.map AuditRow.outcomes).getD [])
  | branches =>
    let (seeds, edges) ← seedWorlds branches []
    let result ← explore p fuel ⟨seeds, [], []⟩
    let frames := [] :: result.rows.map AuditRow.frames
    let expansion := edges :: result.rows.map (fun row =>
      row.outcomes.map (fun (a, out) => (a, shiftInitial out)))
    return (List.range expansion.length, fun s => frames[s]?.getD [],
      fun s => expansion[s]?.getD [])

def modelWith := modelFrom program
def widthsWith := widthsFrom program

-- Both functions use the complete recursive statement interpreter. A
-- malformed initializer listing leads to a failed evaluation at the site.
def stagedModel (code : String) (render : Rendering) :=
  modelFrom (programUsing (lowered code render))
def stagedWidths (code : String) (render : Rendering) :=
  widthsFrom (programUsing (lowered code render))

end Implementations

local instance referenceOps : AriaJournalPrimitives.Ops := AriaJournalPrimitives.reference

def model := @modelWith AriaJournalPrimitives.reference
def branchWidths := @widthsWith AriaJournalPrimitives.reference


-- The two projections traverse the same program, initialization and
-- exploration, including the virtual root and constructor failures.
theorem widths_total {ast : String} {fuel : Nat} {result}
    (built : model ast fuel = some result) :
    (branchWidths ast fuel).isSome = true := by
  unfold model modelWith modelFrom at built
  unfold branchWidths widthsWith widthsFrom
  cases parsed : program ast with
  | none => simp [parsed] at built
  | some p =>
    simp only [parsed, Bind.bind, Option.bind] at built ⊢
    split at built
    · contradiction
    · contradiction
    · rename_i reason h
      simp [h]
    · rename_i init h
      cases done : explore p fuel ⟨[init], [], []⟩ with
      | none => simp [done] at built
      | some result => simp [h, done]
    · rename_i first second third fourth
      cases seeded : seedWorlds p.initial [] with
      | none => simp [seeded] at built
      | some pair =>
        obtain ⟨seeds, edges⟩ := pair
        cases done : explore p fuel ⟨seeds, [], []⟩ with
        | none => simp [seeded, done] at built
        | some result =>
          split
          all_goals first | contradiction | simp_all [seeded,done]
          all_goals subst_vars; simp [done]

#print axioms widths_total

/-- All decoded handlers, including unreachable ones, retain the exact
    ordered result list at every input machine under primitive substitution.
    This statement is about the AST semantics, not the native compiler. -/
theorem handler_primitives_exact (fuel : Nat) (node : Json) (c : Context) (m : Machine) :
    (@handlerRow AriaJournalPrimitives.cpp (@direct AriaJournalPrimitives.cpp) fuel node).map (fun h => h.body c m) =
    (@handlerRow AriaJournalPrimitives.reference (@direct AriaJournalPrimitives.reference) fuel node).map (fun h => h.body c m) := by
  rw [AriaJournalPrimitives.primitives_exact]

theorem cpp_model_exact (exported : String) (fuel : Nat) :
    @modelWith AriaJournalPrimitives.cpp exported fuel = model exported fuel ∧
    @widthsWith AriaJournalPrimitives.cpp exported fuel = branchWidths exported fuel := by
  rw [AriaJournalPrimitives.primitives_exact]
  exact ⟨rfl,rfl⟩

-- Equality includes constructor branches, dispatch order, faults and
-- ordered branch boundaries, for every fuel, even on failed decodes.
theorem staged_program_exact {code : String}
    (pin : code = AriaInitializer.listing AriaInitializer.method) (render : Rendering) :
    @stagedModel AriaJournalPrimitives.cpp code render = model ∧
    @stagedWidths AriaJournalPrimitives.cpp code render = branchWidths := by
  rw [AriaJournalPrimitives.primitives_exact]
  unfold stagedModel stagedWidths
  rw [lower_exact pin]
  exact ⟨rfl,rfl⟩

#print axioms staged_program_exact
#print axioms handler_primitives_exact
#print axioms cpp_model_exact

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

/-- The runtime binding table and transition trace must both agree with
    the same exported program to certify its fault observations. -/
def checkNativeRun (exported : String) (bindings : List (List Nat)) (fuel : Nat)
    (states : List Nat) (emitted : Nat → List Frame) (full online : List Edge)
    (observe : Nat → Nat) (seen : List Nat) (rows : List Row) : Bool :=
  checkActorBindings exported bindings &&
    checkOnline exported fuel states emitted full online observe seen rows

/-- The execution interpreter must be able to construct an initial world
    before any native transcript for this export can be certified. -/
def executionSupported (exported : String) : Bool :=
  (program exported).isSome

theorem unsupported_execution_rejects_native_run
    (unsupported : executionSupported exported = false) :
    checkNativeRun exported bindings fuel states emitted full online observe seen rows = false := by
  cases parsed : program exported with
  | none => simp [checkNativeRun, checkOnline, model, modelWith, modelFrom, parsed]
  | some _ => simp [executionSupported, parsed] at unsupported

theorem checked_native_run_preserves_faults
    (accepted : checkNativeRun exported bindings fuel states emitted
      full online observe seen rows = true) :
    expectedActorBindings exported = some bindings ∧
    ∃ expected reference, model exported fuel = some (states, expected, reference) ∧
      full = edgesOf states reference ∧
      (∀ s ∈ states, ∀ i : Nat, (emitted s)[i]? = (expected s)[i]?) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step online)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows,
        AriaJournalFaultAwareAudit.CommitValid full online observe
          (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row) := by
  simp only [checkNativeRun, Bool.and_eq_true] at accepted
  exact ⟨checked_actor_bindings accepted.1, checked_array_send_faults accepted.2⟩

/-- A selected action may have multiple targets. Every one is retained,
    including fault targets, by any accepted online transcript. -/
theorem selected_branches_preserved
    (accepted : checkOnline exported fuel states emitted
      full online observe seen rows = true)
    (row : Row) (recorded : row ∈ rows) {action target : Nat}
    (selected : action ∈ row.chosen) (branch : step full row.source action target) :
    step online row.source action target := by
  obtain ⟨_, _, _, _, _, _, valid⟩ := checked_array_send_faults accepted
  exact ((valid row recorded).2.2 selected branch).1

private theorem closed_full_audit (start : 0 ∈ states)
    (closed : ∀ e ∈ edgesOf states reference, e.2.2 ∈ auditVertices states)
    (observe : Nat → Nat) : checkAudit 0 states reference (edgesOf states reference)
      (edgesOf states reference) (fun _ => 0) observe (fun _ => .full) 0 = true := by
  have sources : ∀ e ∈ edgesOf states reference, e.1 ∈ auditVertices states := by
    intro e he
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp he
    obtain ⟨⟨a, result⟩, _, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _ (List.mem_map_of_mem hs)
  have valid : checkAudit 0 states reference (edgesOf states reference)
      (edgesOf states reference) (fun _ => 0) observe (fun _ => .full) 0 = true := by
    simp [checkAudit, check, checkDecision, start, closed, sources, outgoing]
    exact ⟨fun a b c h => closed (a,b,c) h, fun a b c h => sources (a,b,c) h,
      fun _ _ _ _ _ h => .inr h⟩
  exact valid

/-- Acceptance for the exact full graph of any completed, closed exploration.
    This does not assume that an arbitrary proposed reduction is safe. -/
theorem full_certificate_accepted
    (built : model exported fuel = some (states, frames, reference))
    (start : 0 ∈ states)
    (closed : ∀ e ∈ edgesOf states reference, e.2.2 ∈ auditVertices states)
    (observe : Nat → Nat) (seen : List Nat) :
    checkOnline exported fuel states frames (edgesOf states reference)
      (edgesOf states reference) observe seen [] = true := by
  have valid := closed_full_audit start closed observe
  have ok : AriaJournalTranscriptProducer.checkOnline 0 states reference
      (edgesOf states reference) (edgesOf states reference) observe seen [] = true := by
    obtain ⟨pub, h, alt⟩ := AriaJournalTranscriptProducer.certify_returns_checked_result
      (online := edgesOf states reference) (seen := seen) (rows := []) valid
    unfold AriaJournalTranscriptProducer.checkOnline
    rw [h, alt.elim id id]
    simp
  simp [checkOnline, built, checkFrames, ok]
open AriaJournalTranscriptProducer in
theorem closed_graph_publication
    (start : 0 ∈ states)
    (closed : ∀ e ∈ edgesOf states reference, e.2.2 ∈ auditVertices states)
    (online : List Edge) (observe : Nat → Nat) (seen : List Nat) (rows : List Row) :
    ∃ pub, certify 0 states reference (edgesOf states reference) online observe seen rows = some pub ∧
      (pub = ⟨online, rows⟩ ∨ pub = ⟨edgesOf states reference, []⟩) ∧
      (∀ reason : Failure,
        AriaCond.Path (AriaPorSafety.Erase (graph reference)) (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step pub.edges)) (live 0) (fault reason)) ∧
      (∀ row ∈ pub.commits, AriaJournalFaultAwareAudit.CommitValid
        (edgesOf states reference) pub.edges observe
        (proposal states (edgesOf states reference) online seen rows).rank row) := by
  have valid := closed_full_audit start closed observe
  obtain ⟨pub, h, alt⟩ := certify_returns_checked_result
    (online := online) (seen := seen) (rows := rows) valid
  exact ⟨pub, h, alt, certified_faults_and_commits h⟩

open AriaJournalTranscriptProducer (completeFrontier completed_frontier_keeps_commit_edges)

/-- A bad full trace cannot be repaired. For a sound full trace only unexpanded,
    uncommitted frontier sources may be completed. Reject unsafe reductions by
    publishing the audited full graph without any reduction decisions. -/
def publishRun (exported : String) (fuel : Nat) (states : List Nat)
    (emitted : Nat → List Frame) (full raw : List Edge) (observe : Nat → Nat)
    (seen : List Nat) (rows : List Row) (frontier : List Nat) :
    Option (List Edge × List Row) :=
  if checkOnline exported fuel states emitted full full observe seen [] then
    match completeFrontier full raw rows frontier with
    | none => some (full, [])
    | some edges =>
      if checkOnline exported fuel states emitted full edges observe seen rows then
        some (edges, rows)
      else some (full, [])
  else none

theorem publication_total
    (built : model exported fuel = some (states, frames, reference))
    (start : 0 ∈ states)
    (closed : ∀ e ∈ edgesOf states reference, e.2.2 ∈ auditVertices states)
    (raw : List Edge) (observe : Nat → Nat) (seen : List Nat) (rows : List Row)
    (frontier : List Nat) :
    ∃ result, publishRun exported fuel states frames (edgesOf states reference)
      raw observe seen rows frontier = some result := by
  unfold publishRun
  rw [if_pos (full_certificate_accepted built start closed observe seen)]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

theorem publication_sound
    (published : publishRun exported fuel states emitted full raw observe seen rows frontier =
      some (edges, commits)) :
    ∃ expected reference, model exported fuel = some (states, expected, reference) ∧
      full = edgesOf states reference ∧ 0 ∈ states ∧
      (∀ e ∈ full, e.2.2 ∈ auditVertices states) ∧
      (∀ s ∈ states, ∀ i : Nat, (emitted s)[i]? = (expected s)[i]?) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step edges)) (live 0) (fault reason)) ∧
      (∀ row ∈ commits,
        edges.filter (fun e => e.1 == row.source) = raw.filter (fun e => e.1 == row.source) ∧
        AriaJournalFaultAwareAudit.CommitValid full edges observe
          (AriaJournalTranscriptProducer.proposal states full edges seen commits).rank row) := by
  have certified : checkOnline exported fuel states emitted full edges observe seen commits = true ∧
      ∀ row ∈ commits, edges.filter (fun e => e.1 == row.source) =
        raw.filter (fun e => e.1 == row.source) := by
    unfold publishRun at published
    split at published
    · rename_i base
      cases h : completeFrontier full raw rows frontier with
      | none =>
        simp [h] at published
        obtain ⟨rfl,rfl⟩ := published
        exact ⟨base, by simp⟩
      | some completed =>
        simp only [h] at published
        split at published
        · rename_i verified
          cases published
          exact ⟨verified, fun _ mem => completed_frontier_keeps_commit_edges h mem⟩
        · cases published
          exact ⟨base, by simp⟩
    · contradiction
  obtain ⟨expected, reference, built, eq, frames, faults, valid⟩ :=
    checked_array_send_faults certified.1
  have accepted := certified.1
  simp only [checkOnline, built, Bool.and_eq_true] at accepted
  have pub := accepted.2
  unfold AriaJournalTranscriptProducer.checkOnline AriaJournalTranscriptProducer.certify
    AriaJournalFaultAwareAudit.publish at pub
  split at pub
  · rename_i fullOK
    simp only [checkAudit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at fullOK
    exact ⟨expected, reference, built, eq, fullOK.1.1.1.1, fullOK.1.1.2, frames, faults,
      fun row mem => ⟨certified.2 row mem, valid row mem⟩⟩
  · contradiction

#print axioms publication_total
#print axioms publication_sound
#print axioms full_certificate_accepted
#print axioms closed_graph_publication
#print axioms seed_exact
#print axioms initial_worlds_exact
#print axioms all_branches_exact
#print axioms selected_branches_preserved
#print axioms checked_array_send_faults


private def bounded (n : Nat) (r : AuditRow) :=
  ∀ a t, (a, Outcome.advance t) ∈ r.outcomes → t < n

section Bounds
variable {lower : Nat}
private def safe (lower : Nat) (s : Search) :=
  lower ≤ s.worlds.length ∧ ∀ r ∈ s.rows, bounded s.worlds.length r

private def pendingSafe (lower : Nat) (pair : Search × AuditRow) :=
  safe lower pair.1 ∧ bounded pair.1.worlds.length pair.2

private theorem fold_safe {A B : Type} (inv : A → Prop) {f : A → B → Option A}
    {xs : List B} {x y : A} (h : xs.foldlM f x = some y) (hx : inv x)
    (stepOK : ∀ a b z, inv a → f a b = some z → inv z) : inv y := by
  induction xs generalizing x with
  | nil => simp at h; exact h ▸ hx
  | cons b bs ih =>
    cases e : f x b with
    | none => simp [List.foldlM_cons, e] at h
    | some z => exact ih (by simpa [List.foldlM_cons, e] using h) (stepOK x b z hx e)

private theorem reg_bounds (ws : List World) (w : World) :
    ws.length ≤ (register ws w).1.length ∧ (register ws w).2 < (register ws w).1.length := by
  unfold register
  split
  · rename_i h
    exact ⟨(Nat.le_refl _), (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1⟩
  · simp

private theorem add_safe {s : Search} {r : AuditRow} (h : pendingSafe lower (s,r))
    (label : Nat) (ws : List World) (o : Outcome Nat)
    (grow : s.worlds.length ≤ ws.length)
    (fits : ∀ n, o = .advance n → n < ws.length) :
    pendingSafe lower ({s with worlds := ws}, {r with outcomes := r.outcomes ++ [(label,o)]}) := by
  refine ⟨⟨Nat.le_trans h.1.1 grow, fun row hr a t ht =>
    Nat.lt_of_lt_of_le (h.1.2 row hr a t ht) grow⟩, ?_⟩
  intro a t ht
  change (a, Outcome.advance t) ∈ r.outcomes ++ [(label,o)] at ht
  rcases List.mem_append.mp ht with old | new
  · exact Nat.lt_of_lt_of_le (h.2 a t old) grow
  · exact fits t (congrArg Prod.snd (List.mem_singleton.mp new)).symm

private theorem actor_safe {id : Nat} (h : expandActor p w id mailbox s r = some out)
    (hs : pendingSafe lower (s,r)) : pendingSafe lower out := by
  unfold expandActor at h
  cases ha : p.actors[id]? with
  | none => simp [ha] at h
  | some actor =>
    simp only [ha, Option.bind_some] at h
    apply fold_safe (pendingSafe lower) h hs
    rintro ⟨acc,row⟩ ⟨msg,slot⟩ z ok step
    cases hf : frame id actor.actorClass.layout.payloadWidth msg with
    | none => simp [hf] at step
    | some raw =>
      cases hd : dispatch p w id slot msg with
      | error => simp [hf, hd] at step
      | ok results =>
        simp only [hf, hd, Option.bind_some] at step
        split at step
        · contradiction
        apply fold_safe (pendingSafe lower) step ok
        rintro ⟨cur,audit⟩ branch dest valid done
        cases branch with
        | error reason =>
          cases reason with
          | none => simp at done
          | some e =>
            simp at done
            subst dest
            exact add_safe valid _ _ (.fault e) (Nat.le_refl _) (by simp)
        | ok successor =>
          simp at done
          subst dest
          obtain ⟨grow, fits⟩ := reg_bounds cur.worlds successor
          exact add_safe valid _ _ (.advance _) grow (by simpa using fits)

private theorem world_safe (h : expandWorld p w s = some out) (hs : safe lower s) : safe lower out := by
  unfold expandWorld at h
  dsimp only at h
  generalize he : (strongest (fun (entry : Nat × Int × List Message) => entry.2.1) (readyQueues p w)).foldlM (fun (cur, row) (i, _, mail) =>
    expandActor p w i mail cur row) (s, (⟨[], [], []⟩ : AuditRow)) = option at h
  cases option with
  | none => contradiction
  | some pair =>
    obtain ⟨next,row⟩ := pair
    have ok : pendingSafe lower (next,row) := by
      apply fold_safe (pendingSafe lower) he
      · exact ⟨hs, by simp [bounded]⟩
      · rintro ⟨cur,r⟩ ⟨i,_,mail⟩ z inv step
        exact actor_safe step inv
    cases h
    refine ⟨ok.1.1, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact ok.1.2 r old
    · rw [List.mem_singleton.mp new]
      split
      · simp [bounded]
      · exact ok.2

private theorem exploration_safe (fuel : Nat)
    (done : explore p fuel s = some result) (hs : safe lower s) : safe lower result := by
  have finish : ∀ x, finishSearch x = some result → safe lower x → safe lower result := by
    intro x h hx
    unfold finishSearch at h
    split at h
    · cases h; exact hx
    · contradiction
  induction fuel generalizing s with
  | zero => exact finish s done hs
  | succ n ih =>
    cases found : s.worlds[s.rows.length]? with
    | none => exact finish s (by simpa only [explore, found] using done) hs
    | some world =>
      cases expanded : expandWorld p world s with
      | none => simp [explore, found, expanded] at done
      | some next =>
        exact ih (by simpa only [explore, found, expanded, Option.bind_some] using done)
          (world_safe expanded hs)

end Bounds

private theorem fault_listed (states : List Nat) (e : Failure) :
    fault e ∈ auditVertices states := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨faultOffset e, List.mem_range.mpr (by cases e <;> decide), rfl⟩

private theorem listed_edges {states : List Nat} {ref : Expansion Nat}
    (targets : ∀ s ∈ states, ∀ a t, (a, Outcome.advance t) ∈ ref s → t ∈ states) :
    ∀ e ∈ edgesOf states ref, e.2.2 ∈ auditVertices states := by
  intro e he
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp he
  obtain ⟨⟨a, result⟩, hr, rfl⟩ := List.mem_map.mp h
  cases result with
  | fault reason => exact fault_listed states reason
  | advance t => exact List.mem_append_left _ (List.mem_map_of_mem (targets s hs a t hr))

private theorem single_closed (done : explore p fuel ⟨[initial], [], []⟩ = some result) :
    0 ∈ List.range result.rows.length ∧
    ∀ e ∈ edgesOf (List.range result.rows.length)
      (fun s => (result.rows[s]?.map AuditRow.outcomes).getD []),
      e.2.2 ∈ auditVertices (List.range result.rows.length) := by
  have valid := exploration_safe (lower := 1) fuel done ⟨by simp, by simp⟩
  have eq := exploration_rows_cover_worlds fuel done
  refine ⟨List.mem_range.mpr (eq.symm ▸ valid.1), listed_edges ?_⟩
  intro s hs a t ht
  cases found : result.rows[s]? with
  | none => simp [found] at ht
  | some row =>
    apply List.mem_range.mpr
    rw [eq]
    exact valid.2 row (List.mem_of_getElem? found) a t (by simpa [found] using ht)

private theorem seed_bounds (bs : List (Eval World)) (ws : List World)
    (h : seedWorlds bs ws = some (final, edges)) :
    ws.length ≤ final.length ∧ ∀ a t, (a, Outcome.advance t) ∈ edges → t ≤ final.length := by
  induction bs generalizing ws edges with
  | nil => simp [seedWorlds] at h; obtain ⟨rfl,rfl⟩ := h; simp
  | cons x rest ih =>
    cases x with
    | error err =>
      cases err with
      | none => simp [seedWorlds] at h
      | some e =>
        cases he : seedWorlds rest ws with
        | none => simp [seedWorlds, he] at h
        | some pair =>
          obtain ⟨v,es⟩ := pair
          simp [seedWorlds, he] at h
          obtain ⟨rfl,rfl⟩ := h
          simpa using ih ws he
    | ok w =>
      cases he : seedWorlds rest (register ws w).1 with
      | none => simp [seedWorlds, he] at h
      | some pair =>
        obtain ⟨v,es⟩ := pair
        simp [seedWorlds, he] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨grow, fits⟩ := reg_bounds ws w
        obtain ⟨more, old⟩ := ih _ he
        refine ⟨Nat.le_trans grow more, ?_⟩
        intro a t entry
        rcases List.mem_cons.mp entry with first | tail
        · cases first; exact Nat.le_trans fits more
        · exact old a t tail

-- The ledger of live identifiers is dense, including a virtual constructor
-- root or a terminal initialization failure. No trace assumptions are needed.
theorem model_ids_distinct
    (built : model exported fuel = some (states, frames, reference)) :
    states.Nodup := by
  unfold model modelWith modelFrom at built
  cases parsed : program exported with
  | none => simp [parsed] at built
  | some p =>
    simp only [parsed, Bind.bind, Option.bind] at built
    split at built
    · contradiction
    · contradiction
    · cases built; simp
    · rename_i initial _
      cases done : explore p fuel ⟨[initial], [], []⟩ with
      | none => simp [done] at built
      | some result =>
        simp only [done, Option.bind_some] at built
        cases built
        exact List.nodup_range
    · cases seeded : seedWorlds p.initial [] with
      | none => simp [seeded] at built
      | some pair =>
        obtain ⟨seeds, edges⟩ := pair
        cases done : explore p fuel ⟨seeds, [], []⟩ with
        | none => simp [seeded, done] at built
        | some result =>
          simp only [seeded, done, Option.bind_some] at built
          cases built
          exact List.nodup_range

#print axioms model_ids_distinct

theorem model_closed
    (built : model exported fuel = some (states, frames, reference)) :
    0 ∈ states ∧ ∀ e ∈ edgesOf states reference, e.2.2 ∈ auditVertices states := by
  unfold model modelWith modelFrom at built
  cases parsed : program exported with
  | none => simp [parsed] at built
  | some p =>
    simp only [parsed, Bind.bind, Option.bind] at built
    split at built
    · contradiction
    · contradiction
    · cases built
      refine ⟨by simp, listed_edges ?_⟩
      simp
    · rename_i initial _
      cases done : explore p fuel ⟨[initial], [], []⟩ with
      | none => simp [done] at built
      | some result =>
        simp only [done, Option.bind_some] at built
        cases built
        exact single_closed done
    · cases seeded : seedWorlds p.initial [] with
      | none => simp [seeded] at built
      | some pair =>
        obtain ⟨seeds, edges⟩ := pair
        cases done : explore p fuel ⟨seeds, [], []⟩ with
        | none => simp [seeded, done] at built
        | some result =>
          simp only [seeded, done, Option.bind_some] at built
          cases built
          have valid := exploration_safe (lower := seeds.length) fuel done ⟨by simp, by simp⟩
          have eq := exploration_rows_cover_worlds fuel done
          refine ⟨by simp, listed_edges ?_⟩
          intro s hs a t ht
          simp only [List.mem_range, List.length_cons, List.length_map, eq]
          cases s with
          | zero =>
            exact Nat.lt_succ_of_le (Nat.le_trans ((seed_bounds _ _ seeded).2 a t ht) valid.1)
          | succ n =>
            cases found : result.rows[n]? with
            | none => simp [found] at ht
            | some row =>
              simp [found] at ht
              obtain ⟨label, o, mem, same⟩ := ht
              cases o with
              | fault => simp [shiftInitial] at same
              | advance dest =>
                simp [shiftInitial] at same
                have lt := valid.2 row (List.mem_of_getElem? found) label dest mem
                omega

/-- Successful exploration alone suffices: no initial-membership, closure or
    certificate-acceptance hypothesis is needed for the reference graph. -/
theorem explored_publication
    (built : model exported fuel = some (states, frames, reference))
    (raw : List Edge) (observe : Nat → Nat) (seen : List Nat) (rows : List Row)
    (frontier : List Nat) :
    ∃ edges commits, publishRun exported fuel states frames (edgesOf states reference)
      raw observe seen rows frontier = some (edges, commits) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step edges)) (live 0) (fault reason)) ∧
      (∀ row ∈ commits,
        edges.filter (fun e => e.1 == row.source) = raw.filter (fun e => e.1 == row.source) ∧
        AriaJournalFaultAwareAudit.CommitValid (edgesOf states reference) edges observe
          (AriaJournalTranscriptProducer.proposal states (edgesOf states reference) edges seen commits).rank row) := by
  obtain ⟨start, closed⟩ := model_closed built
  obtain ⟨⟨edges, commits⟩, pub⟩ := publication_total built start closed raw observe seen rows frontier
  obtain ⟨expected, ref, same, _, _, _, _, faults, valid⟩ := publication_sound pub
  rw [built] at same
  cases same
  exact ⟨edges, commits, pub, faults, valid⟩

#print axioms model_closed
#print axioms explored_publication

/-- Check the submitted proposal itself, including runs with no reduction.
    The fallback publication function is never used to decide acceptance. -/
def strictRun (exported : String) (bindings : List (List Nat)) (fuel : Nat)
    (states : List Nat) (emitted : Nat → List Frame) (full raw : List Edge)
    (observe : Nat → Nat) (seen : List Nat) (rows : List Row) (frontier : List Nat) :
    Option (List Edge) := do
  let edges ← completeFrontier full raw rows frontier
  let (visited, expected, reference) ← model exported fuel
  if checkActorBindings exported bindings && states == visited &&
      checkFrames states expected emitted &&
      AriaJournalFaultAwareAudit.checkProposal 0 states reference full observe
        (AriaJournalTranscriptProducer.proposal states full edges seen rows)
    then some edges else none

/-- Request proof of an actual reduction, excluding exhaustive executions. -/
def strictReduction (exported : String) (bindings : List (List Nat)) (fuel : Nat)
    (states : List Nat) (emitted : Nat → List Frame) (full raw : List Edge)
    (observe : Nat → Nat) (seen : List Nat) (rows : List Row) (frontier : List Nat) :=
  if rows.isEmpty then none else
    strictRun exported bindings fuel states emitted full raw observe seen rows frontier

theorem strict_iff :
    strictRun exported bindings fuel states emitted full raw observe seen rows frontier = some edges ↔
    completeFrontier full raw rows frontier = some edges ∧
    expectedActorBindings exported = some bindings ∧
    ∃ expected reference, model exported fuel = some (states, expected, reference) ∧
      checkFrames states expected emitted = true ∧
      AriaJournalFaultAwareAudit.checkProposal 0 states reference full observe
        (AriaJournalTranscriptProducer.proposal states full edges seen rows) = true := by
  cases h : completeFrontier full raw rows frontier with
  | none => simp [strictRun, h]
  | some completed =>
    cases m : model exported fuel with
    | none => simp [strictRun, h, m]
    | some tuple =>
      obtain ⟨visited, expected, reference⟩ := tuple
      by_cases eq : completed = edges
      · subst completed
        by_cases hs : states = visited
        · subst visited
          simp [strictRun, h, m, checkActorBindings, and_assoc]
        · simp [strictRun, h, m, hs, Ne.symm hs]
      · simp [strictRun, h, m, eq]

private theorem proposal_exact
    (valid : AriaJournalFaultAwareAudit.checkProposal 0 states reference full observe
      (AriaJournalTranscriptProducer.proposal states full edges seen rows) = true) :
    AriaJournalTranscriptProducer.checkOnline 0 states reference full edges observe seen rows = true := by
  have audit := valid
  simp only [AriaJournalFaultAwareAudit.checkProposal, AriaJournalFaultAwareAudit.checkFaultPolicy,
    Bool.and_eq_true] at audit
  unfold AriaJournalTranscriptProducer.checkOnline AriaJournalTranscriptProducer.certify
    AriaJournalFaultAwareAudit.publish
  rw [if_pos audit.2.1.1, if_pos valid]
  exact beq_iff_eq.mpr rfl

theorem strict_sound
    (accepted : strictRun exported bindings fuel states emitted full raw observe seen rows
      frontier = some edges) :
    expectedActorBindings exported = some bindings ∧
    ∃ expected reference, model exported fuel = some (states, expected, reference) ∧
      full = edgesOf states reference ∧ 0 ∈ states ∧
      (∀ e ∈ full, e.2.2 ∈ auditVertices states) ∧
      AriaJournalFaultAwareAudit.checkProposal 0 states reference full observe
        (AriaJournalTranscriptProducer.proposal states full edges seen rows) = true ∧
      (∀ s ∈ states, ∀ i : Nat, (emitted s)[i]? = (expected s)[i]?) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step edges)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows,
        edges.filter (fun e => e.1 == row.source) = raw.filter (fun e => e.1 == row.source) ∧
        AriaJournalFaultAwareAudit.CommitValid full edges observe
          (AriaJournalTranscriptProducer.proposal states full edges seen rows).rank row) := by
  obtain ⟨completed, bindingsOK, expected, reference, built, frames, valid⟩ :=
    strict_iff.mp accepted
  have online : checkOnline exported fuel states emitted full edges observe seen rows = true := by
    simp [checkOnline, built, frames, proposal_exact valid]
  obtain ⟨_, _, same, eq, occurs, faults, commits⟩ := checked_array_send_faults online
  rw [built] at same
  cases same
  obtain ⟨start, closed⟩ := model_closed built
  exact ⟨bindingsOK, expected, reference, built, eq, start, eq.symm ▸ closed,
    valid, occurs, faults, fun row mem =>
    ⟨AriaJournalTranscriptProducer.completed_frontier_keeps_commit_edges completed mem,
     commits row mem⟩⟩

theorem strictReduction_iff :
    strictReduction exported bindings fuel states emitted full raw observe seen rows frontier =
      some edges ↔ rows ≠ [] ∧
        strictRun exported bindings fuel states emitted full raw observe seen rows frontier =
          some edges := by
  by_cases h : rows = [] <;> simp [strictReduction, h]

/-- On nonempty transcripts the direct verifier accepts exactly the same
    completed native runs as the original strict verifier. -/
theorem reduction_exact (nonempty : rows ≠ []) :
    strictReduction exported bindings fuel states emitted full raw observe seen rows frontier =
      some edges ↔ completeFrontier full raw rows frontier = some edges ∧
        checkNativeRun exported bindings fuel states emitted full edges observe seen rows = true := by
  rw [strictReduction_iff, strict_iff]
  constructor
  · rintro ⟨_, completed, bound, expected, reference, built, frames, proposalOK⟩
    refine ⟨completed, ?_⟩
    simp [checkNativeRun, checkActorBindings, bound, checkOnline, built, frames,
      proposal_exact proposalOK]
  · rintro ⟨completed, ok⟩
    obtain ⟨binding, expected, reference, built, _, _, _, _⟩ :=
      checked_native_run_preserves_faults ok
    simp only [checkNativeRun, checkOnline, built, Bool.and_eq_true] at ok
    have certified : AriaJournalTranscriptProducer.certify 0 states reference full edges
        observe seen rows = some ⟨edges, rows⟩ := by
      simpa only [AriaJournalTranscriptProducer.checkOnline, beq_iff_eq] using ok.2.2
    refine ⟨nonempty, completed, binding, expected, reference, built, ok.2.1.2, ?_⟩
    unfold AriaJournalTranscriptProducer.certify AriaJournalFaultAwareAudit.publish at certified
    split at certified
    · split at certified
      · assumption
      · cases certified
        contradiction
    · contradiction


#print axioms reduction_exact
#print axioms strict_sound
#print axioms strict_iff
/-- Preserve multiplicity for every retained action. BFS order may differ. -/
def requiredAttempts (full : List Edge) (seen : List Nat) (rows : List Row) :=
  full.filter fun (src, action, _) =>
    seen.contains src && match rows.find? (fun row => row.source == src) with
      | none => true
      | some row => row.chosen.contains action

/-- Raw online mode: no frontier completion and no fallback. -/
def branchAudit (exported : String) (bindings : List (List Nat)) (fuel : Nat)
    (states : List Nat) (emitted : Nat → List Frame) (full raw : List Edge)
    (observe : Nat → Nat) (seen : List Nat) (rows : List Row) : Bool :=
  decide (raw.Perm (requiredAttempts full seen rows)) &&
    (strictRun exported bindings fuel states emitted full raw observe seen rows [] == some raw)

theorem branchAudit_exact :
    branchAudit exported bindings fuel states emitted full raw observe seen rows = true ↔
    (∀ e : Edge, @List.count Edge instBEqOfDecidableEq e raw = @List.count Edge instBEqOfDecidableEq e (requiredAttempts full seen rows)) ∧
    strictRun exported bindings fuel states emitted full raw observe seen rows [] = some raw := by
  simp only [branchAudit, Bool.and_eq_true, decide_eq_true_eq, List.perm_iff_count, beq_iff_eq]

theorem branchAudit_sound
    (ok : branchAudit exported bindings fuel states emitted full raw observe seen rows = true) :
    ∃ expected reference, model exported fuel = some (states, expected, reference) ∧
      full = edgesOf states reference ∧
      (∀ e : Edge, @List.count Edge instBEqOfDecidableEq e raw =
        @List.count Edge instBEqOfDecidableEq e (requiredAttempts (edgesOf states reference) seen rows)) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step raw)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows, AriaJournalFaultAwareAudit.CommitValid full raw observe
        (AriaJournalTranscriptProducer.proposal states full raw seen rows).rank row) := by
  obtain ⟨counts, accepted⟩ := branchAudit_exact.mp ok
  obtain ⟨_, expected, reference, built, eq, _, _, _, _, faults, valid⟩ := strict_sound accepted
  exact ⟨expected, reference, built, eq, by rw [← eq]; exact counts, faults,
    fun row h => (valid row h).2⟩

#print axioms branchAudit_sound

end AriaJournalJavaArraySend
