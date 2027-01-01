import JournalProjection
namespace AriaTypeVM
open Lean AriaProjection

-- Instruction subset for HandlerAstAudit.projectType. Reject any unrecognized
-- descriptor, target, offset or instruction, including unreachable changes.
inductive Op where
  | load0 | nonnull | absent | zero | alloc | node | ret | test | scalar | cast | store1 | fresh | dup | init | store2 | load1 | dims | load2 | check | pop | consumer | each | array | two | prim | base | name | initName | put | one | simple
  deriving DecidableEq

def instruction : String → Option (Nat × Op)
  | "0: aload_0" => some (0, .load0)
  | "1: ifnonnull 15" => some (1, .nonnull)
  | "4: ldc_w # // String absent" => some (4, .absent)
  | "7: iconst_0" => some (7, .zero)
  | "8: anewarray # // class com/google/gson/JsonElement" => some (8, .alloc)
  | "11: invokestatic # // Method node:(Ljava/lang/String;[Lcom/google/gson/JsonElement;)Lcom/google/gson/JsonArray;" => some (11, .node)
  | "14: areturn" => some (14, .ret)
  | "15: aload_0" => some (15, .load0)
  | "16: instanceof # // class org/rebecalang/compiler/modelcompiler/corerebeca/objectmodel/ArrayType" => some (16, .test)
  | "19: ifeq 87" => some (19, .scalar)
  | "22: aload_0" => some (22, .load0)
  | "23: checkcast # // class org/rebecalang/compiler/modelcompiler/corerebeca/objectmodel/ArrayType" => some (23, .cast)
  | "26: astore_1" => some (26, .store1)
  | "27: new # // class com/google/gson/JsonArray" => some (27, .fresh)
  | "30: dup" => some (30, .dup)
  | "31: invokespecial # // Method com/google/gson/JsonArray.\"<init>\":()V" => some (31, .init)
  | "34: astore_2" => some (34, .store2)
  | "35: aload_1" => some (35, .load1)
  | "36: invokevirtual # // Method org/rebecalang/compiler/modelcompiler/corerebeca/objectmodel/ArrayType.getDimensions:()Ljava/util/List;" => some (36, .dims)
  | "39: aload_2" => some (39, .load2)
  | "40: dup" => some (40, .dup)
  | "41: invokestatic # // Method java/util/Objects.requireNonNull:(Ljava/lang/Object;)Ljava/lang/Object;" => some (41, .check)
  | "44: pop" => some (44, .pop)
  | "45: invokedynamic #, 0 // InvokeDynamic #:accept:(Lcom/google/gson/JsonArray;)Ljava/util/function/Consumer;" => some (45, .consumer)
  | "50: invokeinterface #, 2 // InterfaceMethod java/util/List.forEach:(Ljava/util/function/Consumer;)V" => some (50, .each)
  | "55: ldc_w # // String array" => some (55, .array)
  | "58: iconst_2" => some (58, .two)
  | "59: anewarray # // class com/google/gson/JsonElement" => some (59, .alloc)
  | "62: dup" => some (62, .dup)
  | "63: iconst_0" => some (63, .zero)
  | "64: new # // class com/google/gson/JsonPrimitive" => some (64, .prim)
  | "67: dup" => some (67, .dup)
  | "68: aload_1" => some (68, .load1)
  | "69: invokevirtual # // Method org/rebecalang/compiler/modelcompiler/corerebeca/objectmodel/ArrayType.getOrdinaryPrimitiveType:()Lorg/rebecalang/compiler/modelcompiler/corerebeca/objectmodel/OrdinaryPrimitiveType;" => some (69, .base)
  | "72: invokevirtual # // Method org/rebecalang/compiler/modelcompiler/corerebeca/objectmodel/OrdinaryPrimitiveType.getTypeName:()Ljava/lang/String;" => some (72, .name)
  | "75: invokespecial # // Method com/google/gson/JsonPrimitive.\"<init>\":(Ljava/lang/String;)V" => some (75, .initName)
  | "78: aastore" => some (78, .put)
  | "79: dup" => some (79, .dup)
  | "80: iconst_1" => some (80, .one)
  | "81: aload_2" => some (81, .load2)
  | "82: aastore" => some (82, .put)
  | "83: invokestatic # // Method node:(Ljava/lang/String;[Lcom/google/gson/JsonElement;)Lcom/google/gson/JsonArray;" => some (83, .node)
  | "86: areturn" => some (86, .ret)
  | "87: ldc_w # // String type" => some (87, .simple)
  | "90: iconst_1" => some (90, .one)
  | "91: anewarray # // class com/google/gson/JsonElement" => some (91, .alloc)
  | "94: dup" => some (94, .dup)
  | "95: iconst_0" => some (95, .zero)
  | "96: new # // class com/google/gson/JsonPrimitive" => some (96, .prim)
  | "99: dup" => some (99, .dup)
  | "100: aload_0" => some (100, .load0)
  | "101: invokevirtual # // Method org/rebecalang/compiler/modelcompiler/corerebeca/objectmodel/Type.getTypeName:()Ljava/lang/String;" => some (101, .name)
  | "104: invokespecial # // Method com/google/gson/JsonPrimitive.\"<init>\":(Ljava/lang/String;)V" => some (104, .initName)
  | "107: aastore" => some (107, .put)
  | "108: invokestatic # // Method node:(Ljava/lang/String;[Lcom/google/gson/JsonElement;)Lcom/google/gson/JsonArray;" => some (108, .node)
  | "111: areturn" => some (111, .ret)
  | _ => none

def code : List (Nat × Op) :=
  [(0, .load0),
   (1, .nonnull),
   (4, .absent),
   (7, .zero),
   (8, .alloc),
   (11, .node),
   (14, .ret),
   (15, .load0),
   (16, .test),
   (19, .scalar),
   (22, .load0),
   (23, .cast),
   (26, .store1),
   (27, .fresh),
   (30, .dup),
   (31, .init),
   (34, .store2),
   (35, .load1),
   (36, .dims),
   (39, .load2),
   (40, .dup),
   (41, .check),
   (44, .pop),
   (45, .consumer),
   (50, .each),
   (55, .array),
   (58, .two),
   (59, .alloc),
   (62, .dup),
   (63, .zero),
   (64, .prim),
   (67, .dup),
   (68, .load1),
   (69, .base),
   (72, .name),
   (75, .initName),
   (78, .put),
   (79, .dup),
   (80, .one),
   (81, .load2),
   (82, .put),
   (83, .node),
   (86, .ret),
   (87, .simple),
   (90, .one),
   (91, .alloc),
   (94, .dup),
   (95, .zero),
   (96, .prim),
   (99, .dup),
   (100, .load0),
   (101, .name),
   (104, .initName),
   (107, .put),
   (108, .node),
   (111, .ret)]

def parse (text : String) := (text.trim.splitOn "\n").mapM instruction

inductive Ty where
  | missing
  | scalar (name : String)
  | array (base : String) (dimensions : List Int)

def reference : Ty → Json
  | .missing => .arr #[.str "absent"]
  | .scalar n => .arr #[.str "type", .str n]
  | .array n ds => .arr #[.str "array", .str n, .arr (ds.map toJson).toArray]

-- One fresh dimensions array and one fresh varargs array per invocation.
-- References on the operand stack alias these two cells. The invokespecial
-- rules combine initialization with the surviving copy of a duplicated ref.
inductive V where
  | input (t : Ty)
  | flag (b : Bool)
  | str (s : String)
  | idx (n : Nat)
  | buf | dst | uninit | callback
  | values (ds : List Int)
  | json (j : Json)

structure Frame where
  stack : List V := []
  slot1 : Option V := none
  slot2 : Option V := none
  dims : List Json := []
  args : List Json := []

def appendDims (ds : List Int) (xs : List Json) :=
  ds.foldl (fun out d => out ++ [toJson d]) xs

theorem append_exact (ds : List Int) (xs : List Json) :
    appendDims ds xs = xs ++ ds.map toJson := by
  induction ds generalizing xs with
  | nil => simp [appendDims]
  | cons d ds ih => simp [appendDims] at ih ⊢; rw [ih]

open V
def run (t : Ty) : Nat → List (Nat × Op) → Frame → Option Json
  | 0, _, _ | _, [], _ => none
  | k+1, (_,op)::tail, f =>
    let next := fun s => run t k tail {f with stack := s}
    let jump := fun pc s => run t k (tail.dropWhile (fun i => i.1 < pc)) {f with stack := s}
    match op, f.stack with
    | .load0, s => next (input t :: s)
    | .nonnull, input .missing :: s => next s
    | .nonnull, input _ :: s => jump 15 s
    | .test, input (.array ..) :: s => next (flag true :: s)
    | .test, input _ :: s => next (flag false :: s)
    | .scalar, flag b :: s => if b then next s else jump 87 s
    | .cast, input (.array ..) :: _ => next f.stack
    | .store1, x :: s => run t k tail {f with slot1 := some x, stack := s}
    | .store2, x :: s => run t k tail {f with slot2 := some x, stack := s}
    | .load1, s => f.slot1.bind fun x => next (x :: s)
    | .load2, s => f.slot2.bind fun x => next (x :: s)
    | .fresh, s => next (dst :: s)
    | .dup, x :: s => next (x :: x :: s)
    | .init, dst :: s => next s
    | .dims, input (.array _ ds) :: s => next (values ds :: s)
    | .check, dst :: _ => next f.stack
    | .pop, _ :: s => next s
    | .consumer, dst :: s => next (callback :: s)
    | .each, callback :: values ds :: s =>
      run t k tail {f with dims := appendDims ds f.dims, stack := s}
    | .absent, s => next (str "absent" :: s)
    | .simple, s => next (str "type" :: s)
    | .array, s => next (str "array" :: s)
    | .zero, s => next (idx 0 :: s)
    | .one, s => next (idx 1 :: s)
    | .two, s => next (idx 2 :: s)
    | .alloc, idx n :: s => run t k tail {f with args := List.replicate n .null, stack := buf :: s}
    | .prim, s => next (uninit :: s)
    | .base, input (.array n _) :: s => next (input (.scalar n) :: s)
    | .name, input (.scalar n) :: s => next (str n :: s)
    | .initName, str n :: uninit :: uninit :: s => next (json (.str n) :: s)
    | .put, v :: idx i :: buf :: s => do
      guard (i < f.args.length)
      let j ← match v with
        | .dst => some (Json.arr f.dims.toArray)
        | .json j => some j
        | _ => none
      run t k tail {f with args := f.args.set i j, stack := s}
    | .node, buf :: str tag :: s => next (json (.arr (.str tag :: f.args).toArray) :: s)
    | .ret, [json j] => some j
    | _, _ => none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem executes (t : Ty) : run t 56 code {} = some (reference t) := by
  cases t with
  | missing => rfl
  | scalar n => rfl
  | array n ds =>
    change some (Json.arr #[.str "array", .str n, .arr (appendDims ds []).toArray]) = _
    rw [append_exact, List.nil_append]
    rfl
#print axioms executes

def execute (text : String) (t : Ty) := (parse text).bind fun p => run t 56 p {}

theorem type_exact (decoded : parse text = some code) (t : Ty) :
    execute text t = some (reference t) := by
  rw [execute,decoded]
  exact executes t

open AriaScopes AriaAutomaticFrames AriaCond AriaPorSafety AriaFinitePor
open AriaJournalFaultAwareAudit AriaTimedJournalProof AriaFaultAuditCertificate

private theorem binds {α β : Type} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ z, x = some z ∧ f z = some y := by
  cases x <;> simp

theorem scoped_projection {m : Methods} {ast full online : String} {c : Capture}
    (parsed : readProjected m ast full online = some c) :
    ScopeEvidence false full ∧ ScopeEvidence true online := by
  cases h : matchesMethods m with
  | false => simp [readProjected,h] at parsed
  | true =>
    rw [read_exact h] at parsed
    simp only [AriaAutomaticFrames.read,readWith,binds] at parsed
    obtain ⟨_,_,_,checks,_⟩ := parsed
    simp [guard] at checks
    exact ⟨scope_exact.mp checks.1,scope_exact.mp checks.2⟩

theorem typed_sound {m : Methods} {ast full online : String} {c : Capture}
    (decoded : parse m.types = some code)
    (parsed : readProjected m ast full online = some c)
    (obs : Nat → Nat) (evidence : Evidence c obs) :
    (∀ t, execute m.types t = some (reference t)) ∧
    ScopeEvidence false full ∧ ScopeEvidence true online ∧
    (∀ r ∈ c.graphs.rows, CommitValid c.graphs.full c.graphs.raw obs c.graphs.rank r) ∧
    ∀ bad : Nat → Prop,
      (∃ t, Path (Erase (graph c.ref)) (.live 0) t ∧ bad (view obs (encode t))) ↔
      (∃ t, Path (Erase (step c.graphs.raw)) 0 t ∧ bad (view obs t)) := by
  obtain ⟨a,b⟩ := scoped_projection parsed
  exact ⟨type_exact decoded,a,b,(projected_sound parsed obs evidence).2.2.2⟩
#print axioms typed_sound
end AriaTypeVM

namespace AriaTypeVM
open Lean AriaSyntaxCodec

-- Only accept a canonical integer token in each dimension slot. Recover
-- the original JSON by equality, independently of Json's numeric BEq.
def dimensions : (xs : List Json) → Option {ds : List Int // ds.map toJson = xs}
  | [] => some ⟨[], rfl⟩
  | .num ⟨i,0⟩ :: xs => do
    let ds ← dimensions xs
    return ⟨i :: ds.val, congrArg (List.cons (toJson i)) ds.property⟩
  | _ => none

def readFields : (xs : List Json) → Option {t : Ty // reference t = .arr xs.toArray}
  | [.str "absent"] => some ⟨.missing,rfl⟩
  | [.str "type", .str n] => some ⟨.scalar n,rfl⟩
  | [.str "array", .str n, .arr xs] => do
    let ds ← dimensions xs.toList
    return ⟨.array n ds.val, by simp [reference, ds.property]⟩
  | _ => none

def readType : (j : Json) → Option {t : Ty // reference t = j}
  | .arr xs => by simpa using readFields xs.toList
  | _ => none

def typeFields : Layer → List Json
  | .declare ty _ | .cast ty _ | .literal ty _ | .term _ _ ty _ _ => [ty]
  | _ => []

def inspect : Nat → Json → Bool
  | 0, _ => false
  | n+1, j => match decode j with
    | none => false
    | some x => (typeFields x).all (fun ty => (readType ty).isSome) &&
        (children x).all (inspect n)

inductive Typed (text : String) : Json → Prop where
  | node (x : Layer)
    (types : ∀ j ∈ typeFields x, ∃ t, execute text t = some j)
    (sub : ∀ j ∈ children x, Typed text j) : Typed text (encode x)

theorem inspected (decoded : parse text = some code) (ok : inspect n j = true) :
    Typed text j := by
  induction n generalizing j with
  | zero => contradiction
  | succ n ih =>
    cases h : decode j with
    | none => simp [inspect,h] at ok
    | some x =>
      simp only [inspect,h,Bool.and_eq_true,List.all_eq_true] at ok
      rw [← decode_exact h]
      apply Typed.node
      · intro y mem
        obtain ⟨⟨t,eq⟩,_⟩ := Option.isSome_iff_exists.mp (ok.1 y mem)
        exact ⟨t,(type_exact decoded t).trans (congrArg some eq)⟩
      · exact fun y mem => ih (ok.2 y mem)
#print axioms inspected
end AriaTypeVM

namespace AriaTypeVM
open AriaScopes AriaProjection AriaAutomaticFrames

-- Keep the full keys in order, including repeated attempts. Online trials
-- can account for extra handler entries, but cannot contribute an attempt.
def promotions (es : List Event) := es.filterMap fun
  | .promoted k => some k
  | _ => none

def attempts (es : List Event) := es.filterMap fun
  | .attempt k => some k
  | _ => none

def entries (es : List Event) := es.filterMap fun
  | .enter a => some a
  | _ => none

theorem ordered {online : Bool} {es : List Event} (h : Aligned online es) :
    promotions es = attempts es ∧
    ((attempts es).map (fun k => k.2.1)).Sublist (entries es) ∧
    (online = false → (attempts es).map (fun k => k.2.1) = entries es) := by
  induction h with
  | done => exact ⟨rfl,.slnil,fun _ => rfl⟩
  | dispatch _ ih =>
    simp only [promotions,attempts,entries,List.filterMap_cons,List.map_cons] at ih ⊢
    exact ⟨congrArg _ ih.1, .cons₂ _ ih.2.1, fun h => congrArg _ (ih.2.2 h)⟩
  | trial online _ ih =>
    simp only [promotions,attempts,entries,List.filterMap_cons] at ih ⊢
    exact ⟨ih.1, .cons _ ih.2.1, fun no => by simp [online] at no⟩

theorem native_order {m : Methods} {ast full online : String} {c : Capture}
    (parsed : readProjected m ast full online = some c) :
    promotions (events full) = attempts (events full) ∧
    promotions (events online) = attempts (events online) ∧
    (attempts (events full)).map (fun k => k.2.1) = entries (events full) ∧
    ((attempts (events online)).map (fun k => k.2.1)).Sublist (entries (events online)) := by
  obtain ⟨a,b⟩ := scoped_projection parsed
  exact ⟨(ordered a.1).1,(ordered b.1).1,(ordered a.1).2.2 rfl,(ordered b.1).2.1⟩
#print axioms native_order
end AriaTypeVM
