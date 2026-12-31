import Lean
namespace AriaSyntaxCodec
open Lean

-- A layer of HandlerAstAudit.projectSyntax. Children and projected types
-- remain JSON here. Null labels have already been normalized by the exporter.
inductive Layer where
  | absent
  | block (body : List Json)
  | branch (cond yes no : Json)
  | loop (cond body : Json)
  | declare (ty : Json) (locals : List Json)
  | localVar (name : String) (init : Json)
  | binary (op : String) (lhs rhs : Json)
  | unary (op : String) (arg : Json)
  | postfix (op : String) (arg : Json)
  | cast (ty arg : Json)
  | choice (values : List Json)
  | member (receiver method : Json)
  | literal (ty : Json) (text : String)
  | term (name label : String) (ty : Json) (indices : List Json) (args : Option (List Json))

def fields : Layer → List Json
  | .absent => [.str "absent"]
  | .block xs => [.str "block", .arr xs.toArray]
  | .branch c t e => [.str "if",c,t,e]
  | .loop c b => [.str "while",c,b]
  | .declare ty ds => [.str "declare",ty,.arr ds.toArray]
  | .localVar n i => [.str "local",.str n,i]
  | .binary op l r => [.str "binary",.str op,l,r]
  | .unary op x => [.str "unary",.str op,x]
  | .postfix op x => [.str "postfix",.str op,x]
  | .cast ty x => [.str "cast",ty,x]
  | .choice xs => [.str "choice",.arr xs.toArray]
  | .member l r => [.str "member",l,r]
  | .literal ty x => [.str "literal",ty,.str x]
  | .term n l ty is args =>
    [.str "term",.str n,.str l,ty,.arr is.toArray,match args with
      | none => .arr #[.str "absent"]
      | some xs => .arr #[.str "args",.arr xs.toArray]]

def parseExact : (xs : List Json) → Option {x : Layer // fields x = xs}
  | [.str "absent"] => some ⟨.absent, by simp [fields]⟩
  | [.str "block",.arr xs] => some ⟨(.block xs.toList), by simp [fields]⟩
  | [.str "if",c,t,e] => some ⟨(.branch c t e), by simp [fields]⟩
  | [.str "while",c,b] => some ⟨(.loop c b), by simp [fields]⟩
  | [.str "declare",ty,.arr ds] => some ⟨(.declare ty ds.toList), by simp [fields]⟩
  | [.str "local",.str n,i] => some ⟨(.localVar n i), by simp [fields]⟩
  | [.str "binary",.str op,l,r] => some ⟨(.binary op l r), by simp [fields]⟩
  | [.str "unary",.str op,x] => some ⟨(.unary op x), by simp [fields]⟩
  | [.str "postfix",.str op,x] => some ⟨(.postfix op x), by simp [fields]⟩
  | [.str "cast",ty,x] => some ⟨(.cast ty x), by simp [fields]⟩
  | [.str "choice",.arr xs] => some ⟨(.choice xs.toList), by simp [fields]⟩
  | [.str "member",l,r] => some ⟨(.member l r), by simp [fields]⟩
  | [.str "literal",ty,.str x] => some ⟨(.literal ty x), by simp [fields]⟩
  | [.str "term",.str n,.str l,ty,.arr is,.arr suffix] =>
    match h : suffix.toList with
    | [.str "absent"] => some ⟨(.term n l ty is.toList none), by simp [fields, ← h]⟩
    | [.str "args",.arr xs] => some ⟨(.term n l ty is.toList (some xs.toList)), by simp [fields, ← h]⟩
    | _ => none
  | _ => none


def parse (xs : List Json) : Option Layer := (parseExact xs).map Subtype.val

theorem parse_fields {xs : List Json} {x : Layer} (h : parse xs = some x) : fields x = xs := by
  unfold parse at h
  cases hv : parseExact xs with
  | none => simp_all
  | some v =>
    rw [hv] at h
    cases h
    exact v.property

def encode (x : Layer) : Json := .arr (fields x).toArray
def decode : Json → Option Layer
  | .arr xs => parse xs.toList
  | _ => none

set_option maxHeartbeats 1500000 in
theorem recover (x : Layer) : decode (encode x) = some x := by
  simp only [decode, encode, List.toList_toArray]
  cases x with
  | term n l ty is args => cases args <;> rfl
  | _ => rfl

theorem unique (h : encode x = encode y) : x = y := by
  have eq := congrArg decode h
  simpa only [recover, Option.some.injEq] using eq

def children : Layer → List Json
  | .absent | .literal .. => []
  | .block xs | .declare _ xs | .choice xs => xs
  | .branch c t e => [c,t,e]
  | .loop a b | .member a b | .binary _ a b => [a,b]
  | .localVar _ x | .unary _ x | .postfix _ x | .cast _ x => [x]
  | .term _ _ _ is args => is ++ args.getD []

def audit : Nat → Json → Bool
  | 0, _ => false
  | fuel+1, j => match decode j with
    | none => false
    | some x => (children x).all (audit fuel)

#print axioms recover
end AriaSyntaxCodec

namespace AriaSyntaxCodec
open Lean

inductive Covered : Nat → Json → Prop where
  | node (x : Layer) (sub : ∀ j ∈ children x, Covered n j) : Covered (n+1) (encode x)

-- Structural predicate independent of the decoder. Use propositional equality
-- for the round trip, rather than relying on JSON numeric BEq.
def reconstructs : Nat → Json → Prop
  | 0, _ => False
  | n+1, j => ∃ x, decode j = some x ∧ encode x = j ∧
      ∀ child ∈ children x, reconstructs n child

theorem tree_exact (n : Nat) (j : Json) : Covered n j ↔ reconstructs n j := by
  induction n generalizing j with
  | zero =>
    constructor
    · intro h; cases h
    · simp [reconstructs]
  | succ n ih =>
    rw [reconstructs]
    constructor
    · intro h
      cases h with
      | node x sub => exact ⟨x,recover x,rfl,fun c hc => (ih c).mp (sub c hc)⟩
    · rintro ⟨x,_,rfl,sub⟩
      exact .node x (fun c hc => (ih c).mpr (sub c hc))

theorem decode_exact {j : Json} {x : Layer} (h : decode j = some x) : encode x = j := by
  cases j <;> try contradiction
  simp [encode, parse_fields h]

-- All node fields round-trip by construction, including types and the
-- distinction between absent arguments and an empty argument list.
theorem audit_iff (n : Nat) (j : Json) : audit n j = true ↔ Covered n j := by
  induction n generalizing j with
  | zero => simp [audit]; intro h; cases h
  | succ n ih =>
    constructor
    · intro ok
      cases h : decode j with
      | none => simp [audit,h] at ok
      | some x =>
        simp only [audit,h,List.all_eq_true] at ok
        rw [← decode_exact h]
        exact .node x (fun c hc => (ih c).mp (ok c hc))
    · intro covered
      cases covered with
      | node x sub =>
        simp only [audit,recover,List.all_eq_true]
        exact fun c hc => (ih c).mpr (sub c hc)

theorem audit_with_budget {j : Json} {n : Nat} (h : Covered n j) :
    ∀ budget ≥ n, audit budget j = true := by
  induction h with
  | @node n x sub ih =>
    intro budget enough
    cases budget with
    | zero => omega
    | succ k =>
      simp only [audit,recover,List.all_eq_true]
      exact fun c hc => ih c hc k (by omega)

#print axioms audit_iff
#print axioms audit_with_budget

-- A serialized body cannot contain a deeper chain of array nodes
-- than the number of characters in the input document.
def auditBodiesWith (visit : Nat → Json → Bool) (text : String) : Except String Nat := do
  let root ← Json.parse text
  let classes ← (← root.getObjVal? "classes").getArr?
  let mut count := 0
  for cls in classes do
    for key in ["constructors","handlers"] do
      for entry in (← (← cls.getObjVal? key).getArr?) do
        let body ← entry.getObjVal? "body"
        unless visit text.length body do throw "unrecognized syntax or depth exhausted"
        count := count + 1
  return count

def auditBodies := auditBodiesWith audit

#print axioms tree_exact
end AriaSyntaxCodec
