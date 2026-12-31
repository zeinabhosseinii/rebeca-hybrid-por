import JournalNodeVM
import JournalAutomaticFrames

namespace AriaProjection
open Lean AriaSyntaxCodec

-- These two files are regression pins, not an interpreter for arbitrary JVM code.
def expectedSyntax := include_str "projectSyntax.jvm"
def expectedType := include_str "projectType.jvm"
structure Methods where
  projection : String
  types : String
  walker : String
  builder : String

def matchesMethods (m : Methods) : Bool :=
  m.projection.trim == expectedSyntax.trim && m.types.trim == expectedType.trim &&
  m.walker.trim == AriaSyntaxVM.expected.trim && m.builder.trim == AriaNodeVM.expected.trim

-- Typed branch semantics. Getter values (including projected types) are
-- inputs. A flat child traversal is valid for stable, pure getter values.
def emit (builder : String) (x : Layer) (ys : List Json) : Option Json :=
  let node := AriaNodeVM.run builder
  match x with
  | .absent => node "absent" []
  | .block _ => node "block" [.arr ys.toArray]
  | .branch .. => node "if" ys
  | .loop .. => node "while" ys
  | .declare ty _ => node "declare" [ty,.arr ys.toArray]
  | .localVar name _ => node "local" (.str name :: ys)
  | .binary op .. => node "binary" (.str op :: ys)
  | .unary op _ => node "unary" (.str op :: ys)
  | .postfix op _ => node "postfix" (.str op :: ys)
  | .cast ty _ => node "cast" (ty :: ys)
  | .choice _ => node "choice" [.arr ys.toArray]
  | .member .. => node "member" ys
  | .literal ty value => node "literal" [ty,.str value]
  | .term name label ty indices args => do
    let suffix ← match args with
      | none => node "absent" []
      | some _ => node "args" [.arr (ys.drop indices.length).toArray]
    node "term" [.str name,.str label,ty,.arr (ys.take indices.length).toArray,suffix]

theorem emit_exact {builder : String} (pin : builder.trim = AriaNodeVM.expected.trim)
    (x : Layer) : emit builder x (children x) = some (encode x) := by
  have node (tag : String) (xs : List Json) (small : xs.length ≤ 5) :=
    AriaNodeVM.exact_node pin tag xs (by omega)
  cases x with
  | term n l ty indices args =>
    cases args <;> simp [emit, children, encode, fields, node]
  | _ => simp [emit, children, encode, fields, node]

def walk (m : Methods) : Nat → Json → Option Json
  | 0, _ => none
  | n+1, j => do
    let x ← decode j
    let ys ← AriaSyntaxVM.run m.walker (walk m n) (children x)
    emit m.builder x ys

private theorem children_exact (p : Json → Option Json) (test : Json → Bool)
    (ih : ∀ j, p j = if test j then some j else none) (xs : List Json) :
    xs.mapM p = if xs.all test then some xs else none := by
  induction xs with
  | nil => rfl
  | cons x xs tail =>
    cases h : test x <;> cases k : xs.all test <;>
      simp [List.mapM_cons, ih, tail, h, k]

theorem walk_exact {m : Methods} (ok : matchesMethods m = true) (n : Nat) (j : Json) :
    walk m n j = if audit n j then some j else none := by
  simp only [matchesMethods,Bool.and_eq_true,beq_iff_eq] at ok
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases h : decode j with
    | none => simp [walk,audit,h]
    | some x =>
      have eq := decode_exact h
      cases passes : (children x).all (audit n) <;>
        simp [-List.all_eq_true, walk, audit, h, AriaSyntaxVM.exact_walk ok.1.2,
          children_exact _ _ ih, passes, emit_exact ok.2, eq]

#print axioms walk_exact

open AriaAutomaticFrames AriaNativeReplay AriaScopes AriaJournalJavaArraySend
open AriaTimedJournalProof AriaFaultAuditCertificate AriaPathCoverage AriaFinitePor
open AriaCond AriaPorSafety AriaJournalFaultAwareAudit

def readProjected (m : Methods) (ast full online : String) : Option Capture :=
  if matchesMethods m then
    readWith (auditBodiesWith (fun n j => (walk m n j).isSome)) ast full online
  else none

theorem read_exact {m : Methods} (ok : matchesMethods m = true) :
    readProjected m = AriaAutomaticFrames.read := by
  have same : (fun n j => (walk m n j).isSome) = audit := by
    funext n j
    rw [walk_exact ok]
    cases audit n j <;> rfl
  funext ast full online
  simp [readProjected, ok, same, AriaAutomaticFrames.read, auditBodies]

-- The native input here consists of serialized C++ observations.
-- Source execution and total certificate production are separate obligations.
theorem projected_sound {m : Methods} {ast full online : String} {c : Capture}
    (parsed : readProjected m ast full online = some c)
    (obs : Nat → Nat) (evidence : Evidence c obs) :
    matchesMethods m = true ∧ AriaAutomaticFrames.read ast full online = some c ∧
    (∀ events, Run id (step c.emitted) 0 events ↔ Run encode (graph c.ref) (.live 0) events) ∧
    (∀ r ∈ c.graphs.rows, CommitValid c.graphs.full c.graphs.raw obs c.graphs.rank r) ∧
    ∀ bad : Nat → Prop,
      (∃ t, Path (Erase (graph c.ref)) (.live 0) t ∧ bad (view obs (encode t))) ↔
      (∃ t, Path (Erase (step c.graphs.raw)) 0 t ∧ bad (view obs t)) := by
  have ok : matchesMethods m = true := by
    cases h : matchesMethods m with
    | true => rfl
    | false => simp [readProjected,h] at parsed
  rw [read_exact ok] at parsed
  exact ⟨ok,parsed,reference_sound c obs evidence⟩
#print axioms projected_sound

open AriaNativeAttempts
private theorem binds {α β : Type} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ z, x = some z ∧ f z = some y := by
  cases x <;> simp

-- Recover both trace decodings and their common ready-message function
-- without assuming that the reduction evidence has already passed.
theorem native_rows {m : Methods} {ast full online : String} {c : Capture}
    (parsed : readProjected m ast full online = some c) :
    ∃ ready widths base journal,
      model ast (rowBudget (trace full)) = some (c.states,ready,c.ref) ∧
      branchWidths ast (rowBudget (trace full)) = some widths ∧
      reconstruct widths false ready c.graphs.full (trace full) = some (base,c.emitted) ∧
      reconstruct widths true ready c.graphs.full (trace online) = some (journal,c.graphs.raw) ∧
      journal.rows = c.graphs.rows ∧
      decode base.names (trace full) = some c.emitted ∧
      decode journal.names (trace online) = some c.graphs.raw ∧
      (∀ entry ∈ base.ids, base.emitted entry.2 = ready entry.2) ∧
      (∀ entry ∈ journal.ids, journal.emitted entry.2 = ready entry.2) := by
  cases h : matchesMethods m with
  | false => simp [readProjected,h] at parsed
  | true =>
    rw [read_exact h] at parsed
    simp only [AriaAutomaticFrames.read,readWith,binds] at parsed
    obtain ⟨_,_,_,_,⟨states,ready,ref⟩,a,widths,b,⟨base,edges⟩,u,_,_,_,_,
      ⟨journal,raw⟩,v,last⟩ := parsed
    simp at last
    subst c
    exact ⟨ready,widths,base,journal,a,b,u,v,rfl,(reconstructed u).1,
      (reconstructed v).1,(reconstructed u).2.2,(reconstructed v).2.2⟩
#print axioms native_rows
end AriaProjection
