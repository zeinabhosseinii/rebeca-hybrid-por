import JournalFrameIndependence
namespace AriaAutomaticFrames
open AriaFinitePor AriaFaultAuditCertificate AriaOnlineCommitCertificate
open AriaJournalFaultAwareAudit AriaJournalTranscriptProducer AriaFrame
open AriaNativeReplay AriaTimedJournalProof AriaScopes AriaJournalJavaArraySend
open AriaNativeAttempts AriaCond AriaPorSafety

structure Graphs where
  full : List Edge
  raw : List Edge
  rows : List Row

def Graphs.vertices (g : Graphs) := (0 :: seenOf g.full).eraseDups
def Graphs.seen (g : Graphs) := 0 :: g.raw.map (fun e => e.2.2)
def Graphs.rank (g : Graphs) (s : Nat) :=
  min g.vertices.length (commitRank g.rows g.vertices s)

-- Keep branch occurrences in their source order. A singleton destination
-- (including a stationary error loop) is shared by all duplicate occurrences.
-- Incomplete or incompatible pairings are rejected by Factors below.
def destinations (es : List Edge) (s a : Nat) :=
  ((outgoing es s).filter fun e => e.2.1 == a).map fun e => e.2.2

def synth (full : List Edge) (r : Row) : AriaFrame.Frame :=
  let es := padded full full
  let env := omittedClosure es r.chosen r.source (seenOf es).length
  let outside := es.filter fun e => env.contains e.1 && !r.chosen.contains e.2.1
  let branches := r.chosen.flatMap fun a =>
    (destinations es r.source a).zipIdx.map fun (_,i) =>
      (a, fun w => match destinations es w a with
        | [t] => t
        | ts => ts[i]?.getD w)
  ⟨env,id,branches,outside,r.source⟩

def Obligations (g : Graphs) (obs : Nat → Nat) : Prop :=
  g.raw.Perm (requiredAttempts g.full (seenOf g.raw) g.rows) ∧
  (∀ e ∈ g.raw, e ∈ g.full) ∧
  (∀ e ∈ g.full, e.1 ∈ g.seen → e ∉ g.raw → e.1 ∈ g.rows.map Row.source) ∧
  (∀ r ∈ g.rows, ∀ e ∈ faultLoops g.full, e.1 ≠ r.source) ∧
  ∀ r ∈ g.rows, Factors (synth g.full r) g.full r obs ∧
    ∀ b ∈ (synth g.full r).branches, (r.source,b.1,b.2 r.source) ∈ g.raw ∧
      g.rank (b.2 r.source) < g.rank r.source

set_option synthInstance.maxSize 2048 in
instance (g : Graphs) (obs : Nat → Nat) : Decidable (Obligations g obs) := by
  unfold Obligations Factors
  infer_instance

theorem sound (g : Graphs) (obs : Nat → Nat) (ok : Obligations g obs) :
    (∀ r ∈ g.rows, CommitValid g.full g.raw obs g.rank r) ∧
    ∀ bad : Nat → Prop,
      (∃ t, Path (Erase (step g.full)) 0 t ∧ bad (view obs t)) ↔
      (∃ t, Path (Erase (step g.raw)) 0 t ∧ bad (view obs t)) := by
  obtain ⟨_,legal,account,loops,frames⟩ := ok
  constructor
  · intro r hr
    exact valid (frames r hr).1 (frames r hr).2
  · exact preserve (seen := g.seen) (rank := g.rank) (by simp [Graphs.seen]) legal
      (fun e he => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,he,rfl⟩))
      (fun e h n m => List.mem_map.mp (account e h n m)) loops (fun _ => Nat.min_le_left _ _)
      (fun r hr => ⟨synth g.full r,frames r hr⟩)

#print axioms sound

structure Capture where
  states : List Nat
  ref : Expansion Nat
  emitted : List Edge
  graphs : Graphs

-- Require both logs, including all occurrences of nondeterministic edges.
def readWith (inspectBodies : String → Except String Nat) (ast exhaustive online : String) : Option Capture := do
  guard (inspectBodies ast).toOption.isSome
  guard (AriaScopes.check false exhaustive && AriaScopes.check true online)
  let n := rowBudget (trace exhaustive)
  let (states,ready,ref) ← model ast n
  let widths ← branchWidths ast n
  let full := edgesOf states ref
  let (base,emitted) ← reconstruct widths false ready full (trace exhaustive)
  guard (covers states base)
  guard (expectedActorBindings ast == some base.bindings)
  let (journal,raw) ← reconstruct widths true ready full (trace online)
  return ⟨states,ref,emitted,⟨full,raw,journal.rows⟩⟩

def read := readWith AriaSyntaxCodec.auditBodies

-- The only all-full audit here is the identity policy on the reference.
-- The reduced graph is justified separately by the synthesized frames.
def Evidence (c : Capture) (obs : Nat → Nat) : Prop :=
  c.emitted.Perm c.graphs.full ∧
  checkAudit 0 c.states c.ref c.graphs.full c.graphs.full
    (fun _ => 0) obs (fun _ => .full) 0 = true ∧ Obligations c.graphs obs

instance (c : Capture) (obs : Nat → Nat) : Decidable (Evidence c obs) := by
  unfold Evidence
  infer_instance

open AriaPathCoverage
theorem reference_sound (c : Capture) (obs : Nat → Nat) (ok : Evidence c obs) :
    (∀ events, Run id (step c.emitted) 0 events ↔ Run encode (graph c.ref) (.live 0) events) ∧
    (∀ r ∈ c.graphs.rows, CommitValid c.graphs.full c.graphs.raw obs c.graphs.rank r) ∧
    ∀ bad : Nat → Prop,
      (∃ t, Path (Erase (graph c.ref)) (.live 0) t ∧ bad (view obs (encode t))) ↔
      (∃ t, Path (Erase (step c.graphs.raw)) 0 t ∧ bad (view obs t)) := by
  obtain ⟨perm,identity,localOK⟩ := ok
  have bridge := accepted_audit_preserves_observations identity
  obtain ⟨validRows,errors⟩ := sound _ _ localOK
  refine ⟨?_,validRows,fun bad => (bridge bad).2.trans (errors bad)⟩
  simp only [checkAudit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at identity
  obtain ⟨⟨⟨⟨init,eq⟩,closed⟩,_⟩,_⟩ := identity
  rw [eq] at perm closed
  exact fun events => path_iff perm closed events (v := .live 0) init

#print axioms reference_sound
end AriaAutomaticFrames
