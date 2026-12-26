import JournalFaultRollback
import Lean.Data.Json.FromToJson

namespace AriaJournalAuditCLI

open Lean AriaCond AriaPorSafety AriaFinitePor AriaTimedJournalProof
open AriaFaultAuditCertificate AriaOnlineCommitCertificate AriaVerifiedJournalResult

structure WireEdge where
  source : Nat
  action : Nat
  target : Nat
  deriving FromJson, ToJson

structure WireCommit where
  source : Nat
  chosen : List Nat
  targets : List Nat
  deriving FromJson, ToJson

/-- State indices are the positions in the separately supplied reference
    rows. Each live node is encoded as twice its state index. Fault nodes
    have the odd IDs defined by the fault audit. -/
structure ReferenceInput where
  initial : Nat
  rows : List (List (Nat × Nat))
  observations : List Nat
  deriving FromJson

structure NativeInput where
  full : List WireEdge
  online : List WireEdge
  seen : List Nat
  commits : List WireCommit
  covers : List (List Nat)
  faulted : List Nat
  deriving FromJson

def decodeTarget (n : Nat) : Except String (Outcome Nat) :=
  if n % 2 = 0 then .ok (.advance (n / 2))
  else match n with
    | 1 => .ok (.fault .assertion)
    | 3 => .ok (.fault .queueOverflow)
    | 5 => .ok (.fault .numericOverflow)
    | 7 => .ok (.fault .zeroDivisor)
    | 9 => .ok (.fault .invalidShift)
    | 11 => .ok (.fault .clockOverflow)
    | 13 => .ok (.fault .deadlineMissed)
    | 15 => .ok (.fault .deadlock)
    | 17 => .ok (.fault .arrayBounds)
    | _ => .error s!"unknown fault node {n}"

theorem decoded_target_exact {n : Nat} {result : Outcome Nat}
    (decoded : decodeTarget n = .ok result) : target result = n := by
  unfold decodeTarget at decoded
  split at decoded
  · rename_i even
    cases decoded
    change 2 * (n / 2) = n
    simpa [even] using Nat.mod_add_div n 2
  · split at decoded <;> cases decoded <;> rfl

structure Reference where
  initial : Nat
  rows : Array (List (Nat × Outcome Nat))
  observations : Array Nat

def Reference.states (r : Reference) : List Nat := List.range r.rows.size
def Reference.expand (r : Reference) : Expansion Nat := fun s => r.rows[s]?.getD []
def Reference.observe (r : Reference) (s : Nat) : Nat := r.observations[s]?.getD 0

def decodeReference (r : ReferenceInput) : Except String Reference := do
  if r.observations.length != r.rows.length then
    throw "reference requires one observation per state"
  let rows ← r.rows.mapM fun row => row.mapM fun (action, n) => do
    let result ← decodeTarget n
    pure (action, result)
  pure ⟨r.initial, rows.toArray, r.observations.toArray⟩

def WireEdge.edge (e : WireEdge) : Edge := (e.source, e.action, e.target)
def WireCommit.row (r : WireCommit) : Row := ⟨r.source, r.chosen, r.targets⟩

def check (r : Reference) (native : NativeInput) : Option Publication :=
  AriaJournalFaultRollback.certify r.initial r.states r.expand (native.full.map WireEdge.edge)
    (native.online.map WireEdge.edge) r.observe native.seen (native.commits.map WireCommit.row)
    native.covers native.faulted

/-- Checking a transcript depends only on the reference rows in the
    declared state domain. The full audit checks closure in that domain. -/
theorem certify_same_rows (r : Reference) (native : NativeInput) (model : Expansion Nat)
    (aligned : checkRows r.states r.expand model = true) :
    AriaJournalFaultRollback.certify r.initial r.states model (native.full.map WireEdge.edge)
      (native.online.map WireEdge.edge) r.observe native.seen (native.commits.map WireCommit.row)
      native.covers native.faulted = check r native := by
  have lift (states : List Nat) (rowsEqual : ∀ s ∈ states, r.expand s = model s) :
      edgesOf states model = edgesOf states r.expand := by
    induction states with
    | nil => rfl
    | cons source later ih =>
      have head := rowsEqual source (by simp)
      have tail := ih (fun s member => rowsEqual s (by simp [member]))
      unfold edgesOf at tail ⊢
      rw [List.flatMap_cons, List.flatMap_cons, head, tail]
  have same := lift r.states (fun s member =>
    of_decide_eq_true (List.all_eq_true.mp aligned s member))
  simp only [check, AriaJournalFaultRollback.certify, AriaJournalCycleWitness.certify,
    AriaJournalTranscriptProducer.certify, AriaJournalFaultAwareAudit.publish,
    AriaJournalFaultAwareAudit.checkProposal, AriaJournalFaultAwareAudit.checkFaultPolicy,
    checkAudit, same]

/-- Require the emitted graph and every commit to survive certification.
    The usual CLI mode can also return the independently checked full graph. -/
def keepsOnline (native : NativeInput) (p : Publication) : Bool :=
  decide (p.edges = native.online.map WireEdge.edge ∧
    p.commits = native.commits.map WireCommit.row)

theorem kept_online_commits_exact {native : NativeInput} {p : Publication}
    (kept : keepsOnline native p = true) :
    p.edges = native.online.map WireEdge.edge ∧
      p.commits = native.commits.map WireCommit.row :=
  of_decide_eq_true kept

/-- The CLI checks a finite submitted reference. A separate theorem is
    needed to identify that reference with source-language execution. -/
theorem checked_input_preserves_faults (r : Reference) (native : NativeInput)
    {publication : Publication} (accepted : check r native = some publication) :
    (∀ reason : Failure, Path (Erase (graph r.expand)) (.live r.initial) (.observed reason) ↔
      Path (Erase (step publication.edges)) (live r.initial) (fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid (native.full.map WireEdge.edge) publication.edges
        r.observe (AriaJournalTranscriptProducer.proposal r.states
          (native.full.map WireEdge.edge) (native.online.map WireEdge.edge) native.seen
          (native.commits.map WireCommit.row)).rank row) :=
  (AriaJournalFaultRollback.fault_safe_publication accepted).2

def extendReachable (edges : List Edge) (seen : List Nat) : List Nat :=
  let targets := edges.filterMap fun (s, _, t) => if s ∈ seen then some t else none
  targets.foldl (fun known t => known.insert t) seen

private theorem mem_insert_targets (targets seen : List Nat) (t : Nat) :
    t ∈ targets.foldl (fun known targetCode => known.insert targetCode) seen ↔
      t ∈ seen ∨ t ∈ targets := by
  induction targets generalizing seen with
  | nil => simp
  | cons head rest ih =>
    simp only [List.foldl_cons, ih, List.mem_insert_iff, List.mem_cons]
    rw [or_comm (a := t = head), or_assoc]

def reachable (edges : List Edge) (initial : Nat) : Nat → List Nat
  | 0 => [initial]
  | bound + 1 =>
    let seen := reachable edges initial bound
    let next := extendReachable edges seen
    if next.length == seen.length then seen else next

theorem reached_nodes_have_paths (edges : List Edge) (initial bound : Nat) :
    ∀ t ∈ reachable edges initial bound, Path (Erase (step edges)) initial t := by
  induction bound with
  | zero =>
    intro t listed
    have same : t = initial := by simpa [reachable] using listed
    subst t
    exact .refl _
  | succ bound ih =>
    intro t listed
    change t ∈ (if (extendReachable edges (reachable edges initial bound)).length ==
      (reachable edges initial bound).length then reachable edges initial bound
      else extendReachable edges (reachable edges initial bound)) at listed
    split at listed
    · exact ih t listed
    · simp only [extendReachable, mem_insert_targets] at listed
      rcases listed with earlier | discovered
      · exact ih t earlier
      · obtain ⟨⟨source, action, targetCode⟩, raw, targetFound⟩ :=
          List.mem_filterMap.mp discovered
        split at targetFound
        · rename_i ready
          cases targetFound
          exact AriaCycle.path_append (ih source ready) (.cons ⟨action, raw⟩ (.refl _))
        · contradiction

def checkClosed (edges : List Edge) (initial : Nat) (seen : List Nat) : Bool :=
  decide (initial ∈ seen) &&
    edges.all (fun (s, _, t) => decide (s ∈ seen → t ∈ seen))

theorem closed_contains_paths {edges : List Edge} {initial t : Nat} {seen : List Nat}
    (checked : checkClosed edges initial seen = true)
    (path : Path (Erase (step edges)) initial t) : t ∈ seen := by
  simp only [checkClosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  have inside {s v : Nat} (run : Path (Erase (step edges)) s v) (start : s ∈ seen) :
      v ∈ seen := by
    induction run with
    | refl => exact start
    | @cons s m v edge _ next =>
      obtain ⟨action, raw⟩ := edge
      exact next (checked.2 (s, action, m) raw start)
  exact inside path checked.1

structure CheckedOutput where
  publication : Publication
  faults : List Nat
  deriving DecidableEq

def summarize (initial : Nat) (p : Publication) : Option CheckedOutput :=
  let seen := reachable p.edges (live initial) p.edges.length
  if checkClosed p.edges (live initial) seen then
    some ⟨p, (auditVertices []).filter (· ∈ seen)⟩
  else none

private theorem summarized_publication {initial : Nat} {p : Publication} {out : CheckedOutput}
    (summary : summarize initial p = some out) : out.publication = p := by
  by_cases closed : checkClosed p.edges (live initial)
      (reachable p.edges (live initial) p.edges.length) = true
  · have same := summary
    simp [summarize, closed] at same
    exact (congrArg CheckedOutput.publication same).symm
  · simp [summarize, closed] at summary

theorem summarized_fault_exact {initial : Nat} {p : Publication} {out : CheckedOutput}
    (summarized : summarize initial p = some out) (reason : Failure) :
    fault reason ∈ out.faults ↔ Path (Erase (step p.edges)) (live initial) (fault reason) := by
  by_cases checked : checkClosed p.edges (live initial)
      (reachable p.edges (live initial) p.edges.length) = true
  · simp [summarize, checked] at summarized
    subst out
    have listed : fault reason ∈ auditVertices [] := by cases reason <;> decide
    simp only [List.mem_filter, decide_eq_true_eq, listed, true_and]
    exact ⟨reached_nodes_have_paths _ _ _ _, closed_contains_paths checked⟩
  · simp [summarize, checked] at summarized

def CheckedOutput.encode (out : CheckedOutput) : Json :=
  let p := out.publication
  Json.mkObj [
    ("status", toJson (if p.commits.isEmpty then "full" else "reduced")),
    ("edges", toJson (p.edges.map fun (s, a, t) => (⟨s, a, t⟩ : WireEdge))),
    ("commits", toJson (p.commits.map fun r => (⟨r.source, r.chosen, r.targets⟩ : WireCommit))),
    ("faults", toJson out.faults)]

def parseInputs (referenceText nativeText : String) : Except String (Reference × NativeInput) := do
  let referenceJson ← Json.parse referenceText
  let referenceInput ← fromJson? (α := ReferenceInput) referenceJson
  let reference ← decodeReference referenceInput
  let nativeJson ← Json.parse nativeText
  let native ← fromJson? (α := NativeInput) nativeJson
  pure (reference, native)

def run (referenceText nativeText : String) : Except String (Option CheckedOutput) := do
  let (reference, native) ← parseInputs referenceText nativeText
  pure ((check reference native).bind (summarize reference.initial))

/-- The fault codes printed by a successful run are exactly the reachable
    fault categories in the reference from the supplied file. -/
theorem accepted_files_preserve_faults {referenceText nativeText : String}
    {out : CheckedOutput} (accepted : run referenceText nativeText = .ok (some out)) :
    ∃ r native, parseInputs referenceText nativeText = .ok (r, native) ∧
      check r native = some out.publication ∧
      ∀ reason : Failure, fault reason ∈ out.faults ↔
        Path (Erase (graph r.expand)) (.live r.initial) (.observed reason) := by
  unfold run at accepted
  cases parsed : parseInputs referenceText nativeText with
  | error reason => simp [parsed, Bind.bind, Except.bind] at accepted
  | ok pair =>
    obtain ⟨r, native⟩ := pair
    have bound : (check r native).bind (summarize r.initial) = some out := by
      simpa [parsed, Bind.bind, Except.bind, Pure.pure, Except.pure] using accepted
    cases checked : check r native with
    | none => simp [checked] at bound
    | some p =>
      have summary : summarize r.initial p = some out := by simpa [checked] using bound
      have published := summarized_publication summary
      exact ⟨r, native, rfl, published.symm ▸ checked, fun reason =>
        (summarized_fault_exact summary reason).trans
          ((checked_input_preserves_faults r native checked).1 reason).symm⟩

/-- Lift an exact audit of the emitted dispatch rows through native
    execution and require validity of each original online decision.
    The schedule and handler bodies still need their source correspondence. -/
theorem modeled_online_run_exact (r : Reference) (native : NativeInput)
    (select : SelectLayouts) (schedule : Nat → List (Candidate lookup Nat))
    (drained : Nat → Bool) {out : CheckedOutput}
    (rowsExact : checkRows r.states r.expand (batch (nativeDispatch select) schedule drained) = true)
    (checked : check r native = some out.publication)
    (published : summarize r.initial out.publication = some out)
    (kept : keepsOnline native out.publication = true) :
    (∀ reason : Failure, fault reason ∈ out.faults ↔
      Path (Erase (graph (batch referenceDispatch schedule drained))) (.live r.initial)
        (.observed reason)) ∧
    (∀ row ∈ native.commits.map WireCommit.row,
      AriaJournalFaultAwareAudit.CommitValid (native.full.map WireEdge.edge)
        (native.online.map WireEdge.edge) r.observe
        (AriaJournalTranscriptProducer.proposal r.states (native.full.map WireEdge.edge)
          (native.online.map WireEdge.edge) native.seen (native.commits.map WireCommit.row)).rank row) := by
  have modelChecked := (certify_same_rows r native _ rowsExact).trans checked
  rw [batch_exact] at modelChecked
  have verified := (AriaJournalFaultRollback.fault_safe_publication modelChecked).2
  obtain ⟨edges, commits⟩ := kept_online_commits_exact kept
  constructor
  · intro reason
    exact (summarized_fault_exact published reason).trans (verified.1 reason).symm
  · intro row member
    rw [← edges]
    exact verified.2 row (commits.symm ▸ member)

def runStrict (referenceText nativeText : String) : Except String (Option CheckedOutput) := do
  let (r, native) ← parseInputs referenceText nativeText
  pure ((check r native).bind fun p =>
    if keepsOnline native p then summarize r.initial p else none)

theorem strict_files_keep_online {referenceText nativeText : String} {out : CheckedOutput}
    (accepted : runStrict referenceText nativeText = .ok (some out)) :
    ∃ r native, parseInputs referenceText nativeText = .ok (r, native) ∧
      check r native = some out.publication ∧
      summarize r.initial out.publication = some out ∧ keepsOnline native out.publication = true := by
  unfold runStrict at accepted
  cases parsed : parseInputs referenceText nativeText with
  | error reason => simp [parsed, Bind.bind, Except.bind] at accepted
  | ok pair =>
    obtain ⟨r, native⟩ := pair
    cases checked : check r native with
    | none => simp [parsed, checked, Bind.bind, Except.bind, Pure.pure, Except.pure] at accepted
    | some p =>
      by_cases kept : keepsOnline native p = true
      · have summary : summarize r.initial p = some out := by
          simpa [parsed, checked, kept, Bind.bind, Except.bind, Pure.pure, Except.pure] using accepted
        have same := summarized_publication summary
        exact ⟨r, native, rfl, same.symm ▸ checked, same.symm ▸ summary, same.symm ▸ kept⟩
      · simp [parsed, checked, kept, Bind.bind, Except.bind, Pure.pure, Except.pure] at accepted

end AriaJournalAuditCLI

open AriaJournalAuditCLI in
def main (args : List String) : IO UInt32 := do
  let (strict, paths) := match args with
    | "--require-commits" :: rest => (true, rest)
    | _ => (false, args)
  let [referencePath, nativePath] := paths |
    throw (IO.userError "usage: aria-journal-check [--require-commits] reference.json native.json")
  let referenceText ← IO.FS.readFile referencePath
  let nativeText ← IO.FS.readFile nativePath
  match (if strict then runStrict else run) referenceText nativeText with
  | .error reason => throw (IO.userError reason)
  | .ok none =>
    IO.eprintln "Journal audit rejected"
    return 1
  | .ok (some out) =>
    IO.println out.encode.compress
    return 0
