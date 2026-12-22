import FaultAuditCertificate
import OnlineCommitCertificate

namespace AriaVerifiedJournalResult

open AriaCond AriaPorSafety AriaFinitePor AriaTimedJournalProof AriaFaultAuditCertificate
open AriaOnlineCommitCertificate

structure Proposal where
  edges : List Edge
  seen : List Nat
  commits : List Row
  rank : Nat → Nat
  decision : Nat → Decision
  ceiling : Nat

def Proposal.atVisited (p : Proposal) (node : Nat) : Decision :=
  if node ∈ p.seen then p.decision node else .full

def Proposal.choices (p : Proposal) : List (Nat × List Nat) :=
  p.seen.filterMap fun node =>
    match p.decision node with
    | .full => none
    | .reduced chosen _ => some (node, chosen)

def checkProposal (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full : List Edge) (observe : Nat → Nat) (p : Proposal) : Bool :=
  checkCompleted initial p.edges p.seen observe (fun _ => false) &&
    p.edges.all (fun edge => decide (edge.1 ∈ p.seen)) &&
    p.seen.all (fun source => decide (source ∈ auditVertices states)) &&
    checkTranscript p.commits p.edges p.choices p.rank &&
    checkAudit initial states reference full (completeOutside full p.edges p.seen)
      p.rank observe p.atVisited p.ceiling

/-- Publication requires an independently checked full expansion. A failed
    proposal falls back to those full rows. Failure of the full audit rejects
    both possible outputs. -/
def selectVerified (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full : List Edge) (observe : Nat → Nat) (p : Proposal) : Option (List Edge) :=
  if checkAudit initial states reference full full (fun _ => 0) observe (fun _ => .full) 0 then
    some (if checkProposal initial states reference full observe p then p.edges else full)
  else none

theorem accepted_proposal_exact
    (accepted : checkProposal initial states reference full observe p = true)
    (bad : Nat → Prop) :
    (∃ t, Path (Erase (graph reference)) (.live initial) t ∧ bad (view observe (encode t))) ↔
      ∃ t, Path (Erase (step p.edges)) (live initial) t ∧ bad (view observe t) := by
  simp only [checkProposal, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨⟨finished, sources⟩, _⟩, _⟩, policy⟩ := accepted
  have reached := (accepted_audit_preserves_observations policy bad).2
  simp only [checkCompleted, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at finished
  have paths (t : Nat) :
      Path (Erase (step (completeOutside full p.edges p.seen))) (live initial) t ↔
      Path (Erase (step p.edges)) (live initial) t :=
    completion_keeps_paths full p.edges p.seen
      (fun s a t edge => finished.1.2 (s, a, t) edge
        (of_decide_eq_true (List.all_eq_true.mp sources (s, a, t) edge))) finished.1.1
  constructor
  · intro witness
    obtain ⟨t, run, observed⟩ := reached.mp witness
    exact ⟨t, (paths t).mp run, observed⟩
  · rintro ⟨t, run, observed⟩
    exact reached.mpr ⟨t, (paths t).mpr run, observed⟩

theorem accepted_proposal_has_acyclic_commits
    (accepted : checkProposal initial states reference full observe p = true) :
    AriaCycle.Acyclic (fun s t => (s, t) ∈ committed p.edges (p.choices.map Prod.fst)) := by
  simp only [checkProposal, Bool.and_eq_true] at accepted
  exact checked_partial_acyclic accepted.1.2

theorem verified_result_exact
    (accepted : selectVerified initial states reference full observe p = some published)
    (bad : Nat → Prop) :
    (∃ t, Path (Erase (graph reference)) (.live initial) t ∧ bad (view observe (encode t))) ↔
      ∃ t, Path (Erase (step published)) (live initial) t ∧ bad (view observe t) := by
  unfold selectVerified at accepted
  split at accepted
  · rename_i fullOK
    split at accepted
    · rename_i proposalOK
      cases accepted
      exact accepted_proposal_exact proposalOK bad
    · cases accepted
      exact (accepted_audit_preserves_observations fullOK bad).2
  · contradiction

/-- The selected actions in each accepted commit satisfy the persistence
    and visibility conditions against the independently enumerated reference.
    Coverage concerns the online edges themselves, including at the boundary
    where full rows are used for states outside the online exploration. -/
theorem accepted_proposal_commit_valid
    (accepted : checkProposal initial states reference full observe p = true)
    {row : Row} (recordedRow : row ∈ p.commits) (bad : Nat → Prop) :
    let referenceEdges := edgesOf states reference
    AriaPorActionSets.PersistentSet (step referenceEdges) (fun s => bad (view observe s))
      row.source (fun a => a ∈ row.chosen) ∧
    (∀ {s a t}, AriaPorActionSets.AvoidsSet (step referenceEdges) (fun c => c ∈ row.chosen)
      row.source s → a ∈ row.chosen → step referenceEdges s a t → view observe s = view observe t) ∧
    (∀ {a t}, a ∈ row.chosen → step referenceEdges row.source a t →
      step p.edges row.source a t ∧ p.rank t < p.rank row.source) := by
  simp only [checkProposal, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨_, seenListed⟩, transcript⟩, audit⟩ := accepted
  simp only [checkTranscript, Bool.and_eq_true, decide_eq_true_eq] at transcript
  simp only [checkAudit, Bool.and_eq_true, decide_eq_true_eq] at audit
  obtain ⟨⟨⟨⟨_, exactFull⟩, _⟩, _⟩, policy⟩ := audit
  have rowChoice : ∀ r ∈ p.commits, ∃ avoiding,
      r.source ∈ p.seen ∧ p.atVisited r.source = .reduced r.chosen avoiding := by
    intro r recorded
    have listed : (r.source, r.chosen) ∈ p.choices :=
      transcript.1.1.1 ▸ List.mem_map.mpr ⟨r, recorded, rfl⟩
    obtain ⟨s, visited, selected⟩ := List.mem_filterMap.mp listed
    cases mode : p.decision s with
    | full => simp [mode] at selected
    | reduced chosen avoiding =>
      simp only [mode, Option.some.injEq, Prod.mk.injEq] at selected
      obtain ⟨origin, chosenEq⟩ := selected
      subst s
      subst chosen
      exact ⟨avoiding, visited, by simp [Proposal.atVisited, visited, mode]⟩
  have aligned : p.commits.all (matchesDecision (auditVertices states) p.atVisited) = true := by
    apply List.all_eq_true.mpr
    intro r recorded
    obtain ⟨_, visited, mode⟩ := rowChoice r recorded
    have listed := of_decide_eq_true (List.all_eq_true.mp seenListed r.source visited)
    simp [matchesDecision, mode, listed]
  obtain ⟨persistent, invisible, retained⟩ :=
    checked_native_commit_obligations policy aligned recordedRow bad
  obtain ⟨_, visited, _⟩ := rowChoice row recordedRow
  subst full
  refine ⟨persistent, invisible, ?_⟩
  intro a t selected edge
  obtain ⟨kept, decreases⟩ := retained selected edge
  simp only [completeOutside, step, List.mem_append, List.mem_filter, decide_eq_true_eq] at kept
  exact ⟨kept.resolve_right (fun extra => extra.2 visited), decreases⟩

#print axioms accepted_proposal_commit_valid

/-- Check modeled native expansion, while stating the result in terms of
    the unrestricted reference handler relation. -/
theorem verified_dispatch_result_exact
    (schedule : Nat → List (Candidate lookup Nat)) (drained : Nat → Bool)
    (select : SelectLayouts)
    (accepted : selectVerified initial states (batch (nativeDispatch select) schedule drained)
        full observe p = some published)
    (bad : Nat → Prop) :
    (∃ t, Path (Erase (graph (batch referenceDispatch schedule drained))) (.live initial) t ∧
        bad (view observe (encode t))) ↔
      ∃ t, Path (Erase (step published)) (live initial) t ∧ bad (view observe t) := by
  rw [batch_exact select schedule drained] at accepted
  exact verified_result_exact accepted bad

structure Publication where
  edges : List Edge
  commits : List Row
  deriving DecidableEq

/-- Publish decisions with their graph. Full fallback discards the entire
    rejected commit transcript, including rows that could pass in isolation. -/
def publishWithTranscript (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full : List Edge) (observe : Nat → Nat) (p : Proposal) : Option Publication :=
  if checkAudit initial states reference full full (fun _ => 0) observe (fun _ => .full) 0 then
    some (if checkProposal initial states reference full observe p then ⟨p.edges, p.commits⟩
      else ⟨full, []⟩)
  else none

theorem publication_projects :
    (publishWithTranscript initial states reference full observe p).map Publication.edges =
      selectVerified initial states reference full observe p := by
  unfold publishWithTranscript selectVerified
  split
  · split <;> rfl
  · rfl

private theorem viewed_fault {observe : Nat → Nat} {code : Nat} {reason : Failure} :
    view observe code = fault reason ↔ code = fault reason := by
  by_cases even : code % 2 = 0
  · simp only [view, even, if_true, live, fault]
    omega
  · simp [view, even]

private theorem decoded_fault {t : Vertex Nat} {reason : Failure} :
    encode t = fault reason ↔ t = .observed reason := by
  exact ⟨fun h => AriaFaultAuditCertificate.encode_injective h, fun h => h ▸ rfl⟩

/-- One successful publication supplies both the fault theorem and a proof
    for every decision it publishes. The reference enumerator is explicit. -/
theorem publication_faults_and_decisions
    (accepted : publishWithTranscript initial states reference full observe p = some publication) :
    (∀ reason : Failure,
      Path (Erase (graph reference)) (.live initial) (.observed reason) ↔
      Path (Erase (step publication.edges)) (live initial) (fault reason)) ∧
    (∀ row ∈ publication.commits,
      let referenceEdges := edgesOf states reference
      (∀ bad : Nat → Prop,
        AriaPorActionSets.PersistentSet (step referenceEdges) (fun s => bad (view observe s))
          row.source (fun a => a ∈ row.chosen)) ∧
      (∀ {s a t}, AriaPorActionSets.AvoidsSet (step referenceEdges)
        (fun c => c ∈ row.chosen) row.source s → a ∈ row.chosen →
        step referenceEdges s a t → view observe s = view observe t) ∧
      (∀ {a t}, a ∈ row.chosen → step referenceEdges row.source a t →
        step publication.edges row.source a t ∧ p.rank t < p.rank row.source)) := by
  have edgesPublished : selectVerified initial states reference full observe p = some publication.edges := by
    rw [← publication_projects, accepted]
    rfl
  constructor
  · intro reason
    have exactFault := verified_result_exact edgesPublished (fun code => code = fault reason)
    constructor
    · intro referenceRun
      obtain ⟨target, run, identified⟩ :=
        exactFault.mp ⟨.observed reason, referenceRun, viewed_fault.mpr rfl⟩
      exact (viewed_fault.mp identified) ▸ run
    · intro emittedRun
      obtain ⟨target, run, identified⟩ :=
        exactFault.mpr ⟨fault reason, emittedRun, viewed_fault.mpr rfl⟩
      exact (decoded_fault.mp (viewed_fault.mp identified)) ▸ run
  · unfold publishWithTranscript at accepted
    split at accepted
    · split at accepted
      · rename_i proposalOK
        cases accepted
        intro row member
        have conditions := accepted_proposal_commit_valid proposalOK member (fun _ => False)
        exact ⟨fun bad => (accepted_proposal_commit_valid proposalOK member bad).1, conditions.2⟩
      · cases accepted
        intro row member
        cases member
    · contradiction

theorem publication_dispatch_faults_exact
    (schedule : Nat → List (Candidate lookup Nat)) (drained : Nat → Bool)
    (select : SelectLayouts)
    (accepted : publishWithTranscript initial states (batch (nativeDispatch select) schedule drained)
        full observe p = some publication) (reason : Failure) :
    Path (Erase (graph (batch referenceDispatch schedule drained))) (.live initial) (.observed reason) ↔
      Path (Erase (step publication.edges)) (live initial) (fault reason) := by
  rw [batch_exact select schedule drained] at accepted
  exact (publication_faults_and_decisions accepted).1 reason

#print axioms publication_faults_and_decisions
#print axioms verified_dispatch_result_exact

end AriaVerifiedJournalResult
