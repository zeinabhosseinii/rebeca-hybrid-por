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
  obtain ⟨⟨⟨finished, sources⟩, _⟩, policy⟩ := accepted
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

#print axioms verified_dispatch_result_exact

end AriaVerifiedJournalResult
