import VerifiedJournalResult
import FaultAuditCertificateFixture

namespace AriaVerifiedJournalResultFixture

open AriaFaultAuditCertificate AriaFaultAuditCertificateFixture AriaVerifiedJournalResult
open AriaCond AriaPorSafety AriaFinitePor AriaTimedJournalProof

-- State 2 belongs to the reference graph but was never visited online.
def proposal : Proposal where
  edges := retained.filter (fun edge => edge.1 != live 2)
  seen := visited
  commits := [⟨live 0, [1], [live 1]⟩]
  rank := rank
  decision := choice
  ceiling := 1

def publish (p : Proposal) := selectVerified 0 allStates commuting complete (fun _ => 0) p

example : publish proposal = some proposal.edges := by decide
example : publish { proposal with commits := [] } = some complete := by decide
example : publish { proposal with commits := [⟨live 0, [2], [live 1]⟩] } = some complete := by decide
example : publish { proposal with seen := [live 0, live 1, live 3] } = some complete := by decide
example : publish { proposal with edges := proposal.edges.dropLast } = some complete := by decide
example : selectVerified 0 allStates commuting complete.dropLast (fun _ => 0) proposal = none := by decide

-- A log row can have no targets yet still claim a spurious reduction source.
-- The old transcript check alone did not rule that out.
def spuriousSource : Proposal :=
  { proposal with
      seen := proposal.seen ++ [live 100]
      decision := fun s => if s = live 100 then .reduced [1] [s] else proposal.decision s
      commits := proposal.commits ++ [⟨live 100, [1], []⟩] }

example :
    AriaOnlineCommitCertificate.checkTranscript spuriousSource.commits spuriousSource.edges
      spuriousSource.choices spuriousSource.rank = true := by decide

example : publish spuriousSource = some complete := by decide

-- A genuine observation change requires full search even if the steps commute.
example : selectVerified 0 allStates commuting complete id proposal = some complete := by decide

-- A genuine dependency also requires full search even with constant observations.
def nonCommuting : Expansion Nat
  | 2 => [(1, .advance 2)]
  | s => commuting s

example :
    selectVerified 0 allStates nonCommuting (edgesOf allStates nonCommuting) (fun _ => 0) proposal =
      some (edgesOf allStates nonCommuting) := by decide

example (bad : Nat → Prop) :
    (∃ t, Path (Erase (graph commuting)) (.live 0) t ∧ bad (view (fun _ => 0) (encode t))) ↔
     ∃ t, Path (Erase (step proposal.edges)) (live 0) t ∧ bad (view (fun _ => 0) t) :=
  verified_result_exact (show publish proposal = some proposal.edges by decide) bad

def publishAudited (p : Proposal) :=
  publishWithTranscript 0 allStates commuting complete (fun _ => 0) p

example : publishAudited proposal = some ⟨proposal.edges, proposal.commits⟩ := by decide
example : publishAudited spuriousSource = some ⟨complete, []⟩ := by decide
example : publishWithTranscript 0 allStates commuting complete.dropLast (fun _ => 0) proposal =
    none := by decide

example (reason : Failure) :
    Path (Erase (graph commuting)) (.live 0) (.observed reason) ↔
      Path (Erase (step proposal.edges)) (live 0) (fault reason) :=
  (publication_faults_and_decisions
    (show publishAudited proposal = some ⟨proposal.edges, proposal.commits⟩ by decide)).1 reason

example (reason : Failure) :
    Path (Erase (graph commuting)) (.live 0) (.observed reason) ↔
      Path (Erase (step complete)) (live 0) (fault reason) :=
  (publication_faults_and_decisions
    (show publishAudited spuriousSource = some ⟨complete, []⟩ by decide)).1 reason

end AriaVerifiedJournalResultFixture
