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

example (bad : Nat → Prop) :
    (∃ t, Path (Erase (graph commuting)) (.live 0) t ∧ bad (view (fun _ => 0) (encode t))) ↔
     ∃ t, Path (Erase (step proposal.edges)) (live 0) t ∧ bad (view (fun _ => 0) t) :=
  verified_result_exact (show publish proposal = some proposal.edges by decide) bad

end AriaVerifiedJournalResultFixture
