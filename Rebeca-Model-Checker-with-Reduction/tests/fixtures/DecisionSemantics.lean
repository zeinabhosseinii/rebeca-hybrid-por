import JournalDecisionSemantics
namespace DecisionSemanticsTest
open AriaDecisionSemantics AriaFinitePor AriaJournalFaultAwareAudit AriaOnlineCommitCertificate
def data := extract (include_str "Model.json") (include_str "full.scoped") (include_str "online.scoped")
def d := data.get (by native_decide)
open AriaJournalTranscriptProducer AriaFaultAuditCertificate
def rank := commitRank d.2.2 (auditVertices (List.range 12))
def region (r : Row) := omittedClosure (padded d.1 d.1) r.chosen r.source 24
def valid (obs : Nat → Nat) (r : Row) :=
  checkDecision (padded d.1 d.1) d.2.1 rank (view obs) r.source (.reduced r.chosen (region r))

example : d.2.2.length = 3 := by native_decide
theorem fault_only : ∀ r ∈ d.2.2, CommitValid d.1 d.2.1 (fun _ => 0) rank r := by
  have tested : d.2.2.all (valid (fun _ => 0)) = true := by native_decide
  intro r hr
  exact local_valid (region := region r) (List.all_eq_true.mp tested r hr)

-- A property distinguishing the first retained successor from the source.
def distinguish (i : Nat) := if i == 5 then 1 else 0
theorem first_visible (anyRank : Nat → Nat) :
    ∃ r ∈ d.2.2, ¬ CommitValid d.1 d.2.1 distinguish anyRank r := by
  refine ⟨⟨2,[2,3],[10,12]⟩, by native_decide, ?_⟩
  apply visible_refutes (a := 2) (t := 10)
  · decide
  · change (2,2,10) ∈ d.1
    native_decide
  · decide
end DecisionSemanticsTest
