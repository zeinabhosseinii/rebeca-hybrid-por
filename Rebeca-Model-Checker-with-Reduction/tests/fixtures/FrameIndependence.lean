import JournalFrameIndependence
namespace FrameTest
open AriaFrame AriaDecisionSemantics AriaJournalFaultAwareAudit AriaOnlineCommitCertificate
open AriaJournalTranscriptProducer AriaFaultAuditCertificate
def data := extract (include_str "Model.json") (include_str "full.scoped") (include_str "online.scoped")
def d := data.get (by native_decide)
def rank := commitRank d.2.2 (auditVertices (List.range 12))

-- Three external configurations: both messages pending, only the failing
-- message left, and the shared terminal assertion vertex.
def embed (first second w : Nat) := if w = 0 then first else if w = 1 then second else 1
def frame (r : Row) : Frame :=
  let env := [(0,4,1),(0,5,2),(1,5,2)] ++
    (([1,2,3,4,5].filter fun a => !r.chosen.contains a).map fun a => (2,a,2))
  let branches := if r.source = 2 then [(2,embed 10 16),(3,embed 12 18)]
    else [(if r.source = 12 then 2 else 3,embed 20 22)]
  ⟨[0,1,2],embed r.source (r.source+6),branches,env,0⟩

theorem factored : ∀ r ∈ d.2.2, Factors (frame r) d.1 r (fun _ => 0) := by
  unfold Factors
  native_decide

theorem every : ∀ r ∈ d.2.2, CommitValid d.1 d.2.1 (fun _ => 0) rank r := by
  have kept : ∀ r ∈ d.2.2, ∀ b ∈ (frame r).branches,
      (r.source,b.1,b.2 (frame r).root) ∈ d.2.1 ∧ rank (b.2 (frame r).root) < rank r.source := by
    native_decide
  exact fun r hr => valid (factored r hr) (kept r hr)

example : d.2.2.length = 3 := by native_decide

open AriaFinitePor AriaCond AriaPorSafety
def seen := 0 :: d.2.1.map (fun e => e.2.2)
def depth (s : Nat) := if s = 2 then 2 else if s = 10 || s = 12 then 1 else 0
theorem error_equivalence (bad : Nat → Prop) :
    (∃ t, Path (Erase (step d.1)) 0 t ∧ bad (view (fun _ => 0) t)) ↔
    (∃ t, Path (Erase (step d.2.1)) 0 t ∧ bad (view (fun _ => 0) t)) := by
  apply preserve (rows := d.2.2) (seen := seen) (rank := depth) (ceiling := 2)
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · intro s
    unfold depth
    split
    · decide
    · split <;> decide
  · have kept : ∀ r ∈ d.2.2, ∀ b ∈ (frame r).branches,
        (r.source,b.1,b.2 (frame r).root) ∈ d.2.1 ∧ depth (b.2 (frame r).root) < depth r.source := by
      native_decide
    exact fun r hr => ⟨frame r,factored r hr,kept r hr⟩

-- Remove the assertion branch after one selected tick. The external
-- transition table must no longer factor, even though the tick still runs.
example : ¬ Factors (frame ⟨2,[2,3],[10,12]⟩)
    (d.1.erase (10,5,1)) ⟨2,[2,3],[10,12]⟩ (fun _ => 0) := by
  unfold Factors
  native_decide
end FrameTest
