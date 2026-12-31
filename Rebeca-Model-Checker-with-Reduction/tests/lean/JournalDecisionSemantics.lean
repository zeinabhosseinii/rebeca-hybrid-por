import JournalWorklistReplay
namespace AriaDecisionSemantics
open AriaFinitePor AriaFaultAuditCertificate AriaOnlineCommitCertificate
open AriaJournalFaultAwareAudit AriaPorActionSets

def Invisible (full : List Edge) (obs : Nat → Nat) (r : Row) : Prop :=
  ∀ {s a t}, AvoidsSet (step (padded full full)) (fun c => c ∈ r.chosen) r.source s →
    a ∈ r.chosen → step full s a t → view obs s = view obs t

-- Change the property without assuming that omitting actions is invisible
-- under the new observation. Artificial fault loops are stationary.
theorem observation_iff {full reduced : List Edge} {old rank : Nat → Nat} {r : Row}
    (base : CommitValid full reduced old rank r) (obs : Nat → Nat) :
    CommitValid full reduced obs rank r ↔ Invisible full obs r := by
  refine ⟨fun h => h.2.1, fun inv => ⟨?_,inv,base.2.2⟩⟩
  intro bad
  have cert := base.1 bad
  refine ⟨cert.enabled, cert.commuteBack, ?_⟩
  intro s t a path sel e h
  change (s,a,t) ∈ full ++ faultLoops full at e
  rcases List.mem_append.mp e with edge | loop
  · rwa [← inv path sel edge]
  · rwa [loop_is_stationary loop]

theorem visible_refutes {full reduced : List Edge} {obs rank : Nat → Nat} {r : Row}
    {a t : Nat} (chosen : a ∈ r.chosen) (edge : step full r.source a t)
    (diff : view obs r.source ≠ view obs t) :
    ¬ CommitValid full reduced obs rank r :=
  fun h => diff (h.2.1 (.refl _) chosen edge)

-- Separate the native online records from certificate acceptance.
open AriaJournalJavaArraySend AriaNativeReplay AriaNativeAttempts AriaScopes
open AriaJournalReadyFrames AriaJournalTranscriptProducer AriaTimedJournalProof
def extract (ast exhaustive online : String) : Option (List Edge × List Edge × List Row) := do
  let n := rowBudget (trace exhaustive)
  let (states,ready,ref) ← model ast n
  let widths ← branchWidths ast n
  let full := edgesOf states ref
  let (journal,raw) ← reconstruct widths true ready full (trace online)
  return (full,raw,journal.rows)

#print axioms observation_iff
#print axioms visible_refutes

-- Local proof on raw edges. No completed frontier or publication fallback.
theorem local_valid {full raw : List Edge} {rank obs : Nat → Nat}
    {r : Row} {region : List Nat}
    (h : checkDecision (padded full full) raw rank (view obs) r.source
      (.reduced r.chosen region) = true) :
    CommitValid full raw obs rank r := by
  simp only [checkDecision, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun _ => checked_avoid_cert h.1.1 h.1.2, ?_, ?_⟩
  · intro s a t path selected e
    have facts := h.1.2 s (avoids_stays_inside h.1.1 h.1.2 path)
    simp only [checkAvoid, Bool.and_eq_true, List.all_eq_true] at facts
    have same := facts.2 (s,a,t) (outgoing_exact.mpr (List.mem_append_left _ e))
    simpa only [selected, if_true, beq_iff_eq] using same
  · intro a t selected e
    have kept := h.2 (r.source,a,t) (outgoing_exact.mpr (List.mem_append_left _ e))
    simpa only [selected, if_true, decide_eq_true_eq] using kept

#print axioms local_valid
end AriaDecisionSemantics
