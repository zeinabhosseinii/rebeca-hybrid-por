import JournalDispatchSymbols

namespace AriaJournalReadyFrames

open AriaJournalDispatchSymbols AriaTimedJournalProof

structure Frame where
  slot : Scheduled
  sender : Nat
  payload : List UInt8
  deriving DecidableEq

def checkFrames (states : List Nat) (expected emitted : Nat → List Frame) : Bool :=
  states.all fun s => decide (expected s = emitted s)

theorem checked_occurrence_exact
    (accepted : checkFrames states expected emitted = true) (listed : s ∈ states) (index : Nat) :
    (emitted s)[index]? = (expected s)[index]? := by
  have row : expected s = emitted s := of_decide_eq_true (List.all_eq_true.mp accepted s listed)
  rw [row]

def certify (initial : Nat) (states : List Nat)
    (declared : Nat → List (String × Handler lookup Nat)) (expected emitted : Nat → List Frame)
    (drained : Nat → Bool) (select : SelectLayouts) (full online : List AriaFinitePor.Edge)
    (observe : Nat → Nat) (seen : List Nat) (rows : List AriaOnlineCommitCertificate.Row) :=
  if checkFrames states expected emitted then
    certifyReady initial states declared (fun s => (emitted s).map Frame.slot)
      drained select full online observe seen rows
  else none

theorem certified_frames_preserve_faults
    (accepted : certify initial states declared expected emitted drained select full online observe
      seen rows = some publication) :
    (∀ s ∈ states, ∀ index : Nat, (emitted s)[index]? = (expected s)[index]?) ∧
    ((∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph (batch referenceDispatch
      (fun s => ((emitted s).map Frame.slot).filterMap (fromDeclarations declared)) drained)))
      (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid full publication.edges observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row)) := by
  unfold certify at accepted
  split at accepted
  · rename_i framesOK
    exact ⟨fun _ listed index => checked_occurrence_exact framesOK listed index,
      (certified_ready_preserves_faults accepted).2⟩
  · contradiction

end AriaJournalReadyFrames
