import JournalReadyFrames

namespace AriaJournalAttemptRows

open AriaJournalDispatchSymbols AriaTimedJournalProof AriaJournalReadyFrames

abbrev AttemptRow := List (Frame × List (Outcome Nat))

/-- The expected row gives one complete outcome batch per occurrence,
    in queue order. A lookup failure rejects the entire row. -/
def expected (select : SelectLayouts) (declared : Nat → List (String × Handler lookup Nat))
    (frames : List Frame) : Option AttemptRow :=
  frames.mapM fun frame => (fromSwitch declared frame.slot).map fun handler =>
    (frame, nativeDispatch select handler)

theorem expected_is_reference (select : SelectLayouts)
    (declared : Nat → List (String × Handler lookup Nat)) (frames : List Frame) :
    expected select declared frames =
      frames.mapM (fun frame => (fromDeclarations declared frame.slot).map fun handler =>
        (frame, referenceDispatch handler)) := by
  unfold expected
  have same : (fun frame : Frame => (fromSwitch declared frame.slot).map fun handler =>
      (frame, nativeDispatch select handler)) =
      (fun frame : Frame => (fromDeclarations declared frame.slot).map fun handler =>
        (frame, referenceDispatch handler)) := by
    funext frame
    rw [switch_schedule_entry_exact]
    cases fromDeclarations declared frame.slot <;> simp [dispatch_exact]
  rw [same]

def checkAttempts (states : List Nat) (select : SelectLayouts)
    (declared : Nat → List (String × Handler lookup Nat)) (frames : Nat → List Frame)
    (observed : Nat → AttemptRow) : Bool :=
  states.all fun s => decide (expected select declared (frames s) = some (observed s))

theorem checked_attempt_rows_exact
    (checked : checkAttempts states select declared frames observed = true) (listed : s ∈ states) :
    (frames s).mapM (fun frame => (fromDeclarations declared frame.slot).map fun handler =>
        (frame, referenceDispatch handler)) = some (observed s) := by
  rw [← expected_is_reference select declared]
  exact of_decide_eq_true (List.all_eq_true.mp checked s listed)

def certify (initial : Nat) (states : List Nat)
    (declared : Nat → List (String × Handler lookup Nat)) (frames emitted : Nat → List Frame)
    (observed : Nat → AttemptRow) (drained : Nat → Bool) (select : SelectLayouts)
    (full online : List AriaFinitePor.Edge) (observe : Nat → Nat) (seen : List Nat)
    (rows : List AriaOnlineCommitCertificate.Row) :=
  if checkAttempts states select declared emitted observed then
    AriaJournalReadyFrames.certify initial states declared frames emitted drained select full online
      observe seen rows
  else none

theorem certified_attempts_preserve_faults
    (checked : certify initial states declared frames emitted observed drained select full online
      observe seen rows = some publication) :
    (∀ s ∈ states, (emitted s).mapM (fun frame =>
      (fromDeclarations declared frame.slot).map fun handler =>
        (frame, referenceDispatch handler)) = some (observed s)) ∧
    ((∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph (batch referenceDispatch
      (fun s => ((emitted s).map Frame.slot).filterMap (fromDeclarations declared)) drained)))
      (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid full publication.edges observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row)) := by
  unfold certify at checked
  split at checked
  · rename_i passed
    exact ⟨fun _ listed => checked_attempt_rows_exact passed listed,
      (certified_frames_preserve_faults checked).2⟩
  · contradiction

open AriaFaultAuditCertificate AriaOnlineCommitCertificate AriaFinitePor

/-- Audit ready occurrences, every outcome of each occurrence, and the
    exact submitted online graph and decisions as one check. -/
def checkOnline (initial : Nat) (states : List Nat)
    (declared : Nat → List (String × Handler lookup Nat)) (frames emitted : Nat → List Frame)
    (observed : Nat → AttemptRow) (drained : Nat → Bool) (select : SelectLayouts)
    (full online : List Edge) (observe : Nat → Nat) (seen : List Nat) (rows : List Row) : Bool :=
  certify initial states declared frames emitted observed drained select full online observe seen rows
    == some ⟨online, rows⟩

theorem checked_online_attempts_exact
    (accepted : checkOnline initial states declared frames emitted observed drained select
      full online observe seen rows = true) :
    (∀ s ∈ states, emitted s = frames s ∧
      (frames s).mapM (fun frame =>
        (fromDeclarations declared frame.slot).map fun handler =>
          (frame, referenceDispatch handler)) = some (observed s)) ∧
    (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph (batch referenceDispatch
      (fun s => ((emitted s).map Frame.slot).filterMap (fromDeclarations declared)) drained)))
      (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (step online)) (live initial) (fault reason)) ∧
    (∀ row ∈ rows,
      AriaJournalFaultAwareAudit.CommitValid full online observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row) := by
  have certified : certify initial states declared frames emitted observed drained select
      full online observe seen rows = some ⟨online, rows⟩ := by
    simpa only [checkOnline, beq_iff_eq] using accepted
  have outcomes := certified_attempts_preserve_faults certified
  refine ⟨?_, outcomes.2⟩
  intro s listed
  have framesOK : AriaJournalReadyFrames.checkFrames states frames emitted = true := by
    unfold certify AriaJournalReadyFrames.certify at certified
    split at certified
    · split at certified
      · assumption
      · contradiction
    · contradiction
  have same : frames s = emitted s :=
    of_decide_eq_true (List.all_eq_true.mp framesOK s listed)
  exact ⟨same.symm, by rw [same]; exact outcomes.1 s listed⟩

#print axioms checked_online_attempts_exact

end AriaJournalAttemptRows
