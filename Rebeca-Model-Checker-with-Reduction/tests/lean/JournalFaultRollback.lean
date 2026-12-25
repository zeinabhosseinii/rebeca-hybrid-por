import JournalOrderedEvaluation
import JournalCycleWitness
import JournalTrialCommit
import NativeDynamicReplay

namespace AriaJournalFaultRollback

open AriaJournalOrderedEvaluation AriaTimedJournalProof
open AriaJournalTrialCommit AriaCond AriaPorSafety AriaPorActionSets

variable {Node Action V : Type}

/-- Each attempt either stages an edge or terminates the trial with a
    fault. The successful prefix is private until the entire trial passes. -/
def prepare (chosen : Action → Bool) (allows : Action × Node → Bool)
    (attempts : List (Eval (Action × Node))) : Option (Trial Node Action) :=
  match arguments attempts with
  | .error _ => none
  | .ok staged => some ⟨chosen, staged, allows⟩

theorem any_fault_aborts (attempts : List (Eval V)) (fault : Failure)
    (observed : Except.error fault ∈ attempts) :
    ∃ reason, arguments attempts = .error reason := by
  induction attempts with
  | nil => simp at observed
  | cons first later ih =>
    cases first with
    | error reason => exact ⟨reason, rfl⟩
    | ok value =>
      have member : Except.error fault ∈ later := by simpa using observed
      obtain ⟨reason, stops⟩ := ih member
      exact ⟨reason, by simp [arguments, Bind.bind, Except.bind, stops]⟩

theorem faulting_trial_replays_complete (complete : List (Action × Node))
    (chosen : Action → Bool) (allows : Action × Node → Bool)
    (attempts : List (Eval (Action × Node))) (fault : Failure)
    (observed : Except.error fault ∈ attempts) :
    publish complete (prepare chosen allows attempts) = complete := by
  obtain ⟨_, stops⟩ := any_fault_aborts attempts fault observed
  simp [prepare, stops, publish]

/-- Faulting trials contribute full rows. For other rows the usual
    persistence and cycle conditions are required at publication. -/
theorem rollback_preserves_errors
    (complete : Node → List (Action × Node))
    (chosen : Node → Action → Bool) (allows : Node → Action × Node → Bool)
    (attempts : Node → List (Eval (Action × Node)))
    (bad : Node → Prop) (rank : Node → Nat) (ceiling : Nat)
    (bounded : ∀ s, rank s ≤ ceiling)
    (certificate : ∀ s trial, prepare (chosen s) (allows s) (attempts s) = some trial →
      trial.passes = true → trial.staged = selected (complete s) trial ∧
      PersistentSet (relation complete) bad s (fun a => trial.chosen a = true) ∧
      ∀ a t, (a, t) ∈ trial.staged → rank t < rank s)
    (initial : Node) :
    (∃ t, Path (Erase (relation complete)) initial t ∧ bad t) ↔
      ∃ t, Path (Erase (relation (publishRows complete
        (fun s => prepare (chosen s) (allows s) (attempts s))))) initial t ∧ bad t :=
  checked_batches_preserve_errors complete _ bad rank ceiling bounded certificate initial

/-- The normal verifier stops after the first fault. The separate
    audit continues enumerating the complete reference outcomes. -/
def firstFaultPrefix : List (Eval V) → List (Eval V)
  | [] => []
  | .error reason :: _ => [.error reason]
  | .ok value :: rest => .ok value :: firstFaultPrefix rest

theorem restarted_choice_prefix_exact
    (tree : AriaUntimedReplay.Tree (Eval V)) (values : List (Eval V))
    (restarted : AriaNativeRuntimeInvariants.Emits [⟨0, [tree]⟩] values) :
    firstFaultPrefix values = firstFaultPrefix (AriaUntimedReplay.replay tree) := by
  rw [(AriaNativeDynamicReplay.root_replay_exact tree values).mp restarted]

example : firstFaultPrefix ([.ok 1, .error .numericOverflow, .error .assertion] :
    List (Eval Nat)) = [.ok 1, .error .numericOverflow] := rfl

/-- The fault trace itself cannot be used as evidence for a partial
    commit. A successful audited publication still supplies the native
    cycle, independence and fault-preservation guarantees. -/
def certify (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full online : List AriaFinitePor.Edge) (observe : Nat → Nat) (seen : List Nat)
    (rows : List AriaOnlineCommitCertificate.Row) (covers : List (List Nat))
    (faulted : List Nat) : Option AriaVerifiedJournalResult.Publication :=
  if rows.all (fun row => decide (row.source ∉ faulted)) then
    AriaJournalCycleWitness.certify initial states reference full online observe seen rows covers
  else none

theorem fault_safe_publication
    (accepted : certify initial states reference full online observe seen rows covers faulted =
      some publication) :
    (∀ row ∈ rows, row.source ∉ faulted) ∧
    ((∀ reason : Failure, Path (Erase (graph reference)) (.live initial) (.observed reason) ↔
      Path (Erase (AriaFinitePor.step publication.edges))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid full publication.edges observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row)) := by
  unfold certify at accepted
  split at accepted
  · rename_i passed
    simp only [List.all_eq_true, decide_eq_true_eq] at passed
    exact ⟨passed, (AriaJournalCycleWitness.certified_cycle_and_faults accepted).2⟩
  · contradiction

end AriaJournalFaultRollback
