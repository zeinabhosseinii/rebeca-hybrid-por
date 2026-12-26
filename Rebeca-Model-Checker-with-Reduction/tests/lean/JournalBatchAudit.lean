import JournalScalarText
import JournalTranscriptProducer

namespace AriaJournalBatchAudit

open AriaScalarAst AriaJournalScalarText AriaFinitePor AriaFaultAuditCertificate
open AriaOnlineCommitCertificate AriaTimedJournalProof AriaVerifiedJournalResult
open AriaJournalTranscriptProducer

structure Handler where
  actor : String
  name : String
  cpp : String
  body : AriaScalarCppText.Statement

def Handler.key (h : Handler) : String × String := (h.actor, h.name)

/-- The caller supplies the dispatch inventory independently of the submitted
    bodies. The checks reject omissions, duplicate keys and extra bodies. -/
def checkHandlers (source : String) (inventory : List (String × String))
    (handlers : List Handler) : Bool :=
  decide (inventory.Nodup ∧ handlers.map Handler.key = inventory) &&
    handlers.all (fun h => check source h.cpp h.actor h.name h.body)

def checkAndCertify (headers : List String) (source : String)
    (inventory : List (String × String)) (handlers : List Handler)
    (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full online : List Edge) (observe : Nat → Nat) (seen : List Nat) (rows : List Row) :
    Option Publication :=
  if !headers.isEmpty && headers.all checkArithmeticHeader &&
      checkHandlers source inventory handlers then
    certify initial states reference full online observe seen rows
  else none

/-- Acceptance covers every key in the supplied inventory and every commit
    in the publication. The expansion and dispatch inventory are inputs. -/
theorem accepted_batch
    (accepted : checkAndCertify headers source inventory handlers initial states reference
      full online observe seen rows = some publication) :
    (headers ≠ [] ∧ ∀ header ∈ headers, checkArithmeticHeader header = true) ∧
    (inventory.Nodup ∧ handlers.map Handler.key = inventory) ∧
    (∀ h ∈ handlers, check source h.cpp h.actor h.name h.body = true) ∧
    (∀ reason : Failure,
      AriaCond.Path (AriaPorSafety.Erase (graph reference)) (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (step publication.edges)) (live initial) (fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid full publication.edges observe
        (proposal states full online seen rows).rank row) := by
  unfold checkAndCertify at accepted
  split at accepted
  · rename_i checks
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, checkHandlers, decide_eq_true_eq] at checks
    exact ⟨checks.1, checks.2.1, checks.2.2, certified_faults_and_commits accepted⟩
  · contradiction

theorem accepted_handler_runs
    (accepted : checkAndCertify headers source inventory handlers initial states reference
      full online observe seen rows = some publication)
    (key : String × String) (declared : key ∈ inventory) :
    ∃ h : Handler, h ∈ handlers ∧ h.key = key ∧
      ∃ names referenceBody,
        AriaScalarRebecaSource.parseHandler source h.actor h.name = some (names, referenceBody) ∧
        ∀ args store, run args referenceBody store = run args (AriaScalarCppText.Statement.lower h.body) store := by
  have batch := accepted_batch accepted
  rw [← batch.2.1.2] at declared
  obtain ⟨h, member, sameKey⟩ := List.mem_map.mp declared
  obtain ⟨names, body, _, _, _, _, parsed, _, _, _, sameRun⟩ :=
    accepted_source_cpp_run (batch.2.2.1 h member)
  exact ⟨h, member, sameKey, names, body, parsed, sameRun⟩

/-- A strict audit confirms the exact submitted graph and transcript. A
    full fallback cannot erase an invalid proposed reduction in this mode. -/
def checkOnlineBatch (headers : List String) (source : String)
    (inventory : List (String × String)) (handlers : List Handler)
    (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full online : List Edge) (observe : Nat → Nat) (seen : List Nat) (rows : List Row) : Bool :=
  checkAndCertify headers source inventory handlers initial states reference
    full online observe seen rows == some ⟨online, rows⟩

theorem accepted_online_batch_exact
    (accepted : checkOnlineBatch headers source inventory handlers initial states reference
      full online observe seen rows = true) :
    (∀ reason : Failure,
      AriaCond.Path (AriaPorSafety.Erase (graph reference)) (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (step online)) (live initial) (fault reason)) ∧
    (∀ row ∈ rows,
      AriaJournalFaultAwareAudit.CommitValid full online observe
        (proposal states full online seen rows).rank row) := by
  have certified : checkAndCertify headers source inventory handlers initial states reference
      full online observe seen rows = some ⟨online, rows⟩ := by
    simpa only [checkOnlineBatch, beq_iff_eq] using accepted
  exact (accepted_batch certified).2.2.2

#print axioms accepted_online_batch_exact
#print axioms accepted_batch
#print axioms accepted_handler_runs

end AriaJournalBatchAudit
