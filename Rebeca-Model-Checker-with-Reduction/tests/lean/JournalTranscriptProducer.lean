import JournalFaultAwareAudit

namespace AriaJournalTranscriptProducer

open AriaFinitePor AriaOnlineCommitCertificate AriaFaultAuditCertificate
open AriaVerifiedJournalResult AriaTimedJournalProof
open AriaJournalFaultAwareAudit (CommitValid padded)

/-- Extend the closure through one more omitted transition. The final closure
    is checked independently by the policy checker. -/
def omittedClosure (full : List Edge) (chosen : List Nat) (source : Nat) (bound : Nat) :
    List Nat :=
  Nat.rec [source] (fun _ known =>
    (known ++ (full.filterMap fun (s, a, t) =>
      if s ∈ known ∧ a ∉ chosen then some t else none)).eraseDups) bound

/-- Longest recorded path up to the number of vertices. For a cyclic
    transcript the later rank check rejects any invalid decrease. -/
def commitRank (rows : List Row) (vertices : List Nat) : Nat → Nat :=
  let targets := vertices.map fun s =>
    (s, (rows.filter (fun row => row.source == s)).flatMap Row.targets)
  let getRank := fun (ranks : List (Nat × Nat)) (s : Nat) =>
    ((ranks.find? fun entry => entry.1 == s).map Prod.snd).getD 0
  let ranks := Nat.rec [] (fun _ previous =>
    targets.map fun (s, next) => (s, next.foldl (fun best t => max best (getRank previous t + 1)) 0))
    vertices.length
  getRank ranks

/-- Keep the source, action identities and targets from the native records.
    Derive the avoiding sets and rank from the supplied graphs. -/
def proposal (states : List Nat) (full online : List Edge) (seen : List Nat) (rows : List Row) :
    Proposal :=
  let vertices := auditVertices states
  let bound := vertices.length
  let closureEdges := padded full full
  ⟨online, ((rows.map Row.source).filter (· ∈ seen) ++ seen).eraseDups, rows,
    commitRank rows vertices,
    fun source => match rows.find? (fun row => row.source == source) with
      | none => .full
      | some row => .reduced row.chosen (omittedClosure closureEdges row.chosen source bound),
    bound⟩

def certify (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full online : List Edge) (observe : Nat → Nat) (seen : List Nat) (rows : List Row) :
    Option Publication :=
  AriaJournalFaultAwareAudit.publish initial states reference full observe
    (proposal states full online seen rows)

theorem certify_returns_checked_result
    (fullOK : checkAudit initial states reference full full (fun _ => 0) observe
      (fun _ => .full) 0 = true) :
    ∃ publication, certify initial states reference full online observe seen rows = some publication ∧
      (publication = ⟨online, rows⟩ ∨ publication = ⟨full, []⟩) := by
  unfold certify AriaJournalFaultAwareAudit.publish
  rw [if_pos fullOK]
  split
  · exact ⟨_, rfl, Or.inl rfl⟩
  · exact ⟨_, rfl, Or.inr rfl⟩

/-- Even when certificate synthesis fails, a successful answer preserves
    each fault. In the fallback case it has no published reduction rows. -/
theorem certified_faults_and_commits
    (accepted : certify initial states reference full online observe seen rows = some publication) :
    (∀ reason : Failure,
      AriaCond.Path (AriaPorSafety.Erase (graph reference)) (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (step publication.edges)) (live initial) (fault reason)) ∧
    (∀ row ∈ publication.commits,
      CommitValid full publication.edges observe (proposal states full online seen rows).rank row) :=
  AriaJournalFaultAwareAudit.publication_faults_and_commits accepted

/-- Certify the submitted online graph and all of its commit rows exactly. -/
def checkOnline (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full online : List Edge) (observe : Nat → Nat) (seen : List Nat) (rows : List Row) : Bool :=
  certify initial states reference full online observe seen rows == some ⟨online, rows⟩

theorem checked_online_faults_and_commits
    (accepted : checkOnline initial states reference full online observe seen rows = true) :
    (∀ reason : Failure,
      AriaCond.Path (AriaPorSafety.Erase (graph reference)) (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (step online)) (live initial) (fault reason)) ∧
    (∀ row ∈ rows,
      CommitValid full online observe (proposal states full online seen rows).rank row) := by
  have certified : certify initial states reference full online observe seen rows =
      some ⟨online, rows⟩ := by
    simpa only [checkOnline, beq_iff_eq] using accepted
  exact certified_faults_and_commits certified

/-- Complete explicitly identified frontier states from the audited full
    graph. A frontier state must have no recorded outgoing edge or commit.
    Exact online checking still validates every retained and added edge. -/
def completeFrontier (full recordedEdges : List Edge) (rows : List Row)
    (frontier : List Nat) : Option (List Edge) :=
  if frontier.all (fun source =>
      !recordedEdges.any (fun edge => edge.1 == source) &&
      !rows.any (fun row => row.source == source)) then
    some (recordedEdges ++ full.filter (fun edge => decide (edge.1 ∈ frontier)))
  else none

/-- The append cannot change any outgoing row carrying a recorded decision. -/
theorem completed_frontier_keeps_commit_edges
    (completed : completeFrontier full recordedEdges rows frontier = some online)
    (member : row ∈ rows) :
    online.filter (fun edge => edge.1 == row.source) =
      recordedEdges.filter (fun edge => edge.1 == row.source) := by
  unfold completeFrontier at completed
  split at completed
  · rename_i eligible
    cases completed
    have outside : row.source ∉ frontier := by
      intro inside
      have rule := List.all_eq_true.mp eligible row.source inside
      have existsRow : rows.any (fun item => item.source == row.source) = true :=
        List.any_eq_true.mpr ⟨row, member, by simp⟩
      simp [existsRow] at rule
    rw [List.filter_append]
    have empty : (full.filter (fun edge => decide (edge.1 ∈ frontier))).filter
        (fun edge => edge.1 == row.source) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro edge added
      have inner := List.mem_filter.mp (List.mem_filter.mp added).1
      have source := beq_iff_eq.mp (List.mem_filter.mp added).2
      exact outside (source ▸ of_decide_eq_true inner.2)
    simp [empty]
  · contradiction

theorem completed_frontier_preserves_recordedEdges_and_faults
    (completed : completeFrontier full recordedEdges rows frontier = some online)
    (checked : checkOnline initial states reference full online observe seen rows = true) :
    (∀ edge ∈ recordedEdges, edge ∈ online) ∧
    (∀ reason : Failure,
      AriaCond.Path (AriaPorSafety.Erase (graph reference)) (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (step online)) (live initial) (fault reason)) ∧
    (∀ row ∈ rows,
      online.filter (fun edge => edge.1 == row.source) =
        recordedEdges.filter (fun edge => edge.1 == row.source) ∧
      CommitValid full online observe (proposal states full online seen rows).rank row) := by
  have audit := checked_online_faults_and_commits checked
  refine ⟨?_, audit.1, fun row member =>
    ⟨completed_frontier_keeps_commit_edges completed member, audit.2 row member⟩⟩
  unfold completeFrontier at completed
  split at completed
  · cases completed
    exact fun _ member => List.mem_append_left _ member
  · contradiction

end AriaJournalTranscriptProducer
