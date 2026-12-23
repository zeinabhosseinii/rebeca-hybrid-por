import VerifiedJournalResult

namespace AriaJournalFaultAwareAudit

open AriaCond (Path)
open AriaPorSafety AriaTimedJournalProof AriaFinitePor AriaFaultAuditCertificate
open AriaVerifiedJournalResult AriaOnlineCommitCertificate

/-- Auxiliary self edges let an omitted terminal fault participate in the
    diamond check. They force the selected action to preserve that exact
    fault, and never get included in the published graph. -/
def faultLoops (full : List Edge) : List Edge :=
  (auditVertices []).flatMap fun fault =>
    (full.map (fun edge => edge.2.1)).eraseDups.map fun action => (fault, action, fault)

def padded (full rows : List Edge) : List Edge := rows ++ faultLoops full

theorem loop_is_stationary {full : List Edge} {s a t : Nat}
    (member : (s, a, t) ∈ faultLoops full) : t = s := by
  obtain ⟨error, _, loop⟩ := List.mem_flatMap.mp member
  obtain ⟨action, _, equal⟩ := List.mem_map.mp loop
  cases equal
  rfl

theorem loop_target_listed {full : List Edge} {states : List Nat} {s a t : Nat}
    (member : (s, a, t) ∈ faultLoops full) : t ∈ auditVertices states := by
  obtain ⟨error, listed, loop⟩ := List.mem_flatMap.mp member
  obtain ⟨action, _, equal⟩ := List.mem_map.mp loop
  cases equal
  simpa [auditVertices] using (List.mem_append_right (states.map live) listed)

theorem padded_paths (full rows : List Edge) (s t : Nat) :
    Path (Erase (step (padded full rows))) s t ↔ Path (Erase (step rows)) s t := by
  constructor
  · intro run
    induction run with
    | refl => exact .refl _
    | cons edge _ tail =>
      obtain ⟨action, memory⟩ := edge
      change _ ∈ rows ++ faultLoops full at memory
      rcases List.mem_append.mp memory with real | artificial
      · exact .cons ⟨action, real⟩ tail
      · rw [loop_is_stationary artificial] at tail
        exact tail
  · intro run
    induction run with
    | refl => exact .refl _
    | cons edge _ tail =>
      obtain ⟨action, real⟩ := edge
      exact .cons ⟨action, List.mem_append_left _ real⟩ tail

def checkFaultPolicy (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full reduced : List Edge) (rank observe : Nat → Nat) (decision : Nat → Decision)
    (ceiling : Nat) : Bool :=
  checkAudit initial states reference full full (fun _ => 0) observe (fun _ => .full) 0 &&
    (auditVertices states).all (fun id => decide (rank id ≤ ceiling)) &&
    check (auditVertices states) (padded full full) (padded full reduced)
      rank (view observe) decision

/-- The fault loops are a proof device. Both sides of the conclusion
    use the original transition systems, with terminal faults. -/
theorem fault_policy_preserves_observations
    (accepted : checkFaultPolicy initial states reference full reduced rank observe decision ceiling = true)
    (bad : Nat → Prop) :
    (∃ t, Path (Erase (graph reference)) (.live initial) t ∧ bad (view observe (encode t))) ↔
      ∃ t, Path (Erase (step reduced)) (live initial) t ∧ bad (view observe t) := by
  simp only [checkFaultPolicy, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨fullOK, bounded⟩, policy⟩ := accepted
  have fullClosed := fullOK
  simp only [checkAudit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at fullClosed
  have closed : ∀ s a t, step (padded full full) s a t → t ∈ auditVertices states := by
    intro s a t edge
    change (s, a, t) ∈ full ++ faultLoops full at edge
    rcases List.mem_append.mp edge with real | artificial
    · exact fullClosed.1.1.2 _ real
    · exact loop_target_listed artificial
  have equivalent := checked_choices_preserve_observations policy ceiling bounded closed bad (live initial)
  exact (accepted_audit_preserves_observations fullOK bad).2.trans
    ((exists_congr fun t => and_congr_left' (padded_paths full full _ t).symm).trans
      (equivalent.trans (exists_congr fun t => and_congr_left' (padded_paths full reduced _ t))))

def checkProposal (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full : List Edge) (observe : Nat → Nat) (p : Proposal) : Bool :=
  checkCompleted initial p.edges p.seen observe (fun _ => false) &&
    p.edges.all (fun edge => decide (edge.1 ∈ p.seen)) &&
    p.seen.all (fun source => decide (source ∈ auditVertices states)) &&
    checkTranscript p.commits p.edges p.choices p.rank &&
    checkFaultPolicy initial states reference full (completeOutside full p.edges p.seen)
      p.rank observe p.atVisited p.ceiling

def publish (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full : List Edge) (observe : Nat → Nat) (p : Proposal) : Option Publication :=
  if checkAudit initial states reference full full (fun _ => 0) observe (fun _ => .full) 0 then
    some (if checkProposal initial states reference full observe p then ⟨p.edges, p.commits⟩
      else ⟨full, []⟩)
  else none

private theorem accepted_proposal_exact
    (accepted : checkProposal initial states reference full observe p = true)
    (bad : Nat → Prop) :
    (∃ t, Path (Erase (graph reference)) (.live initial) t ∧ bad (view observe (encode t))) ↔
      ∃ t, Path (Erase (step p.edges)) (live initial) t ∧ bad (view observe t) := by
  simp only [checkProposal, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨⟨finished, sources⟩, _⟩, _⟩, policy⟩ := accepted
  have reached := fault_policy_preserves_observations policy bad
  simp only [checkCompleted, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at finished
  have paths (t : Nat) :
      Path (Erase (step (completeOutside full p.edges p.seen))) (live initial) t ↔
      Path (Erase (step p.edges)) (live initial) t :=
    completion_keeps_paths full p.edges p.seen
      (fun s a t edge => finished.1.2 (s, a, t) edge
        (of_decide_eq_true (List.all_eq_true.mp sources (s, a, t) edge))) finished.1.1
  exact reached.trans (exists_congr fun t => and_congr_left' (paths t))

theorem published_preserves_observations
    (accepted : publish initial states reference full observe p = some publication)
    (bad : Nat → Prop) :
    (∃ t, Path (Erase (graph reference)) (.live initial) t ∧ bad (view observe (encode t))) ↔
      ∃ t, Path (Erase (step publication.edges)) (live initial) t ∧ bad (view observe t) := by
  unfold publish at accepted
  split at accepted
  · rename_i fullOK
    split at accepted
    · rename_i proposalOK
      cases accepted
      exact accepted_proposal_exact proposalOK bad
    · cases accepted
      exact (accepted_audit_preserves_observations fullOK bad).2
  · contradiction

/-- The selected set can be moved before omitted work, even if the omitted
    work ends in a fault. Every real selected outcome is retained. -/
def CommitValid (full reduced : List Edge) (observe rank : Nat → Nat) (row : Row) : Prop :=
  (∀ bad : Nat → Prop,
    AriaPorActionSets.PersistentSet (step (padded full full)) (fun s => bad (view observe s))
      row.source (fun a => a ∈ row.chosen)) ∧
  (∀ {s a t}, AriaPorActionSets.AvoidsSet (step (padded full full))
    (fun c => c ∈ row.chosen) row.source s → a ∈ row.chosen → step full s a t →
    view observe s = view observe t) ∧
  (∀ {a t}, a ∈ row.chosen → step full row.source a t →
    step reduced row.source a t ∧ rank t < rank row.source)

theorem accepted_commit_valid
    (accepted : checkProposal initial states reference full observe p = true)
    {row : Row} (recorded : row ∈ p.commits) : CommitValid full p.edges observe p.rank row := by
  simp only [checkProposal, Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨_, seenListed⟩, transcript⟩, audit⟩ := accepted
  simp only [checkTranscript, Bool.and_eq_true, decide_eq_true_eq] at transcript
  simp only [checkFaultPolicy, Bool.and_eq_true] at audit
  have recordedChoice : (row.source, row.chosen) ∈ p.choices :=
    transcript.1.1.1 ▸ List.mem_map.mpr ⟨row, recorded, rfl⟩
  have mode : ∃ avoiding, row.source ∈ p.seen ∧
      p.atVisited row.source = .reduced row.chosen avoiding := by
    obtain ⟨s, visited, selected⟩ := List.mem_filterMap.mp recordedChoice
    cases decision : p.decision s with
    | full => simp [decision] at selected
    | reduced chosen avoiding =>
      simp only [decision, Option.some.injEq, Prod.mk.injEq] at selected
      obtain ⟨origin, chosenEq⟩ := selected
      subst s
      subst chosen
      exact ⟨avoiding, visited, by simp [Proposal.atVisited, visited, decision]⟩
  obtain ⟨avoiding, visited, decision⟩ := mode
  have listed := of_decide_eq_true (List.all_eq_true.mp seenListed row.source visited)
  have obligations (bad : Nat → Prop) := checked_decision_obligations audit.2 listed decision bad
  refine ⟨fun bad => (obligations bad).1, ?_, ?_⟩
  · intro s a t path selected edge
    exact (obligations (fun _ => False)).2.1 path selected (List.mem_append_left _ edge)
  · intro a t selected edge
    obtain ⟨kept, decreases⟩ := (obligations (fun _ => False)).2.2 selected
      (List.mem_append_left _ edge)
    change (_, _, _) ∈ completeOutside full p.edges p.seen ++ faultLoops full at kept
    rcases List.mem_append.mp kept with real | artificial
    · simp only [completeOutside, List.mem_append, List.mem_filter, decide_eq_true_eq] at real
      exact ⟨real.resolve_right (fun extra => extra.2 visited), decreases⟩
    · exact False.elim (Nat.lt_irrefl _ (loop_is_stationary artificial ▸ decreases))

private theorem identifies_fault {observe : Nat → Nat} {code : Nat} {reason : Failure} :
    view observe code = fault reason ↔ code = fault reason := by
  by_cases even : code % 2 = 0
  · simp only [view, even, if_true, live, fault]
    omega
  · simp [view, even]

theorem publication_faults_and_commits
    (accepted : publish initial states reference full observe p = some publication) :
    (∀ reason : Failure,
      Path (Erase (graph reference)) (.live initial) (.observed reason) ↔
      Path (Erase (step publication.edges)) (live initial) (fault reason)) ∧
    (∀ row ∈ publication.commits, CommitValid full publication.edges observe p.rank row) := by
  constructor
  · intro reason
    have exactFault := published_preserves_observations accepted (fun code => code = fault reason)
    constructor
    · intro referenceRun
      obtain ⟨target, run, identified⟩ :=
        exactFault.mp ⟨.observed reason, referenceRun, view_fault _ _⟩
      exact (identifies_fault.mp identified) ▸ run
    · intro publishedRun
      obtain ⟨target, run, identified⟩ :=
        exactFault.mpr ⟨fault reason, publishedRun, view_fault _ _⟩
      have same : target = .observed reason := encode_injective (identifies_fault.mp identified)
      exact same ▸ run
  · unfold publish at accepted
    split at accepted
    · split at accepted
      · rename_i proposalOK
        cases accepted
        exact fun _ member => accepted_commit_valid proposalOK member
      · cases accepted
        intro row member
        cases member
    · contradiction

#print axioms publication_faults_and_commits

end AriaJournalFaultAwareAudit
