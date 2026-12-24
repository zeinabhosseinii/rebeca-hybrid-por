import JournalTranscriptProducer

namespace AriaJournalCycleWitness

open AriaCond AriaOnlineCommitCertificate AriaTimedJournalProof AriaFaultAuditCertificate
open AriaPorSafety AriaFinitePor

abbrev Arc := Nat × Nat

def edge (arcs : List Arc) (s t : Nat) : Prop := (s, t) ∈ arcs

/-- All recorded targets are inside a forward-closed set that excludes the
    committing source. The set may include any additional closed vertices. -/
def checkCover (previous : List Arc) (row : Row) (cover : List Nat) : Bool :=
  decide (row.source ∉ cover) &&
    row.targets.all (fun t => decide (t ∈ cover)) &&
    previous.all (fun (s, t) => decide (s ∈ cover → t ∈ cover))

def checkTranscriptCovers (previous : List Arc) : List Row → List (List Nat) → Bool
  | [], [] => true
  | row :: rows, cover :: covers =>
    checkCover previous row cover && checkTranscriptCovers (previous ++ recorded [row]) rows covers
  | _, _ => false

private theorem path_stays_in_cover (previous : List Arc) (cover : List Nat)
    (closed : ∀ arc ∈ previous, arc.1 ∈ cover → arc.2 ∈ cover)
    {s t : Nat} (path : Path (edge previous) s t) (inside : s ∈ cover) : t ∈ cover := by
  induction path with
  | refl => exact inside
  | @cons s m t step _ next => exact next (closed (s, m) step inside)

theorem covered_batch_acyclic (previous : List Arc) (row : Row) (cover : List Nat)
    (accepted : checkCover previous row cover = true) (prior : AriaCycle.Acyclic (edge previous)) :
    AriaCycle.Acyclic (edge (previous ++ recorded [row])) := by
  simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  have safe : ∀ t, t ∈ row.targets → ¬ Path (edge previous) t row.source := by
    intro t listed path
    exact accepted.1.1 (path_stays_in_cover previous cover accepted.2 path (accepted.1.2 t listed))
  have valid := AriaCycle.commit_batch_preserves_acyclicity prior safe
  have lift {s t : Nat} (step : edge (previous ++ recorded [row]) s t) :
      AriaCycle.Added (edge previous) row.source (· ∈ row.targets) s t := by
    rcases List.mem_append.mp step with old | new
    · exact Or.inl old
    · change (s, t) ∈ row.targets.map (row.source, ·) ++ [] at new
      rw [List.append_nil] at new
      obtain ⟨target, member, equal⟩ := List.mem_map.mp new
      cases equal
      exact Or.inr ⟨rfl, member⟩
  have liftPath {s t : Nat} (path : Path (edge (previous ++ recorded [row])) s t) :
      Path (AriaCycle.Added (edge previous) row.source (· ∈ row.targets)) s t := by
    induction path with
    | refl => exact .refl _
    | cons next _ ih => exact .cons (lift next) ih
  exact fun s t step back => valid s t (lift step) (liftPath back)

theorem covered_transcript_acyclic (rows : List Row) (covers : List (List Nat))
    (previous : List Arc) (prior : AriaCycle.Acyclic (edge previous))
    (accepted : checkTranscriptCovers previous rows covers = true) :
    AriaCycle.Acyclic (edge (previous ++ recorded rows)) := by
  induction rows generalizing previous covers with
  | nil => simpa [recorded] using prior
  | cons row rest ih =>
    cases covers with
    | nil => simp [checkTranscriptCovers] at accepted
    | cons cover more =>
      simp only [checkTranscriptCovers, Bool.and_eq_true] at accepted
      have later := ih more (previous ++ recorded [row])
        (covered_batch_acyclic previous row cover accepted.1 prior) accepted.2
      simpa [recorded, List.append_assoc] using later

def certify (initial : Nat) (states : List Nat) (reference : Expansion Nat)
    (full online : List Edge) (observe : Nat → Nat) (seen : List Nat)
    (rows : List Row) (covers : List (List Nat)) : Option AriaVerifiedJournalResult.Publication :=
  if checkTranscriptCovers [] rows covers then
    AriaJournalTranscriptProducer.certify initial states reference full online observe seen rows
  else none

theorem certified_cycle_and_faults
    (accepted : certify initial states reference full online observe seen rows covers =
      some publication) :
    AriaCycle.Acyclic (edge (recorded rows)) ∧
    (∀ reason : Failure, Path (Erase (graph reference)) (.live initial) (.observed reason) ↔
      Path (Erase (step publication.edges)) (live initial) (fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid full publication.edges observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row) := by
  unfold certify at accepted
  split at accepted
  · rename_i passed
    have empty : AriaCycle.Acyclic (edge []) := by intro _ _ member; cases member
    have acyclic := covered_transcript_acyclic rows covers [] empty passed
    exact ⟨by simpa using acyclic,
      AriaJournalTranscriptProducer.certified_faults_and_commits accepted⟩
  · contradiction

-- The second commit can reach both its target and the prior successor.
example : checkTranscriptCovers [] [⟨1, [9], [2]⟩, ⟨0, [8], [1]⟩]
    [[2], [1, 2]] = true := by decide
example : checkTranscriptCovers [] [⟨1, [9], [2]⟩, ⟨0, [8], [1]⟩]
    [[2], [1]] = false := by decide
example : checkTranscriptCovers [] [⟨1, [9], [2]⟩, ⟨2, [8], [1]⟩]
    [[2], [1, 2]] = false := by decide

end AriaJournalCycleWitness
