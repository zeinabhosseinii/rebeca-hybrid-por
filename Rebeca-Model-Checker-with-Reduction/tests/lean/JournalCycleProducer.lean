import JournalCycleWitness

namespace AriaCycleProducer
open AriaJournalCycleWitness AriaOnlineCommitCertificate

-- Successful (returns false) paths through closesPartialCycle.
-- Stack top is the list head; the vector suffix is therefore reversed.
def outgoing (arcs : List Arc) (s : Nat) :=
  ((arcs.filter fun e => e.1 == s).map Prod.snd).reverse

inductive Scan (arcs : List Arc) (src : Nat) :
    List Nat → List Nat → List Nat → Prop where
  | stop : Scan arcs src [] visited visited
  | skip : s ≠ src → s ∈ visited → Scan arcs src todo visited final →
      Scan arcs src (s::todo) visited final
  | push : s ≠ src → s ∉ visited →
      Scan arcs src (outgoing arcs s ++ todo) (s::visited) final →
      Scan arcs src (s::todo) visited final

theorem scan_sound (run : Scan arcs src todo visited final)
    (safe : src ∉ visited)
    (inv : ∀ e ∈ arcs, e.1 ∈ visited → e.2 ∈ visited ∨ e.2 ∈ todo) :
    src ∉ final ∧ (∀ x ∈ visited ++ todo, x ∈ final) ∧
    (∀ e ∈ arcs, e.1 ∈ final → e.2 ∈ final) := by
  induction run with
  | stop => simpa using And.intro safe (And.intro (show ∀ x ∈ visited, x ∈ visited from fun _ h => h) inv)
  | @skip s seen rest last ne mem _ ih =>
    have h := ih safe (by
      intro e he old
      rcases inv e he old with hit | pending
      · exact .inl hit
      rcases List.mem_cons.mp pending with eq | tail
      · exact .inl (eq.symm ▸ mem)
      · exact .inr tail)
    refine ⟨h.1, ?_, h.2.2⟩
    intro x hx
    apply h.2.1
    simp only [List.mem_append,List.mem_cons] at hx ⊢
    rcases hx with a | rfl | b
    · exact .inl a
    · exact .inl mem
    · exact .inr b
  | @push s seen rest last ne _ _ ih =>
    have h := ih (by simp [Ne.symm ne, safe]) (by
      intro e he old
      rcases List.mem_cons.mp old with eq | prev
      · apply Or.inr
        apply List.mem_append.mpr
        exact .inl (List.mem_reverse.mpr (List.mem_map.mpr
          ⟨e, List.mem_filter.mpr ⟨he,beq_iff_eq.mpr eq⟩,rfl⟩))
      · have p := inv e he prev
        simp only [List.mem_cons,List.mem_append] at p ⊢
        exact p.elim (fun a => .inl (.inr a)) (fun tail => Or.elim tail (fun b => .inl (.inl b)) (fun c => .inr (.inr c))))
    refine ⟨h.1, ?_, h.2.2⟩
    intro x hx
    apply h.2.1
    simp only [List.mem_append,List.mem_cons] at hx ⊢
    exact hx.elim (fun a => .inl (.inr a)) (fun tail => Or.elim tail (fun b => .inl (.inl b)) (fun c => .inr (.inr c)))

-- Previously unseen trial states have no earlier outgoing edges.
inductive Trial (arcs : List Arc) (src t : Nat) : List Nat → Prop where
  | existing : Scan arcs src [t] [] seen → Trial arcs src t seen
  | fresh : t ≠ src → (∀ e ∈ arcs, e.1 ≠ t) → Trial arcs src t [t]

theorem trial_sound (h : Trial arcs src t seen) :
    src ∉ seen ∧ t ∈ seen ∧ (∀ e ∈ arcs, e.1 ∈ seen → e.2 ∈ seen) := by
  cases h with
  | existing run =>
    have p := scan_sound run (by simp) (by simp)
    exact ⟨p.1,p.2.1 t (by simp),p.2.2⟩
  | fresh ne no =>
    refine ⟨by simp [Ne.symm ne],by simp,?_⟩
    intro e mem inside
    exact (no e mem (by simpa using inside)).elim

def unionCover (r : Row) (seen : Nat → List Nat) := r.targets.flatMap seen

theorem produced_cover (arcs : List Arc) (r : Row) (seen : Nat → List Nat)
    (trials : ∀ t ∈ r.targets, Trial arcs r.source t (seen t)) :
    checkCover arcs r (unionCover r seen) = true := by
  simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    obtain ⟨t,mem,bad⟩ := List.mem_flatMap.mp h
    exact (trial_sound (trials t mem)).1 bad
  · intro t mem
    exact List.mem_flatMap.mpr ⟨t,mem,(trial_sound (trials t mem)).2.1⟩
  · intro e he h
    obtain ⟨t,mem,inside⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨t,mem,(trial_sound (trials t mem)).2.2 e he inside⟩

theorem commit_acyclic (arcs : List Arc) (r : Row) (seen : Nat → List Nat)
    (prior : AriaCycle.Acyclic (edge arcs))
    (trials : ∀ t ∈ r.targets, Trial arcs r.source t (seen t)) :
    AriaCycle.Acyclic (edge (arcs ++ recorded [r])) :=
  covered_batch_acyclic arcs r _ (produced_cover arcs r seen trials) prior

#print axioms commit_acyclic

inductive Commits : List Arc → List Row → List (List Nat) → Prop where
  | stop : Commits arcs [] []
  | add (seen : Nat → List Nat)
      (trials : ∀ t ∈ r.targets, Trial arcs r.source t (seen t))
      (tail : Commits (arcs ++ recorded [r]) rows covers) :
      Commits arcs (r::rows) (unionCover r seen :: covers)

theorem produces (run : Commits arcs rows covers) :
    checkTranscriptCovers arcs rows covers = true := by
  induction run with
  | stop => rfl
  | add seen trials _ ih =>
    exact Bool.and_eq_true_iff.mpr ⟨produced_cover _ _ seen trials,ih⟩

theorem all_commits (run : Commits [] rows covers) :
    AriaCycle.Acyclic (edge (recorded rows)) := by
  exact covered_transcript_acyclic rows covers [] (by
    intro s t h
    simp [edge] at h) (produces run)

#print axioms all_commits
end AriaCycleProducer
