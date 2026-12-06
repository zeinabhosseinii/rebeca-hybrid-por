import CycleProviso

/- Worklist for a single bundle per state identity. Recording a native
   successor can discover it even if the trial is later rejected.
   Only committing a partial expansion adds edges to the proviso graph. -/
namespace AriaWorklist

open AriaCycle

variable {Vertex : Type} [DecidableEq Vertex]

inductive Phase where
  | unseen | queued | expanding | partialDone | fullDone
  deriving DecidableEq

structure Search (Vertex : Type) where
  phase : Vertex → Phase
  explored : Vertex → Vertex → Prop
  committed : Vertex → Vertex → Prop

def WellFormed (search : Search Vertex) : Prop :=
  Acyclic search.committed ∧
  (∀ a b, search.committed a b → search.phase a = .partialDone) ∧
  (∀ a b, search.committed a b → search.explored a b)

def mark (search : Search Vertex) (vertex : Vertex) (phase : Phase) : Search Vertex :=
  { search with phase := fun v => if v = vertex then phase else search.phase v }

def initial (start : Vertex) : Search Vertex :=
  ⟨fun vertex => if vertex = start then .queued else .unseen,
    fun _ _ => False, fun _ _ => False⟩

theorem initial_well_formed (start : Vertex) : WellFormed (initial start) := by
  exact ⟨fun _ _ edge => edge.elim, fun _ _ edge => edge.elim, fun _ _ edge => edge.elim⟩

omit [DecidableEq Vertex] in
theorem no_partial_outgoing
    {search : Search Vertex} (well : WellFormed search)
    {vertex : Vertex} (other : search.phase vertex ≠ .partialDone) :
    ∀ next, ¬ search.committed vertex next :=
  fun next edge => other (well.2.1 vertex next edge)

theorem mark_well_formed {search : Search Vertex} {vertex : Vertex} {phase : Phase}
    (well : WellFormed search) (other : search.phase vertex ≠ .partialDone) :
    WellFormed (mark search vertex phase) := by
  refine ⟨well.1, ?_, well.2.2⟩
  intro a b edge
  have before := well.2.1 a b edge
  have distinct : a ≠ vertex := by
    intro equal
    subst a
    exact other before
  simpa [mark, distinct] using before

def observe (search : Search Vertex) (source target : Vertex) : Search Vertex :=
  { search with explored := fun a b => search.explored a b ∨ (a = source ∧ b = target) }

omit [DecidableEq Vertex] in
theorem observation_preserves {search : Search Vertex} (well : WellFormed search)
    (source target : Vertex) : WellFormed (observe search source target) :=
  ⟨well.1, well.2.1, fun a b edge => Or.inl (well.2.2 a b edge)⟩

def recordOutcome (search : Search Vertex) (source target : Vertex) : Search Vertex :=
  let next := if search.phase target = .unseen then mark search target .queued else search
  observe next source target

theorem outcome_records_observation (search : Search Vertex) (source target : Vertex) :
    (recordOutcome search source target).explored source target := by
  exact Or.inr ⟨rfl, rfl⟩

theorem record_does_not_commit (search : Search Vertex) (source target : Vertex) :
    (recordOutcome search source target).committed = search.committed := by
  simp [recordOutcome, observe, mark]
  split <;> rfl

theorem fresh_outcome_is_queued {search : Search Vertex} {source target : Vertex}
    (fresh : search.phase target = .unseen) :
    (recordOutcome search source target).phase target = .queued := by
  simp [recordOutcome, observe, mark, fresh]

theorem record_well_formed {search : Search Vertex} (well : WellFormed search)
    (source target : Vertex) : WellFormed (recordOutcome search source target) := by
  by_cases fresh : search.phase target = .unseen
  · have other : search.phase target ≠ .partialDone := by simp [fresh]
    have marked := mark_well_formed (phase := .queued) well other
    simpa [recordOutcome, fresh] using observation_preserves marked source target
  · simpa [recordOutcome, fresh] using observation_preserves well source target

-- NEW_STATE has already become queued by the time the C++ proviso is
-- checked. Existing open and finished full targets use the sink case.
def Admits (search : Search Vertex) (source target : Vertex) : Prop :=
  search.phase target = .queued ∨ search.phase target = .fullDone ∨
    (search.phase target = .partialDone ∧ ¬ AriaCond.Path search.committed target source)

omit [DecidableEq Vertex] in
theorem admitted_target_has_no_return_path {search : Search Vertex} {source target : Vertex}
    (well : WellFormed search) (active : search.phase source = .expanding)
    (accepted : Admits search source target) :
    ¬ AriaCond.Path search.committed target source := by
  rcases accepted with queued | full | ⟨_, noReturn⟩
  · apply sink_cannot_reach_source
    · intro equal
      subst target
      rw [active] at queued
      contradiction
    · apply no_partial_outgoing well
      simp [queued]
  · apply sink_cannot_reach_source
    · intro equal
      subst target
      rw [active] at full
      contradiction
    · apply no_partial_outgoing well
      simp [full]
  · exact noReturn

def commitPartial (search : Search Vertex) (source : Vertex) (targets : Vertex → Prop) :
    Search Vertex :=
  { mark search source .partialDone with committed := Added search.committed source targets }

theorem successful_trial_well_formed {search : Search Vertex} {source : Vertex}
    {targets : Vertex → Prop} (well : WellFormed search)
    (active : search.phase source = .expanding)
    (checks : ∀ t, targets t → Admits search source t)
    (recorded : ∀ t, targets t → search.explored source t) :
    WellFormed (commitPartial search source targets) := by
  refine ⟨commit_batch_preserves_acyclicity well.1
    (fun t listed => admitted_target_has_no_return_path well active (checks t listed)), ?_, ?_⟩
  · intro a b edge
    rcases edge with old | ⟨equal, _⟩
    · have preserved := (mark_well_formed (vertex := source) (phase := .partialDone) well
        (by simp [active])).2.1 a b old
      exact preserved
    · subst a
      simp [commitPartial, mark]
  · intro a b edge
    rcases edge with old | ⟨equal, listed⟩
    · exact well.2.2 a b old
    · subst a
      exact recorded b listed

-- Rejection leaves the source in progress and retains already observed
-- successors. A full fallback changes its phase only after it finishes.
inductive WorkStep : Search Vertex → Search Vertex → Prop where
  | record {s : Search Vertex} (source target : Vertex) :
      s.phase source = .expanding → WorkStep s (recordOutcome s source target)
  | pop {s : Search Vertex} (state : Vertex) :
      s.phase state = .queued → WorkStep s (mark s state .expanding)
  | reject {s : Search Vertex} (state : Vertex) :
      s.phase state = .expanding → WorkStep s s
  | full {s : Search Vertex} (state : Vertex) :
      s.phase state = .expanding → WorkStep s (mark s state .fullDone)
  | accept {s : Search Vertex} (state : Vertex) (targets : Vertex → Prop) :
      s.phase state = .expanding → (∀ t, targets t → Admits s state t) →
      (∀ t, targets t → s.explored state t) → WorkStep s (commitPartial s state targets)

theorem work_step_preserves {s t : Search Vertex}
    (well : WellFormed s) (step : WorkStep s t) : WellFormed t := by
  cases step with
  | record source target _ => exact record_well_formed well source target
  | pop _ phase => exact mark_well_formed well (by simp [phase])
  | reject => exact well
  | full _ phase => exact mark_well_formed well (by simp [phase])
  | accept _ _ active checks recorded => exact successful_trial_well_formed well active checks recorded

theorem reachable_worklist_is_well_formed {s t : Search Vertex}
    (well : WellFormed s) (run : AriaCond.Path WorkStep s t) : WellFormed t := by
  induction run with
  | refl => exact well
  | cons step _ ih => exact ih (work_step_preserves well step)

theorem mark_preserves_other_phase {search : Search Vertex} {point changed : Vertex}
    {old new : Phase} (before : search.phase point = old) (different : search.phase changed ≠ old) :
    (mark search changed new).phase point = old := by
  have distinct : point ≠ changed := by
    intro same
    subst point
    exact different before
  simp [mark, distinct, before]

/-- A completed state cannot be requeued or expanded again in this
    single-identity worklist. Discovery updates only unseen states. -/
theorem completed_phase_stable {s t : Search Vertex} {point : Vertex} {phase : Phase}
    (isDone : phase = .partialDone ∨ phase = .fullDone) (done : s.phase point = phase)
    (step : WorkStep s t) : t.phase point = phase := by
  cases step with
  | record source target _ =>
    by_cases fresh : s.phase target = .unseen
    · have different : s.phase target ≠ phase := by rcases isDone with rfl | rfl <;> simp [fresh]
      exact (by simpa [recordOutcome, observe, fresh] using
        (mark_preserves_other_phase (new := .queued) done different))
    · simpa [recordOutcome, observe, fresh] using done
  | pop state queued =>
    apply mark_preserves_other_phase done
    rcases isDone with rfl | rfl <;> simp [queued]
  | reject => exact done
  | full state expanding =>
    apply mark_preserves_other_phase done
    rcases isDone with rfl | rfl <;> simp [expanding]
  | accept state targets expanding _ _ =>
    have different : s.phase state ≠ phase := by rcases isDone with rfl | rfl <;> simp [expanding]
    exact mark_preserves_other_phase (new := .partialDone) done different

theorem completed_phase_stable_along_run {s t : Search Vertex} {point : Vertex} {phase : Phase}
    (isDone : phase = .partialDone ∨ phase = .fullDone) (done : s.phase point = phase)
    (run : AriaCond.Path WorkStep s t) : t.phase point = phase := by
  induction run with
  | refl => exact done
  | cons step _ ih => exact ih (completed_phase_stable isDone done step)

#print axioms record_does_not_commit
#print axioms admitted_target_has_no_return_path
#print axioms reachable_worklist_is_well_formed
#print axioms completed_phase_stable_along_run

end AriaWorklist
