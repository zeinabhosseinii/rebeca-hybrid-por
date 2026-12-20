import PorActionSets

namespace AriaSchedulingPriorityGate

open AriaCond AriaPorSafety AriaPorActionSets

variable {S A : Type}

def bestPriority : List Int → Int
  | [] => 2147483647
  | priority :: rest => min priority (bestPriority rest)

theorem best_le_member {table : List Int} {p : Int} (listed : p ∈ table) :
    bestPriority table ≤ p := by
  induction table with
  | nil => simp at listed
  | cons x xs ih =>
    rcases List.mem_cons.mp listed with rfl | tail
    · simp only [bestPriority]
      omega
    · have lower := ih tail
      simp only [bestPriority]
      omega

def scheduled (step : Transition S A) (priority : A → Int) : Transition S A :=
  fun s a t => step s a t ∧ ∀ b u, step s b u → priority a ≤ priority b

private theorem at_floor
    (covered : ∀ {s a t}, step s a t → floor ≤ priority a)
    (edge : step s a t) (rank : priority a = floor) :
    scheduled step priority s a t :=
  ⟨edge, fun _ _ competing => rank ▸ covered competing⟩

private theorem erasable_schedule
    (path : AvoidsSet (scheduled step priority) chosen s t) :
    AvoidsSet step chosen s t := by
  induction path with
  | refl => exact .refl _
  | snoc _ omitted edge ih => exact .snoc ih omitted edge.1

/-- A persistent set of globally strongest actions stays persistent after the
    scheduler filters by priority. In the swapped order the omitted action is
    also strongest, since it was scheduled beside an enabled strongest action. -/
theorem persistent_at_floor
    (cert : PersistentSet step bad initial chosen)
    (covered : ∀ {s a t}, step s a t → floor ≤ priority a)
    (selectedRank : ∀ a, chosen a → priority a = floor) :
    PersistentSet (scheduled step priority) bad initial chosen where
  enabled path := by
    obtain ⟨a, t, keep, edge⟩ := cert.enabled (erasable_schedule path)
    exact ⟨a, t, keep, at_floor covered edge (selectedRank a keep)⟩
  commuteBack {s t finish a c} path omitted keep other selected := by
    have unscheduled := erasable_schedule path
    obtain ⟨w, _, member, competing⟩ := cert.enabled unscheduled
    have rank := selectedRank w member
    have upper := other.2 w _ competing
    have lower := covered other.1
    have same : priority a = floor := by omega
    obtain ⟨next, first, second⟩ :=
      cert.commuteBack unscheduled omitted keep other.1 selected.1
    exact ⟨next, at_floor covered first (selectedRank _ keep), at_floor covered second same⟩
  preservesError path keep edge badState :=
    cert.preservesError (erasable_schedule path) keep edge.1 badState

/-- A certificate may use full expansion at any priority. For a partial row,
    its unrestricted persistence proof and the checked floor lift to the
    actual scheduled graph, with the original coverage and cycle rank. -/
def scheduled_policy
    (covered : ∀ {s a t}, step s a t → priority a ∈ table)
    (legal : ∀ {s a t}, reduced s a t → scheduled step priority s a t)
    (rank : S → Nat) (ceiling : Nat) (bounded : ∀ s, rank s ≤ ceiling)
    (rows : ∀ s,
      (∀ a t, scheduled step priority s a t → reduced s a t) ∨
      ∃ chosen, PersistentSet step bad s chosen ∧
        (∀ a, chosen a → priority a = bestPriority table) ∧
        (∀ a t, chosen a → scheduled step priority s a t →
          reduced s a t ∧ rank t < rank s)) :
    SetPolicy (scheduled step priority) reduced bad where
  legal := legal
  rank := rank
  ceiling := ceiling
  rank_le := bounded
  choose s := by
    rcases rows s with full | ⟨chosen, persistent, atBest, retained⟩
    · exact Or.inl full
    · apply Or.inr
      refine ⟨chosen, persistent_at_floor persistent ?_ atBest, retained⟩
      intro s a t edge
      exact best_le_member (covered edge)

#print axioms scheduled_policy

end AriaSchedulingPriorityGate
