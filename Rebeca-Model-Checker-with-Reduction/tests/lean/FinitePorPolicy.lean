import PorActionSets

namespace AriaFinitePor

open AriaCond AriaPorSafety AriaPorActionSets

abbrev Edge := Nat × Nat × Nat

abbrev step (edges : List Edge) : Transition Nat Nat :=
  fun source action target => (source, action, target) ∈ edges

inductive Decision where
  | full
  | reduced (chosen avoiding : List Nat)

def outgoing (edges : List Edge) (source : Nat) : List Edge :=
  edges.filter (fun (s, _, _) => s == source)

theorem outgoing_exact {edges : List Edge} {source action target : Nat} :
    (source, action, target) ∈ outgoing edges source ↔ step edges source action target := by
  simp [outgoing, step]

def diamond (edges : List Edge) (s omitted selected target : Nat) : Bool :=
  (outgoing edges s).any (fun (_, a, mid) =>
    (a == selected) && decide (step edges mid omitted target))

def checkAvoid (edges : List Edge) (view : Nat → Nat) (chosen avoiding : List Nat)
    (s : Nat) : Bool :=
  let work := outgoing edges s
  work.any (fun (_, act, _) => decide (act ∈ chosen)) &&
  work.all (fun (_, act, t) =>
    if act ∈ chosen then view s == view t
    else decide (t ∈ avoiding) &&
      (outgoing edges t).all (fun (_, c, finish) =>
        if c ∈ chosen then diamond edges s act c finish else true))

def checkDecision (edges reduced : List Edge) (rank view : Nat → Nat)
    (source : Nat) : Decision → Bool
  | .full => (outgoing edges source).all (fun edge => decide (edge ∈ reduced))
  | .reduced chosen avoiding =>
    decide (source ∈ avoiding) &&
    avoiding.all (checkAvoid edges view chosen avoiding) &&
    (outgoing edges source).all (fun (_, a, target) =>
      if a ∈ chosen then decide (step reduced source a target ∧ rank target < rank source)
      else true)

def check (vertices : List Nat) (edges reduced : List Edge) (rank view : Nat → Nat)
    (decision : Nat → Decision) : Bool :=
  edges.all (fun edge => decide (edge.1 ∈ vertices)) &&
  reduced.all (fun edge => decide (edge ∈ edges)) &&
  vertices.all (fun s => checkDecision edges reduced rank view s (decision s))

theorem avoids_stays_inside {edges : List Edge} {chosen avoiding : List Nat}
    {view : Nat → Nat} {s finish : Nat}
    (initial : s ∈ avoiding)
    (passed : ∀ t ∈ avoiding, checkAvoid edges view chosen avoiding t = true)
    (path : AvoidsSet (step edges) (fun a => a ∈ chosen) s finish) :
    finish ∈ avoiding := by
  induction path with
  | refl => exact initial
  | @snoc b c omitted _ outside edge ih =>
    have facts := passed b ih
    simp only [checkAvoid, Bool.and_eq_true, List.all_eq_true] at facts
    have result := facts.2 (b, omitted, c) (outgoing_exact.mpr edge)
    simp only [outside, if_false, Bool.and_eq_true] at result
    exact of_decide_eq_true result.1

theorem checked_avoid_cert {edges : List Edge} {view : Nat → Nat} {bad : Nat → Prop}
    {chosen avoiding : List Nat} {source : Nat}
    (initial : source ∈ avoiding)
    (passed : ∀ s ∈ avoiding, checkAvoid edges view chosen avoiding s = true) :
    PersistentSet (step edges) (fun s => bad (view s)) source (fun a => a ∈ chosen) where
  enabled avoided := by
    rename_i current
    have facts := passed _ (avoids_stays_inside initial passed avoided)
    simp only [checkAvoid, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at facts
    obtain ⟨⟨s', a, t⟩, member, selected⟩ := facts.1
    have check : (s' == current) = true := (List.mem_filter.mp member).2
    have same := beq_iff_eq.mp check
    subst s'
    exact ⟨a, t, selected, outgoing_exact.mp member⟩
  commuteBack avoided outside selected other kept := by
    rename_i s t finish omitted picked
    have facts := passed _ (avoids_stays_inside initial passed avoided)
    simp only [checkAvoid, Bool.and_eq_true, List.all_eq_true] at facts
    have closure := facts.2 _ (outgoing_exact.mpr other)
    simp only [outside, if_false, Bool.and_eq_true, List.all_eq_true] at closure
    have commutes := closure.2 _ (outgoing_exact.mpr kept)
    simp only [selected, if_true, diamond, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at commutes
    obtain ⟨⟨source, a, mid⟩, member, same, next⟩ := commutes
    change a = picked at same
    subst a
    have check : (source == s) = true := (List.mem_filter.mp member).2
    have start := beq_iff_eq.mp check
    subst source
    exact ⟨mid, outgoing_exact.mp member, next⟩
  preservesError avoided selected edge error := by
    have facts := passed _ (avoids_stays_inside initial passed avoided)
    simp only [checkAvoid, Bool.and_eq_true, List.all_eq_true] at facts
    have same := facts.2 _ (outgoing_exact.mpr edge)
    simp only [selected, if_true, beq_iff_eq] at same
    simpa [← same] using error

/-- The selected actions remain enabled and commute backwards along omitted
    work; each selected edge preserves the observation at every such state. -/
theorem checked_decision_obligations {vertices : List Nat} {edges reduced : List Edge}
    {rank view : Nat → Nat} {decision : Nat → Decision} {source : Nat}
    {chosen avoiding : List Nat}
    (passed : check vertices edges reduced rank view decision = true)
    (listed : source ∈ vertices) (mode : decision source = .reduced chosen avoiding)
    (bad : Nat → Prop) :
    PersistentSet (step edges) (fun s => bad (view s)) source (fun a => a ∈ chosen) ∧
    (∀ {s a t}, AvoidsSet (step edges) (fun c => c ∈ chosen) source s →
      a ∈ chosen → step edges s a t → view s = view t) ∧
    (∀ {a t}, a ∈ chosen → step edges source a t →
      step reduced source a t ∧ rank t < rank source) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at passed
  have row := passed.2 source listed
  rw [mode] at row
  simp only [checkDecision, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at row
  refine ⟨checked_avoid_cert row.1.1 row.1.2, ?_, ?_⟩
  · intro s a t path selected step
    have facts := row.1.2 s (avoids_stays_inside row.1.1 row.1.2 path)
    simp only [checkAvoid, Bool.and_eq_true, List.all_eq_true] at facts
    have same := facts.2 (s, a, t) (outgoing_exact.mpr step)
    simpa only [selected, if_true, beq_iff_eq] using same
  · intro a t selected step
    have retained := row.2 (source, a, t) (outgoing_exact.mpr step)
    simpa only [selected, if_true, decide_eq_true_eq] using retained

def boundedRank (rank : Nat → Nat) (ceiling : Nat) (s : Nat) : Nat := min ceiling (rank s)

def checked_policy {vertices : List Nat} {edges reduced : List Edge}
    {rank view : Nat → Nat} {decision : Nat → Decision}
    (passed : check vertices edges reduced rank view decision = true)
    (ceiling : Nat) (bounded : ∀ s ∈ vertices, rank s ≤ ceiling)
    (targets : ∀ s a t, step edges s a t → t ∈ vertices) (bad : Nat → Prop) :
    SetPolicy (step edges) (step reduced) (fun s => bad (view s)) where
  legal edge := by
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at passed
    exact passed.1.2 _ edge
  rank := boundedRank rank ceiling
  ceiling := ceiling
  rank_le _ := Nat.min_le_left _ _
  choose s := by
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at passed
    by_cases v : s ∈ vertices
    · have row := passed.2 _ v
      cases mode : decision s with
      | full =>
        apply Or.inl
        intro a t edge
        simp only [mode, checkDecision, List.all_eq_true, decide_eq_true_eq] at row
        exact row _ (outgoing_exact.mpr edge)
      | reduced chosen avoiding =>
        rw [mode] at row
        simp only [checkDecision, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at row
        refine Or.inr ⟨(· ∈ chosen), checked_avoid_cert row.1.1 row.1.2, ?_⟩
        intro a t selected edge
        have coverage := row.2 _ (outgoing_exact.mpr edge)
        simp only [selected, if_true, decide_eq_true_eq] at coverage
        exact ⟨coverage.1, by
          simpa [boundedRank, Nat.min_eq_right (bounded s v),
            Nat.min_eq_right (bounded t (targets s a t edge))] using coverage.2⟩
    · exact Or.inl (fun _ _ edge => (v (passed.1.1 _ edge)).elim)

theorem checked_choices_preserve_observations {vertices : List Nat} {edges reduced : List Edge}
    {rank view : Nat → Nat} {decision : Nat → Decision}
    (passed : check vertices edges reduced rank view decision = true)
    (ceiling : Nat) (bounded : ∀ s ∈ vertices, rank s ≤ ceiling)
    (targets : ∀ s a t, step edges s a t → t ∈ vertices) (bad : Nat → Prop) (initial : Nat) :
    (∃ t, Path (Erase (step edges)) initial t ∧ bad (view t)) ↔
    (∃ t, Path (Erase (step reduced)) initial t ∧ bad (view t)) :=
  certified_action_set_preserves_errors (checked_policy passed ceiling bounded targets bad) initial

/-- Use full expansion only outside the exported journal graph. This
    completes the policy domain without introducing a reachable edge. -/
def completeOutside (full online : List Edge) (seen : List Nat) : List Edge :=
  online ++ full.filter (fun edge => decide (edge.1 ∉ seen))

theorem completion_keeps_paths (full online : List Edge) (seen : List Nat)
    (closed : ∀ s a t, step online s a t → t ∈ seen) {initial target : Nat}
    (start : initial ∈ seen) :
    Path (Erase (step (completeOutside full online seen))) initial target ↔
      Path (Erase (step online)) initial target := by
  constructor
  · intro path
    have replay {s t} (run : Path (Erase (step (completeOutside full online seen))) s t)
        (reached : s ∈ seen) : Path (Erase (step online)) s t := by
      induction run with
      | refl => exact Path.refl _
      | @cons s mid t edge _ ih =>
        obtain ⟨action, transition⟩ := edge
        simp only [step, completeOutside, List.mem_append, List.mem_filter, decide_eq_true_eq] at transition
        rcases transition with recorded | ⟨_, omitted⟩
        · exact Path.cons ⟨action, recorded⟩ (ih (closed s action mid recorded))
        · exact (omitted reached).elim
    exact replay path start
  · intro path
    clear start
    induction path with
    | refl => exact Path.refl _
    | cons edge _ ih =>
      obtain ⟨action, member⟩ := edge
      exact Path.cons ⟨action, List.mem_append_left _ member⟩ ih

#print axioms checked_choices_preserve_observations

end AriaFinitePor
