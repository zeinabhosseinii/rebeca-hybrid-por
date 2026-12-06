import CondFragment

namespace AriaNativeGraph

open AriaCond

abbrev Edge := Nat × Nat × Nat

structure Graph where
  initial : Nat
  edges : List Edge
  -- The discovery order starts after the initial state.
  order : List Nat
  -- An observation identifies the exported store and deadlock status.
  observations : List (Nat × Nat)

def Graph.vertices (graph : Graph) : List Nat :=
  graph.initial :: graph.order

def edgeExists (edges : List Edge) (source target : Nat) : Bool :=
  edges.any (fun (s, t, _) => s == source && t == target)

def Graph.step (graph : Graph) (source target : Nat) : Prop :=
  edgeExists graph.edges source target = true

theorem step_iff_labelled_edge (graph : Graph) (source target : Nat) :
    graph.step source target ↔ ∃ label, (source, target, label) ∈ graph.edges := by
  constructor
  · intro step
    obtain ⟨⟨s, t, label⟩, member, same⟩ := List.any_eq_true.mp step
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    exact ⟨label, same.1 ▸ same.2 ▸ member⟩
  · intro ⟨label, member⟩
    exact List.any_eq_true.mpr ⟨(source, target, label), member, by simp⟩

def connected (edges : List Edge) (seen : List Nat) : List Nat → Bool
  | [] => true
  | next :: rest =>
    seen.any (fun source => edgeExists edges source next) &&
      connected edges (next :: seen) rest

def Graph.checked (graph : Graph) : Bool :=
  connected graph.edges [graph.initial] graph.order &&
    graph.edges.all (fun (source, target, _) =>
      decide (source ∈ graph.vertices → target ∈ graph.vertices)) &&
    graph.observations.all (fun row => decide (row.1 ∈ graph.vertices)) &&
    graph.vertices.all (fun vertex => graph.observations.any (fun row => row.1 == vertex))

theorem connected_reachable (graph : Graph) (seen tail : List Nat)
    (passed : connected graph.edges seen tail = true)
    (known : ∀ s ∈ seen, Path graph.step graph.initial s) :
    ∀ s ∈ seen ++ tail, Path graph.step graph.initial s := by
  induction tail generalizing seen with
  | nil => simpa using known
  | cons next rest ih =>
    simp only [connected, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at passed
    obtain ⟨⟨source, sourceKnown, edge⟩, continued⟩ := passed
    have reachableNext : Path graph.step graph.initial next := by
      have appendEdge {a b c} (run : Path graph.step a b) (last : graph.step b c) :
          Path graph.step a c := by
        induction run with
        | refl => exact Path.cons last (Path.refl _)
        | cons step _ inductionHypothesis => exact Path.cons step (inductionHypothesis last)
      exact appendEdge (known source sourceKnown) edge
    have extended : ∀ s ∈ next :: seen, Path graph.step graph.initial s := by
      intro s member
      rcases List.mem_cons.mp member with rfl | earlier
      · exact reachableNext
      · exact known s earlier
    intro s member
    apply ih (next :: seen) continued extended s
    simpa [List.mem_append, List.mem_cons, or_left_comm] using member

theorem checked_vertices_exact (graph : Graph) (passed : graph.checked = true)
    (s : Nat) : s ∈ graph.vertices ↔ Path graph.step graph.initial s := by
  simp only [Graph.checked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at passed
  constructor
  · intro vertex
    exact connected_reachable graph [graph.initial] graph.order passed.1.1.1
      (by intro a member; simp at member; subst a; exact Path.refl _) s vertex
  · intro path
    have close {a b} (run : Path graph.step a b) : a ∈ graph.vertices → b ∈ graph.vertices := by
      induction run with
      | refl => exact id
      | @cons a b _ edge _ ih =>
        obtain ⟨label, member⟩ := (step_iff_labelled_edge graph a b).mp edge
        exact fun vertex => ih (passed.1.1.2 (a, b, label) member vertex)
    exact close path (by simp [Graph.vertices])

def Graph.hasError (graph : Graph) (bad : Nat → Prop) : Prop :=
  ∃ state label, Path graph.step graph.initial state ∧
    (state, label) ∈ graph.observations ∧ bad label

def observes (rows : List (Nat × Nat)) (label : Nat) : Bool :=
  rows.any (fun row => row.2 == label)

def covers (source target : List (Nat × Nat)) : Bool :=
  source.all (fun row => observes target row.2)

def checkedPair (full reduced : Graph) : Bool :=
  full.checked && reduced.checked &&
    (full.initial == reduced.initial) &&
    reduced.edges.all (fun edge => decide (edge ∈ full.edges)) &&
    reduced.observations.all (fun row => decide (row ∈ full.observations)) &&
    covers full.observations reduced.observations &&
    covers reduced.observations full.observations

theorem observations_transfer {source destination : Graph}
    (targetChecked : destination.checked = true) (cover : covers source.observations destination.observations = true)
    (bad : Nat → Prop) : source.hasError bad → destination.hasError bad := by
  intro ⟨state, label, _, observed, error⟩
  have matching := (List.all_eq_true.mp cover) (state, label) observed
  obtain ⟨⟨target, sameLabel⟩, member, same⟩ := List.any_eq_true.mp matching
  have equal : sameLabel = label := beq_iff_eq.mp same
  subst sameLabel
  have valid : target ∈ destination.vertices := by
    have facts := targetChecked
    simp only [Graph.checked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at facts
    exact facts.1.2 _ member
  exact ⟨target, label, (checked_vertices_exact destination targetChecked target).mp valid, member, error⟩

/-- This conclusion quantifies over all predicates on the given
    observation labels, including each observable store and deadlock
    combination. The graph extraction boundary is external. -/
theorem checked_pair_preserves_observations {full reduced : Graph}
    (passed : checkedPair full reduced = true) (bad : Nat → Prop) :
    full.hasError bad ↔ reduced.hasError bad := by
  simp only [checkedPair, Bool.and_eq_true] at passed
  obtain ⟨⟨⟨⟨⟨⟨fullOK, reducedOK⟩, _⟩, _⟩, _⟩, forward⟩, backwards⟩ := passed
  exact ⟨observations_transfer reducedOK forward bad, observations_transfer fullOK backwards bad⟩

theorem checked_pair_reduced_paths_are_full {full reduced : Graph}
    (passed : checkedPair full reduced = true) {s t : Nat}
    (path : Path reduced.step s t) : Path full.step s t := by
  simp only [checkedPair, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at passed
  have legal := passed.1.1.1.2
  induction path with
  | refl => exact Path.refl _
  | @cons s next last edge _ ih =>
    obtain ⟨label, member⟩ := (step_iff_labelled_edge reduced s next).mp edge
    have same := (step_iff_labelled_edge full s next).mpr ⟨label, legal _ member⟩
    exact Path.cons same ih

#print axioms checked_vertices_exact
#print axioms checked_pair_preserves_observations
#print axioms checked_pair_reduced_paths_are_full

end AriaNativeGraph
