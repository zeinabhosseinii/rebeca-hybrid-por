import CondFragment

/- Model the partial-successor graph used by the search. Adding a batch
   of edges from a source is safe when no target can reach that source
   in the old graph. Complete expansions have no outgoing partial edges. -/
namespace AriaCycle

open AriaCond

variable {Vertex : Type}

def Acyclic (edge : Vertex → Vertex → Prop) : Prop :=
  ∀ a b, edge a b → ¬ Path edge b a

def Added (edge : Vertex → Vertex → Prop) (source : Vertex) (targets : Vertex → Prop)
    (a b : Vertex) : Prop :=
  edge a b ∨ (a = source ∧ targets b)

theorem path_append {edge : Vertex → Vertex → Prop} {a b c : Vertex}
    (first : Path edge a b) (second : Path edge b c) : Path edge a c := by
  induction first with
  | refl => exact second
  | cons step _ ih => exact Path.cons step (ih second)

theorem old_path_is_added {edge : Vertex → Vertex → Prop} {source : Vertex}
    {targets : Vertex → Prop} {a b : Vertex} (path : Path edge a b) :
    Path (Added edge source targets) a b := by
  induction path with
  | refl => exact Path.refl _
  | cons step _ ih => exact Path.cons (Or.inl step) ih

-- Stop at the first visit to the source. Before that visit, all edges
-- are old because every newly inserted edge leaves the source.
theorem path_to_source_was_old {edge : Vertex → Vertex → Prop} {source : Vertex}
    {targets : Vertex → Prop} {a b : Vertex} (path : Path (Added edge source targets) a b) :
    b = source → Path edge a source := by
  induction path with
  | refl => intro equal; rw [equal]; exact Path.refl _
  | cons step _ ih =>
    intro equal
    rcases step with old | ⟨atSource, _⟩
    · exact Path.cons old (ih equal)
    · rw [atSource]
      exact Path.refl _

-- Identify the first new edge, if the path is not already an old path.
theorem path_first_new {edge : Vertex → Vertex → Prop} {source : Vertex}
    {targets : Vertex → Prop} {a b : Vertex} (path : Path (Added edge source targets) a b) :
    Path edge a b ∨
      ∃ target, Path edge a source ∧ targets target ∧ Path (Added edge source targets) target b := by
  induction path with
  | refl => exact Or.inl (Path.refl _)
  | cons step rest ih =>
    rcases step with old | ⟨atSource, target⟩
    · rcases ih with oldRest | ⟨t, pre, adds, after⟩
      · exact Or.inl (Path.cons old oldRest)
      · exact Or.inr ⟨t, Path.cons old pre, adds, after⟩
    · exact Or.inr ⟨_, atSource ▸ Path.refl _, target, rest⟩

theorem commit_batch_preserves_acyclicity {edge : Vertex → Vertex → Prop}
    {source : Vertex} {targets : Vertex → Prop}
    (acyclic : Acyclic edge)
    (safe : ∀ t, targets t → ¬ Path edge t source) :
    Acyclic (Added edge source targets) := by
  intro a b step back
  rcases step with old | ⟨equal, isTarget⟩
  · rcases path_first_new back with oldBack | ⟨t, before, added, after⟩
    · exact acyclic a b old oldBack
    · have toSource := path_append after (old_path_is_added (Path.cons old before))
      exact safe t added (path_to_source_was_old toSource rfl)
  · exact safe b isTarget (path_to_source_was_old back equal)

-- A newly discovered/open target or a completed full expansion can be
-- treated as having no outgoing partial edges, provided this invariant
-- holds for its identity. The current source itself is always excluded.
theorem sink_cannot_reach_source {edge : Vertex → Vertex → Prop}
    {source target : Vertex} (distinct : target ≠ source)
    (noOutgoing : ∀ next, ¬ edge target next) : ¬ Path edge target source := by
  intro path
  cases path with
  | refl => exact distinct rfl
  | cons step _ => exact noOutgoing _ step

theorem checked_targets_commit {edge : Vertex → Vertex → Prop}
    {source : Vertex} {targets : Vertex → Prop}
    (acyclic : Acyclic edge)
    (checked : ∀ t, targets t →
      (t ≠ source ∧ (∀ next, ¬ edge t next)) ∨ ¬ Path edge t source) :
    Acyclic (Added edge source targets) := by
  apply commit_batch_preserves_acyclicity acyclic
  intro t isTarget
  rcases checked t isTarget with ⟨distinct, none⟩ | checkedPath
  · exact sink_cannot_reach_source distinct none
  · exact checkedPath

/-- Under the coverage invariant, any cycle in the actual reduced graph
    visits a fully expanded state. A cycle entirely outside that set
    would otherwise be a cycle in the partial-only graph. -/
theorem every_cycle_hits_full {edge partialEdge : Vertex → Vertex → Prop}
    {full : Vertex → Prop} (acyclic : Acyclic partialEdge)
    (covered : ∀ a b, edge a b → ¬ full a → ¬ full b → partialEdge a b) :
    Acyclic (fun a b => edge a b ∧ ¬ full a ∧ ¬ full b) := by
  intro a b step back
  have lift {x y : Vertex} (path : Path (fun i j => edge i j ∧ ¬ full i ∧ ¬ full j) x y) :
      Path partialEdge x y := by
    induction path with
    | refl => exact Path.refl _
    | cons next _ ih => exact Path.cons (covered _ _ next.1 next.2.1 next.2.2) ih
  exact acyclic a b (covered a b step.1 step.2.1 step.2.2) (lift back)

-- Rejected trials and full expansions add no outgoing partial edges.
inductive Commit : (Vertex → Vertex → Prop) → (Vertex → Vertex → Prop) → Prop where
  | unchanged (edge : Vertex → Vertex → Prop) : Commit edge edge
  | batch {edge : Vertex → Vertex → Prop} (source : Vertex) (targets : Vertex → Prop) :
      (∀ t, targets t → (t ≠ source ∧ (∀ next, ¬ edge t next)) ∨ ¬ Path edge t source) →
      Commit edge (Added edge source targets)

theorem committed_graph_is_acyclic {initial final : Vertex → Vertex → Prop}
    (initially : Acyclic initial) (run : Path Commit initial final) : Acyclic final := by
  induction run with
  | refl => exact initially
  | cons step _ ih =>
    cases step with
    | unchanged => exact ih initially
    | batch _ _ checked => exact ih (checked_targets_commit initially checked)

#print axioms commit_batch_preserves_acyclicity
#print axioms checked_targets_commit
#print axioms committed_graph_is_acyclic
#print axioms every_cycle_hits_full

end AriaCycle
