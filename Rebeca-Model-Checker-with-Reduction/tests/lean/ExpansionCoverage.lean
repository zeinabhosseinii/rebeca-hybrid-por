import CondFragment

/- Reference enumeration and completed-worklist obligations. The list
   of outcomes for one dispatch is the semantic specification of
   nondeterminism, including any error outcomes. -/
namespace AriaExpansion

open AriaCond

variable {Action Frame Result Vertex : Type}

def readyActions (ordered : List Action) (ready : Action → Bool) : List Action :=
  ordered.filter ready

theorem ready_actions_exact (ordered : List Action) (ready : Action → Bool)
    (action : Action) :
    action ∈ readyActions ordered ready ↔ action ∈ ordered ∧ ready action = true :=
  List.mem_filter

def enumerate (outcomes : Action → List Result) (actions : List Action) : List Result :=
  actions.flatMap outcomes

theorem enumerate_exact (outcomes : Action → List Result) (actions : List Action)
    (result : Result) :
    result ∈ enumerate outcomes actions ↔ ∃ action ∈ actions, result ∈ outcomes action :=
  List.mem_flatMap

/-- All outcomes of all ready actions appear, regardless of iteration order. -/
theorem full_expansion_exact (outcomes : Action → List Result) (ordered : List Action)
    (ready : Action → Bool) (allActions : ∀ a, ready a = true → a ∈ ordered)
    (result : Result) :
    result ∈ enumerate outcomes (readyActions ordered ready) ↔
      ∃ action, ready action = true ∧ result ∈ outcomes action := by
  constructor
  · intro found
    obtain ⟨action, candidate, branch⟩ := (enumerate_exact _ _ _).mp found
    exact ⟨action, (ready_actions_exact _ _ _).mp candidate |>.2, branch⟩
  · intro ⟨action, enabled, branch⟩
    exact (enumerate_exact _ _ _).mpr
      ⟨action, (ready_actions_exact _ _ _).mpr ⟨allActions action enabled, enabled⟩, branch⟩

/-- The scan may suppress a duplicate only if a kept selection denotes
    exactly the same outcomes. This preserves the set, not multiplicities. -/
theorem representatives_preserve_outcomes
    (outcomes : Action → List Result) (selected kept : List Action)
    (onlySelected : ∀ a ∈ kept, a ∈ selected)
    (covered : ∀ a ∈ selected, ∃ k ∈ kept, outcomes k = outcomes a)
    (result : Result) :
    result ∈ enumerate outcomes kept ↔ result ∈ enumerate outcomes selected := by
  constructor
  · intro found
    obtain ⟨a, belongs, branch⟩ := (enumerate_exact _ _ _).mp found
    exact (enumerate_exact _ _ _).mpr ⟨a, onlySelected a belongs, branch⟩
  · intro found
    obtain ⟨a, belongs, branch⟩ := (enumerate_exact _ _ _).mp found
    obtain ⟨k, chosen, same⟩ := covered a belongs
    exact (enumerate_exact _ _ _).mpr ⟨k, chosen, same ▸ branch⟩

def promote (before : List Frame) (chosen : Frame) (after : List Frame) : List Frame :=
  chosen :: (before ++ after)

/-- Two adjacent identical complete frames produce the same queue after
    moving the chosen occurrence to its head. Frame can include sender,
    message ID, arguments, arrival and deadline. -/
theorem promote_adjacent_identical (before after : List Frame) (frame : Frame) :
    promote before frame (frame :: after) = promote (before ++ [frame]) frame after := by
  simp [promote, List.append_assoc]

theorem adjacent_identical_has_same_outcomes
    (dispatch : List Frame → List Result) (before after : List Frame) (frame : Frame) :
    dispatch (promote before frame (frame :: after)) =
      dispatch (promote (before ++ [frame]) frame after) :=
  congrArg dispatch (promote_adjacent_identical before after frame)

-- An executable check for an observed finite batch. Duplicates affect
-- counters, but membership is what matters for reachability.
def sameOutcomeSet [DecidableEq Result] (expected observed : List Result) : Bool :=
  expected.all (fun value => decide (value ∈ observed)) &&
  observed.all (fun value => decide (value ∈ expected))

theorem same_outcome_set_iff [DecidableEq Result] (expected observed : List Result) :
    sameOutcomeSet expected observed = true ↔
      ∀ value, value ∈ observed ↔ value ∈ expected := by
  simp only [sameOutcomeSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨covers, legal⟩ value
    exact ⟨legal value, covers value⟩
  · intro same
    exact ⟨fun value inExpected => (same value).mpr inExpected,
      fun value inObserved => (same value).mp inObserved⟩

theorem checked_full_expansion [DecidableEq Result] (outcomes : Action → List Result)
    (ordered : List Action) (ready : Action → Bool) (observed : List Result)
    (allActions : ∀ a, ready a = true → a ∈ ordered)
    (passed : sameOutcomeSet (enumerate outcomes (readyActions ordered ready)) observed = true)
    (result : Result) :
    result ∈ observed ↔ ∃ action, ready action = true ∧ result ∈ outcomes action :=
  ((same_outcome_set_iff _ _).mp passed result).trans
    (full_expansion_exact outcomes ordered ready allActions result)

structure CompletedSearch (Vertex : Type) where
  seen : Vertex → Prop
  observed : Vertex → Vertex → Prop

/-- After a completed exploration, closure under every committed edge
    ensures every state reachable in the chosen graph has been visited. -/
theorem completed_search_covers_chosen_paths
    (search : CompletedSearch Vertex) (chosen : Vertex → Vertex → Prop)
    (closed : ∀ a b, search.seen a → chosen a b → search.seen b)
    {start finish : Vertex} (initial : search.seen start)
    (path : Path chosen start finish) : search.seen finish := by
  induction path with
  | refl => exact initial
  | cons step _ ih => exact ih (closed _ _ initial step)

/-- Trial edges are also safe witnesses when each is a semantic step,
    even if some of them are not committed to the cycle-check graph. -/
theorem observed_path_is_full
    (search : CompletedSearch Vertex) (full : Vertex → Vertex → Prop)
    (legal : ∀ a b, search.observed a b → full a b)
    {start finish : Vertex} (path : Path search.observed start finish) :
    Path full start finish := by
  induction path with
  | refl => exact Path.refl _
  | cons edge _ ih => exact Path.cons (legal _ _ edge) ih

#print axioms checked_full_expansion
#print axioms representatives_preserve_outcomes
#print axioms adjacent_identical_has_same_outcomes
#print axioms completed_search_covers_chosen_paths

end AriaExpansion
