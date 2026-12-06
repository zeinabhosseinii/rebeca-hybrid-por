import CondFragment

/- A reachability theorem for certified singleton POR. At a partial
   expansion, the chosen action remains enabled along every full path
   that postpones it, commutes backwards across postponed actions, and preserves
   the chosen error observation. A well-founded rank prevents indefinite
   postponement by partial expansions. Full expansions can be arbitrary. -/
namespace AriaPorSafety

open AriaCond

variable {State Action : Type}

abbrev Transition (State Action : Type) := State → Action → State → Prop

inductive Trace (step : Transition State Action) : Nat → State → State → Prop where
  | refl (s : State) : Trace step 0 s s
  | cons {n : Nat} {s t u : State} {a : Action} :
      step s a t → Trace step n t u → Trace step (n + 1) s u

inductive Avoids (step : Transition State Action) (chosen : Action) : State → State → Prop where
  | refl (s : State) : Avoids step chosen s s
  | snoc {s t u : State} {a : Action} :
      Avoids step chosen s t → a ≠ chosen → step t a u → Avoids step chosen s u

structure PersistentChoice (full : Transition State Action) (bad : State → Prop)
    (start : State) (chosen : Action) : Prop where
  enabled : ∀ {s}, Avoids full chosen start s → ∃ t, full s chosen t
  commuteBack : ∀ {s t t' a}, Avoids full chosen start s → a ≠ chosen →
    full s a t → full t chosen t' → ∃ s', full s chosen s' ∧ full s' a t'
  preservesError : ∀ {s t}, Avoids full chosen start s →
    full s chosen t → bad s → bad t

-- Slide the chosen step before the error trace. The backwards diamond
-- selects the necessary outcome, so the chosen action may be nondeterministic.
theorem replay_after_choice {full : Transition State Action} {bad : State → Prop}
    {start : State} {chosen : Action} (cert : PersistentChoice full bad start chosen)
    {s finish : State} {n : Nat} (trace : Trace full n s finish) (error : bad finish) :
    Avoids full chosen start s →
      ∃ s', full s chosen s' ∧ ∃ m ≤ n, ∃ target, Trace full m s' target ∧ bad target := by
  induction trace with
  | refl s =>
    intro avoided
    obtain ⟨s', take⟩ := cert.enabled avoided
    exact ⟨s', take, 0, Nat.le_refl _, s', Trace.refl _, cert.preservesError avoided take error⟩
  | @cons n s t u a step rest ih =>
    intro avoided
    by_cases same : a = chosen
    · subst a
      exact ⟨t, step, n, Nat.le_succ _, u, rest, error⟩
    · obtain ⟨t', later, m, bounded, target, replay, reachesError⟩ :=
        ih error (Avoids.snoc avoided same step)
      obtain ⟨s', take, postponed⟩ := cert.commuteBack avoided same step later
      exact ⟨s', take, m + 1, Nat.succ_le_succ bounded, target,
        Trace.cons postponed replay, reachesError⟩

structure Policy (full reduced : Transition State Action) (bad : State → Prop) where
  legal : ∀ {s t a}, reduced s a t → full s a t
  rank : State → Nat
  ceiling : Nat
  rank_le : ∀ s, rank s ≤ ceiling
  choose : ∀ s,
    (∀ a t, full s a t → reduced s a t) ∨
    (∃ a, PersistentChoice full bad s a ∧
      ∀ t, full s a t → reduced s a t ∧ rank t < rank s)

def Erase (step : Transition State Action) (s t : State) : Prop :=
  ∃ a, step s a t

theorem reduced_path_is_real {full reduced : Transition State Action} {bad : State → Prop}
    (policy : Policy full reduced bad) {s t} (path : Path (Erase reduced) s t) :
    Path (Erase full) s t := by
  induction path with
  | refl => exact Path.refl _
  | cons edge _ ih =>
    obtain ⟨a, step⟩ := edge
    exact Path.cons ⟨a, policy.legal step⟩ ih

theorem path_has_trace {step : Transition State Action} {s t}
    (path : Path (Erase step) s t) : ∃ n, Trace step n s t := by
  induction path with
  | refl => exact ⟨0, Trace.refl _⟩
  | cons edge _ ih =>
    obtain ⟨a, first⟩ := edge
    obtain ⟨n, rest⟩ := ih
    exact ⟨n + 1, Trace.cons first rest⟩

/-- A partial expansion can replay any error witness after one
    retained step, with no increase of trace length. This formulation
    works for singleton choices and for sets of chosen actions. -/
structure ReplayPolicy (full reduced : Transition State Action) (bad : State → Prop) where
  legal : ∀ {s t a}, reduced s a t → full s a t
  rank : State → Nat
  ceiling : Nat
  rank_le : ∀ s, rank s ≤ ceiling
  choose : ∀ s,
    (∀ a t, full s a t → reduced s a t) ∨
    (∀ {n finish}, Trace full n s finish → bad finish →
      ∃ action successor, reduced s action successor ∧ rank successor < rank s ∧
        ∃ m ≤ n, ∃ target, Trace full m successor target ∧ bad target)

def Policy.asReplay {full reduced : Transition State Action} {bad : State → Prop}
    (policy : Policy full reduced bad) : ReplayPolicy full reduced bad where
  legal := policy.legal
  rank := policy.rank
  ceiling := policy.ceiling
  rank_le := policy.rank_le
  choose source := by
    rcases policy.choose source with expand | ⟨chosen, cert, cover⟩
    · exact Or.inl expand
    · apply Or.inr
      intro _ _ trace error
      obtain ⟨successor, actual, m, bounded, target, replay, reached⟩ :=
        replay_after_choice cert trace error (Avoids.refl source)
      obtain ⟨take, lowers⟩ := cover successor actual
      exact ⟨chosen, successor, take, lowers, m, bounded, target, replay, reached⟩

/-- Least error-trace length decreases at a full expansion. At a partial
    expansion, the replayed trace can be just as long, but the rank drops. -/
theorem replay_policy_reaches_error {full reduced : Transition State Action} {bad : State → Prop}
    (policy : ReplayPolicy full reduced bad) {s t : State} {n : Nat}
    (trace : Trace full n s t) (error : bad t) :
    ∃ target, Path (Erase reduced) s target ∧ bad target := by
  let fuel (length : Nat) (state : State) := length * (policy.ceiling + 1) + policy.rank state
  have solve (k : Nat) :
      ∀ {source finish : State} {length : Nat}, Trace full length source finish →
      bad finish → fuel length source = k →
      ∃ target, Path (Erase reduced) source target ∧ bad target := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro source finish length run badFinish measured
      cases run with
      | refl => exact ⟨_, Path.refl _, badFinish⟩
      | @cons n s next u action first rest =>
        rcases policy.choose source with expand | replayStep
        · have nextFuel : fuel n next < k := by
            have bound := policy.rank_le next
            simp only [fuel, Nat.add_mul, Nat.one_mul] at measured ⊢
            omega
          obtain ⟨target, path, found⟩ := ih _ nextFuel rest badFinish rfl
          exact ⟨target, Path.cons ⟨action, expand action next first⟩ path, found⟩
        · obtain ⟨chosen, successor, take, lowerRank, m, bounded, replayTarget, replay, reachesError⟩ :=
            replayStep (Trace.cons first rest) badFinish
          have nextFuel : fuel m successor < k := by
            have lengths := Nat.mul_le_mul_right (policy.ceiling + 1) bounded
            simp only [fuel] at measured ⊢
            omega
          obtain ⟨target, path, found⟩ := ih _ nextFuel replay reachesError rfl
          exact ⟨target, Path.cons ⟨chosen, take⟩ path, found⟩
  exact solve _ trace error rfl

theorem full_error_has_reduced_trace {full reduced : Transition State Action} {bad : State → Prop}
    (policy : Policy full reduced bad) {s t : State} {n : Nat}
    (trace : Trace full n s t) (error : bad t) :
    ∃ target, Path (Erase reduced) s target ∧ bad target :=
  replay_policy_reaches_error policy.asReplay trace error

theorem certified_por_preserves_errors {full reduced : Transition State Action} {bad : State → Prop}
    (policy : Policy full reduced bad) (start : State) :
    (∃ t, Path (Erase full) start t ∧ bad t) ↔
    (∃ t, Path (Erase reduced) start t ∧ bad t) := by
  constructor
  · intro ⟨t, path, error⟩
    obtain ⟨_, trace⟩ := path_has_trace path
    exact full_error_has_reduced_trace policy trace error
  · intro ⟨t, path, error⟩
    exact ⟨t, reduced_path_is_real policy path, error⟩

/-- A completed search detects exactly the errors reachable in the full model
    if it visits all chosen successors and each visited state has a real
    execution witness. The witness may include legal trial transitions. -/
theorem completed_search_detects_full_errors
    {full reduced : Transition State Action} {bad : State → Prop}
    (policy : Policy full reduced bad) (start : State) (seen : State → Prop)
    (initial : seen start)
    (closed : ∀ {s t a}, seen s → reduced s a t → seen t)
    (witnessed : ∀ {s}, seen s → Path (Erase full) start s) :
    (∃ t, Path (Erase full) start t ∧ bad t) ↔ (∃ t, seen t ∧ bad t) := by
  have visit {s t} (run : Path (Erase reduced) s t) : seen s → seen t := by
    induction run with
    | refl => exact id
    | cons edge _ ih =>
      obtain ⟨_, step⟩ := edge
      exact fun visited => ih (closed visited step)
  constructor
  · intro error
    obtain ⟨t, run, found⟩ := (certified_por_preserves_errors policy start).mp error
    exact ⟨t, visit run initial, found⟩
  · intro ⟨t, visited, error⟩
    exact ⟨t, witnessed visited, error⟩

/-- A finite rank certificate can be checked without trusting a
    topological sorting tool. The edge list is for partial expansions. -/
def checkRanks (vertices : List State) (edges : List (State × State))
    (rank : State → Nat) (ceiling : Nat) : Bool :=
  vertices.all (fun s => decide (rank s ≤ ceiling)) &&
    edges.all (fun (s, t) => decide (rank t < rank s))

theorem checked_rank_bounds {vertices : List State} {edges : List (State × State)}
    {rank : State → Nat} {ceiling : Nat} (passed : checkRanks vertices edges rank ceiling = true) :
    (∀ s ∈ vertices, rank s ≤ ceiling) ∧ (∀ s t, (s,t) ∈ edges → rank t < rank s) := by
  simp only [checkRanks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at passed
  exact ⟨passed.1, fun s t present => passed.2 (s,t) present⟩

#print axioms replay_after_choice
#print axioms certified_por_preserves_errors
#print axioms completed_search_detects_full_errors
#print axioms checked_rank_bounds

end AriaPorSafety
