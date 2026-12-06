import ExpansionCoverage

namespace AriaExpansionReference

open AriaCond AriaExpansion

/- Untimed reference semantics for ExpansionCoverage.rebeca. Only the
   Worker can send choose and only Spinner sends tick. A tick consumes
   its sole frame and replaces it with an identical frame. -/
structure State where
  queue : List Nat
  value : Nat
  bit : Bool
  deriving DecidableEq, Repr

def initial : State := ⟨[7, 7, 9], 0, false⟩

inductive Slot where
  | worker (index : Nat)
  | spinner
  deriving DecidableEq, Repr

/-- An outcome carries the selected occurrence, including the slot
    number when two adjacent frames have the same payload. -/
abbrev Outcome := Slot × State

def step (s : State) : Outcome → Prop
  | (.worker i, target) =>
    ∃ payload, s.queue[i]? = some payload ∧
      ∃ offset, (offset = 0 ∨ offset = 1) ∧
        target = ⟨s.queue.eraseIdx i, payload + offset, s.bit⟩
  | (.spinner, target) => target = {s with bit := !s.bit}

def atSlot (s : State) (i : Nat) : List Outcome :=
  match s.queue[i]? with
  | none => []
  | some payload =>
    [(.worker i, ⟨s.queue.eraseIdx i, payload, s.bit⟩),
     (.worker i, ⟨s.queue.eraseIdx i, payload + 1, s.bit⟩)]

def fullOutcomes (s : State) : List Outcome :=
  (.spinner, {s with bit := !s.bit}) :: (List.range s.queue.length).flatMap (atSlot s)

theorem at_slot_exact {s : State} {i : Nat} {outcome : Outcome} :
    outcome ∈ atSlot s i ↔ outcome.1 = .worker i ∧ step s outcome := by
  rcases outcome with ⟨slot, t⟩
  cases slot with
  | spinner =>
    cases h : s.queue[i]? <;> simp [atSlot, h]
  | worker j =>
    by_cases same : j = i
    · subst j
      cases h : s.queue[i]? with
      | none => simp [atSlot, step, h]
      | some payload =>
        simp [atSlot, step, h, or_comm]
    · cases h : s.queue[i]? <;> simp [atSlot, h, same]

theorem full_outcomes_exact (s : State) (outcome : Outcome) :
    outcome ∈ fullOutcomes s ↔ step s outcome := by
  constructor
  · intro member
    rcases List.mem_cons.mp member with rfl | worker
    · rfl
    · obtain ⟨i, _, observed⟩ := List.mem_flatMap.mp worker
      exact (at_slot_exact.mp observed).2
  · intro legal
    rcases outcome with ⟨slot, target⟩
    cases slot with
    | spinner =>
      exact List.mem_cons.mpr (Or.inl (congrArg (Prod.mk Slot.spinner) legal))
    | worker i =>
      have proof := legal
      obtain ⟨payload, inQueue, _, _, _⟩ := proof
      have inside := (List.getElem?_eq_some_iff.mp inQueue).1
      exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨i, List.mem_range.mpr inside, at_slot_exact.mpr ⟨rfl, legal⟩⟩))

/-- The occurrence key after promotion identifies precisely the
    selected payload and the residual queue. Adjacent exact duplicates
    may share this key even when their full enumeration uses two slots. -/
inductive Choice where
  | worker (payload : Nat) (remaining : List Nat)
  | spinner
  deriving DecidableEq, Repr

def choice (s : State) : Slot → Option Choice
  | .spinner => some .spinner
  | .worker i => (s.queue[i]?).map (fun payload => .worker payload (s.queue.eraseIdx i))

abbrev ChosenOutcome := Choice × State

def selectedOutcomes (s : State) (selected : List Choice) : List ChosenOutcome :=
  (fullOutcomes s).filterMap fun (slot, target) => do
    let key ← choice s slot
    if key ∈ selected then some (key, target) else none

theorem selected_outcome_semantics {s : State} {selected : List Choice} {outcome : ChosenOutcome} :
    outcome ∈ selectedOutcomes s selected ↔
      outcome.1 ∈ selected ∧ ∃ slot, choice s slot = some outcome.1 ∧ step s (slot, outcome.2) := by
  constructor
  · intro observed
    obtain ⟨⟨slot, target⟩, full, mapped⟩ := List.mem_filterMap.mp observed
    cases decision : choice s slot with
    | none => simp [decision] at mapped
    | some key =>
      by_cases member : key ∈ selected
      · simp [decision, member] at mapped
        subst outcome
        exact ⟨member, slot, decision, (full_outcomes_exact s _).mp full⟩
      · simp [decision, member] at mapped
  · intro ⟨member, slot, decoded, legal⟩
    exact List.mem_filterMap.mpr ⟨(slot, outcome.2), (full_outcomes_exact s _).mpr legal,
      by cases outcome; simp_all⟩

structure FullRow where
  state : State
  observed : List Outcome

structure ChosenRow where
  state : State
  selected : List Choice
  observed : List ChosenOutcome

def fullChecked (rows : List FullRow) : Bool :=
  rows.all (fun row => sameOutcomeSet (fullOutcomes row.state) row.observed) &&
    decide (initial ∈ rows.map FullRow.state) &&
    rows.all (fun row => row.observed.all (fun outcome => decide (outcome.2 ∈ rows.map FullRow.state)))

def choicesChecked (rows : List ChosenRow) : Bool :=
  rows.all fun row => sameOutcomeSet (selectedOutcomes row.state row.selected) row.observed

theorem checked_full_row_exact {rows : List FullRow} (passed : fullChecked rows = true)
    {row : FullRow} (present : row ∈ rows) (outcome : Outcome) :
    outcome ∈ row.observed ↔ step row.state outcome := by
  simp only [fullChecked, Bool.and_eq_true, List.all_eq_true] at passed
  exact ((same_outcome_set_iff _ _).mp (passed.1.1 row present) outcome).trans
    (full_outcomes_exact _ _)

theorem checked_choice_row_exact {rows : List ChosenRow} (passed : choicesChecked rows = true)
    {row : ChosenRow} (present : row ∈ rows) (outcome : ChosenOutcome) :
    outcome ∈ row.observed ↔ outcome ∈ selectedOutcomes row.state row.selected :=
  (same_outcome_set_iff _ _).mp ((List.all_eq_true.mp passed) row present) outcome

def referenceEdge (s t : State) : Prop := ∃ slot, step s (slot, t)

theorem checked_full_covers_reachable {rows : List FullRow} (passed : fullChecked rows = true)
    {s : State} (reachable : Path referenceEdge initial s) : s ∈ rows.map FullRow.state := by
  have check := passed
  simp only [fullChecked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at check
  have visit {a b} (path : Path referenceEdge a b) :
      a ∈ rows.map FullRow.state → b ∈ rows.map FullRow.state := by
    induction path with
    | refl => exact id
    | cons edge _ ih =>
      intro found
      obtain ⟨row, present, rfl⟩ := List.mem_map.mp found
      obtain ⟨slot, sem⟩ := edge
      have native := (checked_full_row_exact passed present _).mpr sem
      exact ih (check.2 row present _ native)
  exact visit reachable check.1.2

def connected (seen : List State) : List State → Bool
  | [] => true
  | next :: rest =>
    (decide (next ∈ seen) ||
      seen.any (fun previous => (fullOutcomes previous).any (fun row => decide (row.2 = next)))) &&
      connected (next :: seen) rest

theorem connected_implies_reachable (seen next : List State)
    (passed : connected seen next = true)
    (known : ∀ s ∈ seen, Path referenceEdge initial s) :
    ∀ s ∈ seen ++ next, Path referenceEdge initial s := by
  induction next generalizing seen with
  | nil => simpa using known
  | cons state tail ih =>
    simp only [connected, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq] at passed
    obtain ⟨how, rest⟩ := passed
    have reachable : Path referenceEdge initial state := by
      rcases how with present | ⟨source, earlier, ⟨⟨slot, t⟩, edge, same⟩⟩
      · exact known state present
      change t = state at same
      subst t
      have observed : referenceEdge source state := ⟨slot, (full_outcomes_exact _ _).mp edge⟩
      have appendEdge {a b c} (run : Path referenceEdge a b) (last : referenceEdge b c) :
          Path referenceEdge a c := by
        induction run with
        | refl => exact Path.cons last (Path.refl _)
        | cons step _ inductionHypothesis => exact Path.cons step (inductionHypothesis last)
      exact appendEdge (known source earlier) observed
    have extended : ∀ s ∈ state :: seen, Path referenceEdge initial s := by
      intro s member
      rcases List.mem_cons.mp member with rfl | earlier
      · exact reachable
      · exact known s earlier
    intro s member
    apply ih (state :: seen) rest extended s
    simpa [List.mem_append, List.mem_cons, or_left_comm] using member

theorem checked_states_reachable {rows : List FullRow}
    (passed : connected [initial] (rows.map FullRow.state) = true)
    {s : State} (present : s ∈ rows.map FullRow.state) : Path referenceEdge initial s :=
  connected_implies_reachable [initial] _ passed
    (by intro a member; simp at member; subst a; exact Path.refl _) s
    (List.mem_append_right _ present)

#print axioms full_outcomes_exact
#print axioms checked_full_covers_reachable
#print axioms checked_choice_row_exact
#print axioms checked_states_reachable

end AriaExpansionReference
