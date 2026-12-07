import UntimedFullExpansion

namespace AriaUntimedNative

open AriaUntimed AriaExpansion AriaCond

variable {n : Nat} {M P Store : Type}

/-- Native arrays use an empty sentinel after the occupied positions.
    With equal arrival times, the prefix loop tests only occupancy
    and equality with the priority of the first frame. -/
def scanTail (priority : α → Nat) (headPriority : Nat) : List (Option α) → Nat
  | some frame :: rest =>
    if priority frame = headPriority then 1 + scanTail priority headPriority rest else 0
  | _ => 0

def scanPacked (priority : α → Nat) : List (Option α) → Nat
  | some frame :: rest => 1 + scanTail priority (priority frame) rest
  | _ => 0

theorem scan_packed_tail (priority : α → Nat) (headPriority : Nat) (queue : List α)
    (padding : Nat) :
    scanTail priority headPriority (queue.map some ++ List.replicate padding none) =
      (queue.takeWhile (fun frame => priority frame == headPriority)).length := by
  induction queue with
  | nil => cases padding <;> rfl
  | cons frame queue ih =>
    by_cases same : priority frame = headPriority
    · simp [scanTail, List.takeWhile_cons, same, ih, Nat.add_comm]
    · simp [scanTail, List.takeWhile_cons, same]

theorem packed_prefix_exact (model : Model n M P Store) (actor : Actor n)
    (queue : List (Frame n M P)) (padding : Nat) :
    scanPacked (model.messagePriority actor) (queue.map some ++ List.replicate padding none) =
      (equalPriorityPrefix model actor queue).length := by
  cases queue with
  | nil => cases padding <;> rfl
  | cons frame queue =>
    simp [scanPacked, equalPriorityPrefix, scan_packed_tail, Nat.add_comm]

/-- The native first pass folds min over actors with pending work.
    INT_MAX is represented by top, an upper bound on actor priorities. -/
def minPending (model : Model n M P Store) (s : Configuration n M P Store)
    (top : Nat) (actors : List (Actor n)) : Nat :=
  actors.foldl
    (fun best actor => if (s.queue actor).isEmpty then best else min best (model.actorPriority actor))
    top

theorem le_min_pending (model : Model n M P Store) (s : Configuration n M P Store)
    (top bound : Nat) (actors : List (Actor n)) :
    bound ≤ minPending model s top actors ↔ bound ≤ top ∧
      ∀ a ∈ actors, (s.queue a).isEmpty = false → bound ≤ model.actorPriority a := by
  induction actors generalizing top with
  | nil => simp [minPending]
  | cons first tail ih =>
    rw [show minPending model s top (first :: tail) =
      minPending model s (if (s.queue first).isEmpty then top else min top (model.actorPriority first))
        tail from rfl, ih]
    cases h : (s.queue first).isEmpty <;>
      simp only [h, Bool.false_eq_true, if_false, if_true, Nat.le_min, List.forall_mem_cons,
        Bool.true_eq_false, eq_self, true_implies, false_implies, true_and, and_assoc]

theorem min_pending_le_actor (model : Model n M P Store) (s : Configuration n M P Store)
    (top : Nat) (actors : List (Actor n)) {actor : Actor n} (member : actor ∈ actors)
    (nonempty : (s.queue actor).isEmpty = false) :
    minPending model s top actors ≤ model.actorPriority actor :=
  ((le_min_pending model s top _ actors).mp (Nat.le_refl _)).2 actor member nonempty

theorem actor_in_scan (actor : Actor n) : actor ∈ List.finRange n := by
  have within : actor.val < (List.finRange n).length := by
    simpa only [List.length_finRange] using actor.isLt
  simpa using List.getElem_mem within

def nativeActorReady (model : Model n M P Store) (s : Configuration n M P Store)
    (top : Nat) (actor : Actor n) : Bool :=
  !(s.queue actor).isEmpty &&
    (model.actorPriority actor == minPending model s top (List.finRange n))

theorem native_actor_ready_exact (model : Model n M P Store) (s : Configuration n M P Store)
    (top : Nat) (bounded : ∀ a, model.actorPriority a ≤ top) (actor : Actor n) :
    nativeActorReady model s top actor = actorReady model s actor := by
  apply Bool.eq_iff_iff.mpr
  simp only [nativeActorReady, actorReady, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.any_eq_false]
  constructor
  · intro ⟨nonempty, chosen⟩
    refine ⟨nonempty, ?_⟩
    intro other member
    cases empty : (s.queue other).isEmpty with
    | true => simp
    | false =>
      have bound := min_pending_le_actor model s top _ member empty
      rw [← chosen] at bound
      simp [Nat.not_lt_of_ge bound]
  · intro ⟨nonempty, noEarlier⟩
    refine ⟨nonempty, Nat.le_antisymm ?_ (min_pending_le_actor model s top _ (actor_in_scan actor) nonempty)⟩
    apply (le_min_pending model s top _ _).mpr
    refine ⟨bounded actor, fun a member active => ?_⟩
    have rejected := noEarlier a member
    simpa [active, Nat.not_lt] using rejected

theorem packed_scan_fits_capacity (priority : α → Nat) (queue : List α) (capacity : Nat)
    (fits : queue.length ≤ capacity) :
    scanPacked priority ((queue.map some ++ List.replicate (capacity - queue.length) none).take capacity) =
      scanPacked priority (queue.map some ++ List.replicate (capacity - queue.length) none) := by
  rw [List.take_of_length_le]
  simpa using Nat.le_of_eq (Nat.add_sub_of_le fits)


def nativeSlots (model : Model n M P Store) (s : Configuration n M P Store) (top : Nat) :
    List (Slot n) :=
  (List.finRange n).flatMap fun actor =>
    if nativeActorReady model s top actor then
      let queue := s.queue actor
      let slots := scanPacked (model.messagePriority actor)
        ((queue.map some ++ List.replicate (model.capacity actor - queue.length) none).take
          (model.capacity actor))
      (List.range slots).map (actor, ·)
    else []

theorem native_slots_eq (model : Model n M P Store) (s : Configuration n M P Store)
    (top : Nat) (bounded : ∀ a, model.actorPriority a ≤ top)
    (fits : ∀ a, (s.queue a).length ≤ model.capacity a) :
    nativeSlots model s top = readySlots model s := by
  unfold nativeSlots readySlots
  congr 1
  funext actor
  simp only [native_actor_ready_exact model s top bounded actor,
    packed_scan_fits_capacity _ _ _ (fits actor), packed_prefix_exact]

/-- This is the boundary of the native adapter. Its replay provider may
    use any implementation; it must return the exact dispatch outcomes.
    The scheduler and occurrence loop have independent proofs above. -/
def nativeExpansion (model : Model n M P Store) (s : Configuration n M P Store)
    (top : Nat) (replay : Slot n → List (Result n M P Store)) :
    List (Slot n × Result n M P Store) :=
  enumerate (fun slot => (replay slot).map (slot, ·)) (nativeSlots model s top)

theorem native_expansion_exact (model : Model n M P Store) (s : Configuration n M P Store)
    (top : Nat) (bounded : ∀ a, model.actorPriority a ≤ top)
    (fits : ∀ a, (s.queue a).length ≤ model.capacity a)
    (replay : Slot n → List (Result n M P Store))
    (replayExact : ∀ slot result, result ∈ replay slot ↔ result ∈ dispatch model s slot)
    (slot : Slot n) (result : Result n M P Store) :
    (slot, result) ∈ nativeExpansion model s top replay ↔ legalStep model s slot result := by
  unfold nativeExpansion
  rw [native_slots_eq model s top bounded fits, ← full_expand_exact model s slot result]
  unfold expand
  simp only [enumerate_exact, List.mem_map, replayExact]

/-- The native choice cursor visits numeric positions. Different
    positions may intentionally evaluate to the same value. -/
def indexedReplay (options : List α) (first remaining : Nat) : List α :=
  ((List.range remaining).map (first + ·)).filterMap (fun i => options[i]?)

theorem indexed_replay_exact (options : List α) (value : α) :
    value ∈ indexedReplay options 0 options.length ↔ value ∈ options := by
  simp only [indexedReplay, Nat.zero_add, List.map_id_fun, List.mem_filterMap, List.mem_range]
  constructor
  · intro ⟨i, _, found⟩
    exact List.mem_of_getElem? found
  · intro member
    obtain ⟨i, found⟩ := List.getElem?_of_mem member
    exact ⟨i, by simpa using List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1, found⟩


/-- Actual control flow of one active indexed choice site. The bound
    is mathematical; a native site also requires the cursor and count
    to fit its C++ integer type. -/
def cursorPositions (count first : Nat) : Nat → List Nat
  | 0 => []
  | remaining + 1 =>
    if first < count then
      first :: (if first + 1 < count then cursorPositions count (first + 1) remaining else [])
    else []

theorem cursor_positions_exact (count first remaining : Nat)
    (fits : first + remaining = count) :
    cursorPositions count first remaining = (List.range remaining).map (first + ·) := by
  induction remaining generalizing first with
  | zero => rfl
  | succ remaining ih =>
    have inside : first < count := by omega
    by_cases next : first + 1 < count
    · have rest : first + 1 + remaining = count := by omega
      simp [cursorPositions, inside, next, ih _ rest, List.range_succ_eq_map,
        List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · have exhausted : remaining = 0 := by omega
      subst remaining
      simp [cursorPositions, inside, next, List.range_succ_eq_map]

theorem native_single_choice_exact (options : List α) (value : α) :
    value ∈ (cursorPositions options.length 0 options.length).filterMap (fun i => options[i]?) ↔
      value ∈ options := by
  rw [cursor_positions_exact _ _ _ (by simp)]
  exact indexed_replay_exact options value


/-- The native insertion starts at the last occupied slot. Scanning
    the reversed queue abstracts its adjacent swaps. The comparison is
    strict: existing frames that compare equal stay before a new frame. -/
def bubbleBack (less : α → α → Bool) (frame : α) : List α → List α
  | [] => [frame]
  | previous :: rest =>
    if less frame previous then previous :: bubbleBack less frame rest
    else frame :: previous :: rest

def insertQueued (less : α → α → Bool) (selfSend : Bool) (queue : List α) (frame : α) : List α :=
  match selfSend, queue with
  | true, head :: rest => head :: (bubbleBack less frame rest.reverse).reverse
  | _, _ => (bubbleBack less frame queue.reverse).reverse

theorem bubble_back_length (less : α → α → Bool) (frame : α) (queue : List α) :
    (bubbleBack less frame queue).length = queue.length + 1 := by
  induction queue with
  | nil => rfl
  | cons previous rest ih =>
    cases same : less frame previous <;> simp [bubbleBack, same, ih]

theorem insertion_adds_one_frame (less : α → α → Bool) (selfSend : Bool)
    (queue : List α) (frame : α) :
    (insertQueued less selfSend queue frame).length = queue.length + 1 := by
  cases selfSend <;> cases queue <;> simp [insertQueued, bubble_back_length]

theorem self_send_keeps_running_head (less : α → α → Bool) (head newFrame : α) (rest : List α) :
    (insertQueued less true (head :: rest) newFrame).head? = some head :=
  rfl

/-- A stop-on-first-fault checker has a different contract from an
    exhaustive diagnostic graph. A completed fault-free worklist rules
    out any reachable fault when all dispatches satisfy the adapter. -/
theorem complete_without_fault_is_safe
    (model : Model n M P Store) (initial : Configuration n M P Store)
    (search : Completed model initial) (noReport : ∀ fault, ¬ search.faults fault) :
    ∀ fault, ¬ reachedFault model initial fault := by
  intro fault possible
  exact noReport fault ((completed_full_exact model initial search).2 fault |>.mpr possible)

#print axioms native_actor_ready_exact
#print axioms native_slots_eq
#print axioms native_expansion_exact
#print axioms indexed_replay_exact
#print axioms native_single_choice_exact
#print axioms insertion_adds_one_frame
#print axioms self_send_keeps_running_head

end AriaUntimedNative
