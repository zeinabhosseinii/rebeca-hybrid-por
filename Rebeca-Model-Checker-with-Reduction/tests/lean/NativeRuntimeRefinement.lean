import NativeFullSearch
import ScalarNativeRefinement

namespace AriaNativeRuntimeRefinement

open AriaLocalSviStorage AriaUntimed AriaUntimedReplay AriaNativeFullSearch AriaCond

/-- Linear probe over an ordered sequence of candidate indices.
    Occupied and unequal cells are skipped, never overwritten. -/
def probe (table : Table) (bytes : List Nat) : List Nat → Option Nat
  | [] => none
  | i :: tail =>
    match table i with
    | none => some i
    | some saved => if saved = bytes then some i else probe table bytes tail

def writeBytes (table : Table) (bytes : List Nat) (i : Nat) : Table :=
  fun j => if j = i then some bytes else table j

theorem probe_hit {table : Table} {bytes : List Nat} {order : List Nat} {i : Nat}
    (found : probe table bytes order = some i) :
    SaveAt bytes i table (writeBytes table bytes i) := by
  induction order with
  | nil => cases found
  | cons j tail ih =>
    cases h : table j with
    | none =>
      have eq : j = i := by simpa [probe, h] using found
      subst j
      exact .insert h
    | some saved =>
      by_cases same : saved = bytes
      · subst saved
        have eq : j = i := by simpa [probe, h] using found
        subst j
        have unchanged : writeBytes table bytes i = table := by
          funext k
          by_cases eq : i = k
          · subst k
            simp [writeBytes, h]
          · simp [writeBytes, Ne.symm eq]
        rw [unchanged]
        exact .reuse h
      · exact ih (by simpa [probe, h, same] using found)

/-- An existing equal state is reached before a free cell if every
    cell preceding its occurrence on the probe path is occupied. This
    is the table invariant required for complete state reuse. -/
theorem probe_reuses_before_free {table : Table} {bytes : List Nat}
    {before after : List Nat} {i : Nat}
    (occupied : ∀ j ∈ before, ∃ old, table j = some old ∧ old ≠ bytes)
    (atCell : table i = some bytes) :
    probe table bytes (before ++ i :: after) = some i := by
  induction before with
  | nil => simp [probe, atCell]
  | cons j rest ih =>
    obtain ⟨old, atHead, mismatch⟩ := occupied j List.mem_cons_self
    simp [probe, atHead, mismatch, ih (fun k hk => occupied k (List.mem_cons_of_mem _ hk))]

def WellPacked (w : Words) (slots width : Nat) : Prop :=
  w.messages.length = slots ∧ w.senders.length = slots ∧
    w.payloads.length = slots ∧ ∀ row ∈ w.payloads, row.length = width

theorem probe_roundtrip {table : Table} {w : Words} {slots width : Nat}
    {order : List Nat} {i : Nat} (packed : WellPacked w slots width)
    (hit : probe table (pack w) order = some i) :
    restore slots width (((writeBytes table (pack w) i) i).getD []) = w := by
  obtain ⟨msg, senders, payloads, fixed⟩ := packed
  have bytes := (save_reads_exact_bytes (probe_hit hit)).1
  rw [bytes, Option.getD_some]
  exact stored_words_roundtrip w slots width msg senders payloads fixed

theorem packed_eq_iff {a b : Words} {slots width : Nat}
    (ha : WellPacked a slots width) (hb : WellPacked b slots width) :
    pack a = pack b ↔ a = b := by
  constructor
  · intro same
    have ra := stored_words_roundtrip a slots width ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
    have rb := stored_words_roundtrip b slots width hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    exact ra.symm.trans ((congrArg (restore slots width) same).trans rb)
  · exact congrArg pack

/-- State-table indices are compared in a shared, immutable view.
    This direction excludes unsound merging even with hash collisions.
    The reverse direction requires the probe-path uniqueness invariant. -/
theorem equal_index_means_equal_state {table : Table} {a b : Words} {slots width i j : Nat}
    (ha : WellPacked a slots width) (hb : WellPacked b slots width)
    (storedA : table i = some (pack a)) (storedB : table j = some (pack b))
    (equal : i = j) : a = b := by
  subst j
  exact (packed_eq_iff ha hb).mp (Option.some.inj (storedA.symm.trans storedB))

/-- Complete equality on a table satisfying the probe-path invariant.
    The same serialized bytes have the same deterministic probe order. -/
theorem state_index_exact {table : Table} {a b : Words} {slots width i j : Nat}
    (order : List Nat → List Nat)
    (ha : WellPacked a slots width) (hb : WellPacked b slots width)
    (storedA : table i = some (pack a)) (storedB : table j = some (pack b))
    (foundA : probe table (pack a) (order (pack a)) = some i)
    (foundB : probe table (pack b) (order (pack b)) = some j) :
    i = j ↔ a = b := by
  constructor
  · exact equal_index_means_equal_state ha hb storedA storedB
  · intro same
    subst b
    exact Option.some.inj (foundA.symm.trans foundB)

/-- C++ increments a used cursor before the comparison, then resets
    exhausted positions. The old position is a valid zero-based index. -/
theorem cursor_increment_representable (index width : Nat)
    (inside : index < width) (bounded : width ≤ 2147483647) :
    (Int32.ofInt (Int.ofNat index) + Int32.ofInt 1).toInt = Int.ofNat (index + 1) := by
  have limit : index + 1 ≤ 2147483647 := by omega
  change (Int32.ofInt (index : Int) + Int32.ofInt 1).toInt = ((index + 1 : Nat) : Int)
  rw [← Int32.ofInt_add, Int32.toInt_ofInt_of_le]
  · omega
  · omega
  · omega

def cppCarry : List Position → List Position × Bool
  | [] => ([], false)
  | p :: rest =>
    if !p.used then
      let (tail, more) := cppCarry rest
      (p :: tail, more)
    else
      let next := (Int32.ofInt (Int.ofNat p.index) + Int32.ofInt 1).toInt
      if next < Int.ofNat p.width then
        ({p with index := next.toNat} :: rest, true)
      else
        let (tail, more) := cppCarry rest
        ({p with index := 0} :: tail, more)

theorem cpp_carry_exact (positions : List Position)
    (valid : ∀ p ∈ positions, p.used = true → p.index < p.width ∧ p.width ≤ 2147483647) :
    cppCarry positions = carry positions := by
  induction positions with
  | nil => rfl
  | cons p rest ih =>
    have tail := ih (fun c hc => valid c (List.mem_cons_of_mem _ hc))
    cases used : p.used with
    | false => simp [cppCarry, carry, used, tail]
    | true =>
      have ⟨inside, width⟩ := valid p List.mem_cons_self used
      have arithmetic := cursor_increment_representable p.index p.width inside width
      rw [cppCarry, carry, used]
      simp only [Bool.not_true, Bool.false_eq_true, if_false, Bool.true_and]
      rw [arithmetic]
      by_cases advances : p.index + 1 < p.width
      · simp [advances] <;> omega
      · simp [advances, tail] <;> omega

/-- The executing actor's promoted head is still in its C++ queue
    during the next-message scan. Other actors are scanned at index 0. -/
def nextQueue (actor a : Fin n) (s : Configuration n M P Store) :
    List (Frame n M P) :=
  if actor = a then (s.queue a).tail else s.queue a

def nextTime (noMessage : Nat) (actor : Fin n) (s : Configuration n M P Store)
    (when : Fin n → Frame n M P → Nat) : List (Fin n) → Nat
  | [] => noMessage
  | a :: rest =>
    let next := nextTime noMessage actor s when rest
    match (nextQueue actor a s).head? with
    | none => next
    | some frame => min (when a frame) next

theorem next_time_sentinel_iff {emptyTime : Nat} {actor : Fin n}
    {s : Configuration n M P Store} {when : Fin n → Frame n M P → Nat}
    (finite : ∀ a frame, (nextQueue actor a s).head? = some frame → when a frame < emptyTime)
    (actors : List (Fin n)) :
    nextTime emptyTime actor s when actors = emptyTime ↔
      ∀ a ∈ actors, nextQueue actor a s = [] := by
  induction actors with
  | nil => simp [nextTime]
  | cons a tail ih =>
    cases q : nextQueue actor a s with
    | nil => simp [nextTime, q, ih]
    | cons frame rest =>
      have early := finite a frame (by simp [q])
      have step := Nat.min_le_left (when a frame) (nextTime emptyTime actor s when tail)
      constructor
      · intro eq
        simp [nextTime, q] at eq
        omega
      · intro all
        have impossible := all a List.mem_cons_self
        simp [q] at impossible

theorem post_dispatch_deadlock_exact {emptyTime : Nat} {actor : Fin n}
    {s : Configuration n M P Store} {when : Fin n → Frame n M P → Nat}
    (finite : ∀ a frame, (nextQueue actor a s).head? = some frame → when a frame < emptyTime) :
    nextTime emptyTime actor s when (List.finRange n) = emptyTime ↔
      ∀ a, nextQueue actor a s = [] := by
  rw [next_time_sentinel_iff finite]
  exact ⟨fun all a => all a (AriaUntimedNative.actor_in_scan a), fun all a _ => all a⟩

def Drained (s : Configuration n M P Store) : Prop :=
  ∀ a, s.queue a = []

/-- The initial scan tests queue occupancy directly. In this case
    there is no promoted head to skip. -/
def initialPending (s : Configuration n M P Store) : Bool :=
  (List.finRange n).any fun a => !(s.queue a).isEmpty

theorem initial_deadlock_exact (s : Configuration n M P Store) :
    initialPending s = false ↔ Drained s := by
  constructor
  · intro empty actor
    cases q : s.queue actor with
    | nil => rfl
    | cons frame rest =>
      have observed : initialPending s = true := List.any_eq_true.mpr
        ⟨actor, AriaUntimedNative.actor_in_scan actor, by simp [q]⟩
      simp [empty] at observed
  · intro drained
    simp [initialPending]
    intro a _
    exact drained a

theorem next_queue_is_finished (actor a : Fin n) (s : Configuration n M P Store) :
    nextQueue actor a s = (s.setQueue actor (s.queue actor).tail).queue a := by
  by_cases same : actor = a
  · subst a
    simp [nextQueue, Configuration.setQueue]
  · simp [nextQueue, Configuration.setQueue, same, Ne.symm same]

theorem post_dispatch_reports_drained {emptyTime : Nat} {actor : Fin n}
    {s : Configuration n M P Store} {when : Fin n → Frame n M P → Nat}
    (finite : ∀ a frame, (nextQueue actor a s).head? = some frame → when a frame < emptyTime) :
    nextTime emptyTime actor s when (List.finRange n) = emptyTime ↔
      Drained (s.setQueue actor (s.queue actor).tail) := by
  rw [post_dispatch_deadlock_exact finite]
  simp only [next_queue_is_finished, Drained]

/-- At successful completion every examined successor must pass the
    deadlock check. Induction on paths then covers the initial state
    and every later reachable state, independently of search order. -/
theorem completed_no_reachable_deadlock
    {model : Model n M P Store} {initial : Configuration n M P Store}
    {done : List (Configuration n M P Store)}
    (closed : Invariant model initial ⟨done, []⟩)
    (initialCheck : initialPending initial = true)
    (checkedSuccessors : ∀ s ∈ done, ∀ t, normalEdge model s t → ¬ Drained t)
    {s : Configuration n M P Store} (reached : Path (normalEdge model) initial s) :
    ¬ Drained s := by
  have invariant {a b} (path : Path (normalEdge model) a b) :
      a ∈ done → ¬ Drained a → ¬ Drained b := by
    induction path with
    | refl => exact fun _ clear => clear
    | cons edge _ ih =>
      intro visited _
      apply ih
      · simpa using closed.successorsQueued _ visited _ edge
      · exact checkedSuccessors _ visited _ edge
  apply invariant reached
  · simpa using closed.hasInitial
  · intro drained
    have contradictory := (initial_deadlock_exact initial).mpr drained
    simp [initialCheck] at contradictory

#print axioms probe_roundtrip
#print axioms equal_index_means_equal_state
#print axioms cpp_carry_exact
#print axioms post_dispatch_deadlock_exact
#print axioms completed_no_reachable_deadlock

end AriaNativeRuntimeRefinement
