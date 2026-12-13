import UntimedHandlerReplay

namespace AriaNativeFullSearch

open AriaCond AriaUntimed AriaUntimedNative AriaUntimedReplay

variable {n : Nat} {M P Store : Type}
abbrev Config (n : Nat) (M P Store : Type) := Configuration n M P Store

/-- The executable scheduling and replay model, with the saved state
    read again at each outcome. Restoration refers to the source
    snapshot, never to the previous branch's result. -/
def batch (model : Model n M P Store) (top : Nat) (restore : Config n M P Store → Config n M P Store)
    (s : Config n M P Store) : List (Slot n × Result n M P Store) :=
  nativeExpansion model (restore s) top (replayDispatch model (restore s))

theorem batch_exact (model : Model n M P Store) (top : Nat)
    (bounded : ∀ a, model.actorPriority a ≤ top)
    (s : Config n M P Store) (fits : ∀ a, (s.queue a).length ≤ model.capacity a)
    (restore : Config n M P Store → Config n M P Store) (restored : restore s = s)
    (slot : Slot n) (result : Result n M P Store) :
    (slot, result) ∈ batch model top restore s ↔ legalStep model s slot result := by
  simp only [batch, restored]
  exact replay_expansion_exact model s top bounded fits slot result

/-- One return from executeRebec: a normal successor and a continuation
    flag, or an exception that leaves the replay loop. -/
inductive Reply (n : Nat) (S : Type) where
  | normal (target : S) (more : Bool)
  | fault (error : Fault n)

def throughFault : List (Outcome n S) → List (Outcome n S)
  | [] => []
  | .normal s :: tail => .normal s :: throughFault tail
  | .fault error :: _ => [.fault error]

/-- The natural index names the observed attempt, independently of
    how the native cursors are stored. Each attempt gets a fresh
    restoration of the original source followed by slot promotion. -/
def runSlot (restore : Saved → Heap) (promote : Heap → Heap) (saved : Saved)
    (execute : Heap → Nat → Reply n S) : Nat → Nat → List (Outcome n S)
  | 0, _ => []
  | fuel + 1, ordinal =>
    match execute (promote (restore saved)) ordinal with
    | .fault error => [.fault error]
    | .normal target more =>
      .normal target :: if more then runSlot restore promote saved execute fuel (ordinal + 1) else []

/-- Local correspondence of an observed attempt with the reference
    order and continuation flag, through the first exception. -/
def Follows (attempt : Nat → Reply n S) : Nat → List (Outcome n S) → Prop
  | _, [] => True
  | i, .fault error :: _ => attempt i = .fault error
  | i, .normal s :: tail =>
    attempt i = .normal s (!tail.isEmpty) ∧ Follows attempt (i + 1) tail

theorem slot_loop_exact (restore : Saved → Heap) (promote : Heap → Heap) (saved : Saved)
    (execute : Heap → Nat → Reply n S) (expected : List (Outcome n S)) (ordinal : Nat)
    (follows : Follows (execute (promote (restore saved))) ordinal expected) :
    runSlot restore promote saved execute expected.length ordinal = throughFault expected := by
  induction expected generalizing ordinal with
  | nil => rfl
  | cons outcome rest ih =>
    cases outcome with
    | fault error =>
      simpa only [runSlot, List.length_cons, throughFault] using
        congrArg (fun reply => match reply with
          | Reply.fault e => [Outcome.fault e]
          | .normal target more => .normal target ::
            if more then runSlot restore promote saved execute rest.length (ordinal + 1) else []) follows
    | normal target =>
      obtain ⟨same, next⟩ := follows
      cases rest with
      | nil => simp [runSlot, same, throughFault]
      | cons first tail =>
        rw [List.length_cons, runSlot, same]
        change Outcome.normal target :: runSlot restore promote saved execute
          (first :: tail).length (ordinal + 1) = _
        rw [ih _ next]
        rfl

def firstFault : List (Slot n × Outcome n S) → Option (Fault n)
  | [] => none
  | (_, .fault error) :: _ => some error
  | (_, .normal _) :: rest => firstFault rest

theorem first_fault_sound {xs : List (Slot n × Outcome n S)} {error : Fault n}
    (reported : firstFault xs = some error) : ∃ slot, (slot, .fault error) ∈ xs := by
  induction xs with
  | nil => simp [firstFault] at reported
  | cons entry rest ih =>
    obtain ⟨slot, outcome⟩ := entry
    cases outcome with
    | normal state =>
      obtain ⟨j, seen⟩ := ih reported
      exact ⟨j, List.mem_cons_of_mem _ seen⟩
    | fault failure =>
      have eq : failure = error := Option.some.inj reported
      subst failure
      exact ⟨slot, List.mem_cons_self⟩

theorem no_first_fault {xs : List (Slot n × Outcome n S)}
    (clean : firstFault xs = none) {slot : Slot n} {error : Fault n} :
    (slot, .fault error) ∉ xs := by
  induction xs with
  | nil => simp
  | cons entry rest ih =>
    obtain ⟨j, outcome⟩ := entry
    cases outcome with
    | fault failure => simp [firstFault] at clean
    | normal state => simpa using ih clean

def successors (xs : List (Slot n × Outcome n S)) : List (S) :=
  xs.filterMap fun
    | (_, .normal state) => some state
    | (_, .fault _) => none

theorem successor_exact {xs : List (Slot n × Outcome n S)} {state : S} :
    state ∈ successors xs ↔ ∃ slot, (slot, .normal state) ∈ xs := by
  constructor
  · intro found
    obtain ⟨⟨slot, out⟩, member, result⟩ := List.mem_filterMap.mp found
    cases out with
    | fault e => cases result
    | normal t =>
      have h : t = state := Option.some.inj result
      subst t
      exact ⟨slot, member⟩
  · intro ⟨slot, item⟩
    exact List.mem_filterMap.mpr ⟨(slot, .normal state), item, rfl⟩

structure Worklist (S : Type) where
  done : List S
  pending : List S

def start (state : S) : Worklist S := ⟨[], [state]⟩

/-- Any worklist order is permitted. A duplicate may be skipped only
    if its state has already been processed. New successors can be
    omitted from insertion when an equal state is already open or done.
    At this boundary byte-table equality must reflect state
    equality. A fault is reported before another state is processed. -/
inductive Advance (expand : S → List (Slot n × Outcome n S)) :
    Worklist S → Worklist S → Prop where
  | reorder : pending.Perm newOrder →
      Advance expand ⟨done, pending⟩ ⟨done, newOrder⟩
  | duplicate : s ∈ done →
      Advance expand ⟨done, s :: pending⟩ ⟨done, pending⟩
  | process : firstFault (expand s) = none →
      (∀ t ∈ added, t ∈ successors (expand s)) →
      (∀ t ∈ successors (expand s), t ∈ s :: done ∨ t ∈ pending ++ added) →
      Advance expand ⟨done, s :: pending⟩ ⟨s :: done, pending ++ added⟩

inductive Verdict (n : Nat) where
  | safe
  | fault (error : Fault n)

inductive Stops (expand : S → List (Slot n × Outcome n S)) :
    Worklist S → Verdict n → Prop where
  | safe : Stops expand ⟨done, []⟩ .safe
  | fault : firstFault (expand s) = some error →
      Stops expand ⟨done, s :: pending⟩ (.fault error)

def Verdict.Correct (model : Model n M P Store) (initial : Config n M P Store) :
    Verdict n → Prop
  | .safe => ∀ error, ¬ reachedFault model initial error
  | .fault error => reachedFault model initial error

variable (model : Model n M P Store) (initial : Config n M P Store)

structure Invariant (w : Worklist (Config n M P Store)) : Prop where
  hasInitial : initial ∈ w.done ∨ initial ∈ w.pending
  relevant : ∀ s, s ∈ w.done ∨ s ∈ w.pending → Path (normalEdge model) initial s
  successorsQueued : ∀ s, s ∈ w.done → ∀ t, normalEdge model s t → t ∈ w.done ∨ t ∈ w.pending
  noFault : ∀ s, s ∈ w.done → ∀ slot error, ¬ legalStep model s slot (.fault error)

private theorem append_edge {model : Model n M P Store} {a b c : Config n M P Store}
    (path : Path (normalEdge model) a b) (edge : normalEdge model b c) :
    Path (normalEdge model) a c := by
  induction path with
  | refl => exact .cons edge (.refl _)
  | cons step _ ih => exact .cons step (ih edge)

variable {model initial}
variable {expand : Config n M P Store → List (Slot n × Result n M P Store)}

theorem invariant_start : Invariant model initial (start initial) := by
  refine ⟨by simp [start], ?_, ?_, ?_⟩
  · intro s found
    have h : s = initial := by simpa [start] using found
    subst s
    exact .refl _
  · simp [start]
  · simp [start]

theorem invariant_advance
    (exactHere : ∀ s, Path (normalEdge model) initial s →
      ∀ slot out, (slot, out) ∈ expand s ↔ legalStep model s slot out)
    {w w' : Worklist (Config n M P Store)} (old : Invariant model initial w)
    (step : Advance expand w w') : Invariant model initial w' := by
  cases step with
  | reorder h =>
    exact ⟨old.hasInitial.imp_right (h.mem_iff.mp), fun s found =>
      old.relevant s (found.imp_right (h.mem_iff.mpr)),
      fun s seen t edge => (old.successorsQueued s seen t edge).imp_right (h.mem_iff.mp), old.noFault⟩
  | duplicate seen =>
    constructor
    · rcases old.hasInitial with done | queued
      · exact .inl done
      · rcases List.mem_cons.mp queued with same | tail
        · exact .inl (same ▸ seen)
        · exact .inr tail
    · intro t found
      exact old.relevant t (found.imp_right (List.mem_cons_of_mem _))
    · intro s expanded t edge
      rcases old.successorsQueued s expanded t edge with done | queued
      · exact .inl done
      · rcases List.mem_cons.mp queued with same | tail
        · exact .inl (same ▸ seen)
        · exact .inr tail
    · exact old.noFault
  | @process s added done pending clean generated covered =>
    have source := old.relevant s (.inr List.mem_cons_self)
    have retain (t : Config n M P Store) (member : t ∈ done ∨ t ∈ s :: pending) :
        t ∈ s :: done ∨ t ∈ pending ++ added := by
      rcases member with inDone | inPending
      · exact .inl (List.mem_cons_of_mem _ inDone)
      · rcases List.mem_cons.mp inPending with rfl | tail
        · exact .inl List.mem_cons_self
        · exact .inr (List.mem_append_left _ tail)
    refine ⟨retain initial old.hasInitial, ?_, ?_, ?_⟩
    · intro t found
      rcases found with expanded | queued
      · rcases List.mem_cons.mp expanded with rfl | seen
        · exact source
        · exact old.relevant t (.inl seen)
      · rcases List.mem_append.mp queued with waiting | next
        · exact old.relevant t (.inr (List.mem_cons_of_mem _ waiting))
        · obtain ⟨slot, item⟩ := successor_exact.mp (generated t next)
          exact append_edge source ⟨slot, (exactHere _ source _ _).mp item⟩
    · intro sourceState expanded t edge
      rcases List.mem_cons.mp expanded with rfl | seen
      · obtain ⟨slot, legal⟩ := edge
        exact covered t (successor_exact.mpr ⟨slot, (exactHere _ source _ _).mpr legal⟩)
      · exact retain t (old.successorsQueued sourceState seen t edge)
    · intro sourceState expanded slot error legal
      rcases List.mem_cons.mp expanded with rfl | seen
      · exact no_first_fault clean ((exactHere _ source _ _).mpr legal)
      · exact old.noFault sourceState seen slot error legal

theorem terminal_exact
    (exactHere : ∀ s, Path (normalEdge model) initial s →
      ∀ slot out, (slot, out) ∈ expand s ↔ legalStep model s slot out)
    {w : Worklist (Config n M P Store)} {v : Verdict n}
    (trace : Path (Advance expand) (start initial) w) (endRun : Stops expand w v) :
    v.Correct model initial := by
  have preserve {a b} (path : Path (Advance expand) a b) :
      Invariant model initial a → Invariant model initial b := by
    induction path with
    | refl => exact id
    | cons step _ ih => exact fun initialInvariant => ih (invariant_advance exactHere initialInvariant step)
  have inv := preserve trace invariant_start
  cases endRun with
  | @safe done =>
    intro error ⟨s, slot, path, legal⟩
    have closure {a b} (travel : Path (normalEdge model) a b) :
        a ∈ done → b ∈ done := by
      induction travel with
      | refl => exact id
      | cons edge _ ih =>
        intro done
        apply ih
        simpa using inv.successorsQueued _ done _ edge
    have first := inv.hasInitial.resolve_right (by simp)
    exact inv.noFault s (closure path first) slot error legal
  | fault observed =>
    obtain ⟨slot, member⟩ := first_fault_sound observed
    have path := inv.relevant _ (.inr List.mem_cons_self)
    exact ⟨_, slot, path, (exactHere _ path _ _).mp member⟩

/-- Benchmark-independent verdict theorem for the modeled full native
    loop. It requires termination and restoration/capacity on states
    that the reference can reach. -/
theorem full_native_terminal
    (top : Nat) (bounded : ∀ a, model.actorPriority a ≤ top)
    (restore : Config n M P Store → Config n M P Store)
    (restored : ∀ s, Path (normalEdge model) initial s → restore s = s)
    (fits : ∀ s, Path (normalEdge model) initial s → ∀ a, (s.queue a).length ≤ model.capacity a)
    {w : Worklist (Config n M P Store)} {v : Verdict n}
    (trace : Path (Advance (batch model top restore)) (start initial) w)
    (endRun : Stops (batch model top restore) w v) :
    v.Correct model initial :=
  terminal_exact (fun s path => batch_exact model top bounded s (fits s path) restore (restored s path))
    trace endRun

#print axioms slot_loop_exact
#print axioms full_native_terminal

end AriaNativeFullSearch
