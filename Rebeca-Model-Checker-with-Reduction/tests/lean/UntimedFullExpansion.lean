import ExpansionCoverage

namespace AriaUntimed

open AriaCond AriaExpansion

/-- Scheduler-visible frames are complete: the selected handler can read
    both its arguments and its sender. -/
structure Frame (actors : Nat) (Message Payload : Type) where
  sender : Fin actors
  message : Message
  payload : Payload

structure Configuration (actors : Nat) (Message Payload Store : Type) where
  store : Store
  queue : Fin actors → List (Frame actors Message Payload)

inductive Fault (actors : Nat) where
  | assertion (actor : Fin actors)
  | overflow (receiver : Fin actors)
  deriving DecidableEq

inductive Outcome (actors : Nat) (Configuration : Type) where
  | normal (state : Configuration)
  | fault (failure : Fault actors)

abbrev Actor := Fin
abbrev Queues (n : Nat) (M P : Type) := Fin n → List (Frame n M P)

variable {n : Nat} {M P Store : Type}

def Configuration.setQueue (s : Configuration n M P Store) (actor : Actor n)
    (queue : List (Frame n M P)) : Configuration n M P Store :=
  {s with queue := fun i => if i = actor then queue else s.queue i}

/-- Finite atomic handler control flow. Operands are pure functions of
    the current configuration; the handler builder binds the frame
    payload, sender and receiving actor. Faults stop the current branch. -/
inductive Command (n : Nat) (M P Store : Type) where
  | skip
  | update (assign : Store → Store)
  | send (receiver : Actor n) (frame : Configuration n M P Store → Frame n M P)
  | assert (test : Configuration n M P Store → Bool)
  | seq (first second : Command n M P Store)
  | branch (test : Configuration n M P Store → Bool) (yes no : Command n M P Store)
  | choose (left right : Command n M P Store)

structure Model (n : Nat) (M P Store : Type) where
  capacity : Actor n → Nat
  actorPriority : Actor n → Nat
  messagePriority : Actor n → Frame n M P → Nat
  -- Insertion order is a parameter of the reference. Queue capacity
  -- uses the pre-insertion length, with the dispatching head still present.
  insert : Actor n → List (Frame n M P) → Frame n M P → List (Frame n M P)
  handler : Actor n → Frame n M P → Command n M P Store

abbrev Result (n : Nat) (M P Store : Type) := Outcome n (Configuration n M P Store)

def primitiveSend (model : Model n M P Store) (s : Configuration n M P Store)
    (receiver : Actor n) (frame : Frame n M P) : Result n M P Store :=
  if (s.queue receiver).length < model.capacity receiver then
    .normal (s.setQueue receiver (model.insert receiver (s.queue receiver) frame))
  else .fault (.overflow receiver)

def primitiveAssert (actor : Actor n) (s : Configuration n M P Store)
    (test : Bool) : Result n M P Store :=
  if test then .normal s else .fault (.assertion actor)

theorem pending_head_can_fill_self_queue (model : Model n M P Store)
    (s : Configuration n M P Store) (actor : Actor n) (frame : Frame n M P)
    (full : model.capacity actor ≤ (s.queue actor).length) :
    primitiveSend model s actor frame = .fault (.overflow actor) := by
  simp [primitiveSend, Nat.not_lt_of_ge full]

theorem false_assertion_fault (actor : Actor n) (s : Configuration n M P Store) :
    primitiveAssert actor s false = .fault (.assertion actor) :=
  rfl

def continueWith (outcome : Result n M P Store)
    (resume : Configuration n M P Store → List (Result n M P Store)) :
    List (Result n M P Store) :=
  match outcome with
  | .normal state => resume state
  | .fault failure => [.fault failure]

def run (model : Model n M P Store) (actor : Actor n) :
    Command n M P Store → Configuration n M P Store → List (Result n M P Store)
  | .skip, s => [.normal s]
  | .update assign, s => [.normal {s with store := assign s.store}]
  | .send receiver frame, s => [primitiveSend model s receiver (frame s)]
  | .assert test, s => [primitiveAssert actor s (test s)]
  | .seq first second, s =>
    (run model actor first s).flatMap (fun x => continueWith x (run model actor second))
  | .branch test yes no, s => if test s then run model actor yes s else run model actor no s
  | .choose left right, s => run model actor left s ++ run model actor right s

/-- Relational semantics does not use outcome enumeration. -/
inductive Executes (model : Model n M P Store) (actor : Actor n) :
    Command n M P Store → Configuration n M P Store → Result n M P Store → Prop where
  | skip : Executes model actor .skip s (.normal s)
  | update : Executes model actor (.update f) s (.normal {s with store := f s.store})
  | send : Executes model actor (.send receiver make) s (primitiveSend model s receiver (make s))
  | assert : Executes model actor (.assert test) s (primitiveAssert actor s (test s))
  | seq : Executes model actor first s (.normal mid) → Executes model actor second mid out →
      Executes model actor (.seq first second) s out
  | seqFault {error : Fault n} : Executes model actor first s (.fault error) →
      Executes model actor (.seq first second) s (.fault error)
  | yes : test s = true → Executes model actor yes s out → Executes model actor (.branch test yes no) s out
  | no : test s = false → Executes model actor no s out → Executes model actor (.branch test yes no) s out
  | left : Executes model actor left s out → Executes model actor (.choose left right) s out
  | right : Executes model actor right s out → Executes model actor (.choose left right) s out

theorem run_sound {model : Model n M P Store} {actor : Actor n}
    {cmd : Command n M P Store} {s : Configuration n M P Store} {out : Result n M P Store}
    (member : out ∈ run model actor cmd s) : Executes model actor cmd s out := by
  induction cmd generalizing s out with
  | skip =>
    simp [run] at member
    subst out
    exact .skip
  | update f =>
    simp [run] at member
    subst out
    exact .update
  | send dest make =>
    simp [run] at member
    subst out
    exact .send
  | assert test =>
    simp [run] at member
    subst out
    exact .assert
  | seq first second ihFirst ihSecond =>
    obtain ⟨mid, ran, next⟩ := List.mem_flatMap.mp member
    cases mid with
    | normal state => exact .seq (ihFirst ran) (ihSecond next)
    | fault failure =>
      simp [continueWith] at next
      subst out
      exact .seqFault (ihFirst ran)
  | branch test yes no ihYes ihNo =>
    cases h : test s with
    | true => exact .yes h (ihYes (by simpa [run, h] using member))
    | false => exact .no h (ihNo (by simpa [run, h] using member))
  | choose left right ihLeft ihRight =>
    rcases List.mem_append.mp member with l | r
    · exact .left (ihLeft l)
    · exact .right (ihRight r)

theorem run_complete {model : Model n M P Store} {actor : Actor n}
    {cmd : Command n M P Store} {s : Configuration n M P Store} {out : Result n M P Store}
    (legal : Executes model actor cmd s out) : out ∈ run model actor cmd s := by
  induction legal with
  | skip => simp [run]
  | update => simp [run]
  | send => simp [run]
  | assert => simp [run]
  | seq _ _ first second => exact List.mem_flatMap.mpr ⟨_, first, second⟩
  | seqFault _ first => exact List.mem_flatMap.mpr ⟨_, first, by simp [continueWith]⟩
  | yes h _ ih => simpa [run, h] using ih
  | no h _ ih => simpa [run, h] using ih
  | left _ ih => exact List.mem_append_left _ ih
  | right _ ih => exact List.mem_append_right _ ih

def actorReady (model : Model n M P Store) (s : Configuration n M P Store)
    (actor : Actor n) : Bool :=
  !(s.queue actor).isEmpty &&
    !(List.finRange n).any (fun other =>
      !(s.queue other).isEmpty && decide (model.actorPriority other < model.actorPriority actor))

def equalPriorityPrefix (model : Model n M P Store) (actor : Actor n)
    (queue : List (Frame n M P)) : List (Frame n M P) :=
  match queue with
  | [] => []
  | first :: rest =>
    first :: rest.takeWhile (fun frame => model.messagePriority actor frame ==
      model.messagePriority actor first)

abbrev Slot (n : Nat) := Actor n × Nat

def readySlots (model : Model n M P Store) (s : Configuration n M P Store) : List (Slot n) :=
  (List.finRange n).flatMap fun actor =>
    if actorReady model s actor then
      (List.range (equalPriorityPrefix model actor (s.queue actor)).length).map (actor, ·)
    else []

def ready (model : Model n M P Store) (s : Configuration n M P Store) (slot : Slot n) : Prop :=
  actorReady model s slot.1 = true ∧
    slot.2 < (equalPriorityPrefix model slot.1 (s.queue slot.1)).length

theorem ready_slots_exact (model : Model n M P Store) (s : Configuration n M P Store) (slot : Slot n) :
    slot ∈ readySlots model s ↔ ready model s slot := by
  rcases slot with ⟨actor, index⟩
  simp only [readySlots, List.mem_flatMap, ready]
  constructor
  · intro ⟨a, _, contains⟩
    split at contains
    next condition =>
      obtain ⟨i, within, equality⟩ := List.mem_map.mp contains
      cases equality
      exact ⟨condition, List.mem_range.mp within⟩
    next impossible => simp at contains
  · intro ⟨eligible, within⟩
    have position : actor.val < (List.finRange n).length := by simpa only [List.length_finRange] using actor.isLt
    have occurs : actor ∈ List.finRange n := by
      simpa using (List.getElem_mem position)
    exact ⟨actor, occurs, by simp [eligible, List.mem_map, within]⟩

def promoteFrame (s : Configuration n M P Store) (slot : Slot n) (frame : Frame n M P) :=
  s.setQueue slot.1 (frame :: (s.queue slot.1).eraseIdx slot.2)

def finish (actor : Actor n) : Result n M P Store → Result n M P Store
  | .normal s => .normal (s.setQueue actor (s.queue actor).tail)
  | .fault failure => .fault failure

def dispatch (model : Model n M P Store) (s : Configuration n M P Store) (slot : Slot n) :
    List (Result n M P Store) :=
  match (s.queue slot.1)[slot.2]? with
  | none => []
  | some frame =>
    (run model slot.1 (model.handler slot.1 frame) (promoteFrame s slot frame)).map (finish slot.1)

def legalStep (model : Model n M P Store) (s : Configuration n M P Store)
    (slot : Slot n) (result : Result n M P Store) : Prop :=
  ready model s slot ∧ ∃ frame intermediate,
    (s.queue slot.1)[slot.2]? = some frame ∧
    Executes model slot.1 (model.handler slot.1 frame) (promoteFrame s slot frame) intermediate ∧
    finish slot.1 intermediate = result

def expand (model : Model n M P Store) (s : Configuration n M P Store) :
    List (Slot n × Result n M P Store) :=
  enumerate (fun slot => (dispatch model s slot).map (slot, ·)) (readySlots model s)

theorem full_expand_exact (model : Model n M P Store) (s : Configuration n M P Store)
    (slot : Slot n) (result : Result n M P Store) :
    (slot, result) ∈ expand model s ↔ legalStep model s slot result := by
  constructor
  · intro member
    obtain ⟨selected, enabled, returned⟩ := enumerate_exact _ _ _ |>.mp member
    obtain ⟨branch, ran, h⟩ := List.mem_map.mp returned
    cases h
    refine ⟨(ready_slots_exact _ _ _).mp enabled, ?_⟩
    cases selectedFrame : (s.queue slot.1)[slot.2]? with
    | none => simp [dispatch, selectedFrame] at ran
    | some frame =>
      obtain ⟨out, member, same⟩ := List.mem_map.mp (by simpa [dispatch, selectedFrame] using ran)
      exact ⟨frame, out, rfl, run_sound member, same⟩
  · intro ⟨enabled, frame, out, found, runs, returned⟩
    apply (enumerate_exact _ _ _).mpr
    refine ⟨slot, (ready_slots_exact _ _ _).mpr enabled, List.mem_map.mpr ⟨result, ?_, rfl⟩⟩
    simp only [dispatch, found]
    exact List.mem_map.mpr ⟨out, run_complete runs, returned⟩

/-- Successful outcomes enqueue another state. A fault is a terminal
    outcome of its dispatch, not a silently discarded normal state. -/
def normalEdge (model : Model n M P Store) (s t : Configuration n M P Store) : Prop :=
  ∃ slot, legalStep model s slot (.normal t)

def reachedFault (model : Model n M P Store) (initial : Configuration n M P Store)
    (fault : Fault n) : Prop :=
  ∃ state slot, Path (normalEdge model) initial state ∧ legalStep model state slot (.fault fault)

/-- A completed full worklist explores every normal outcome of each
    processed state and records every fault outcome. All processed
    states have a legal path from the initial configuration. -/
structure Completed (model : Model n M P Store) (initial : Configuration n M P Store) where
  seen : Configuration n M P Store → Prop
  faults : Fault n → Prop
  starts : seen initial
  closes : ∀ {s slot t}, seen s → (slot, .normal t) ∈ expand model s → seen t
  reports : ∀ {s slot error}, seen s → (slot, .fault error) ∈ expand model s → faults error
  witnessedState : ∀ {s}, seen s → Path (normalEdge model) initial s
  witnessedError : ∀ {error}, faults error →
    ∃ s slot, seen s ∧ (slot, .fault error) ∈ expand model s

theorem completed_full_exact (model : Model n M P Store) (initial : Configuration n M P Store)
    (search : Completed model initial) :
    (∀ s, search.seen s ↔ Path (normalEdge model) initial s) ∧
    (∀ err, search.faults err ↔ reachedFault model initial err) := by
  have reached : ∀ {s}, Path (normalEdge model) initial s → search.seen s := by
    intro s path
    apply completed_search_covers_chosen_paths ⟨search.seen, normalEdge model⟩ _ _ search.starts path
    intro a b seen ⟨slot, edge⟩
    exact search.closes seen ((full_expand_exact _ _ _ _).mpr edge)
  refine ⟨fun _ => ⟨search.witnessedState, reached⟩, ?_⟩
  intro err
  constructor
  · intro observed
    obtain ⟨s, slot, seen, exported⟩ := search.witnessedError observed
    exact ⟨s, slot, search.witnessedState seen, (full_expand_exact _ _ _ _).mp exported⟩
  · intro ⟨s, slot, path, edge⟩
    exact search.reports (reached path) ((full_expand_exact _ _ _ _).mpr edge)

#print axioms full_expand_exact
#print axioms completed_full_exact

end AriaUntimed
