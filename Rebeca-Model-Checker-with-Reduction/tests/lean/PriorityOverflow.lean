/- A fragment of untimed Rebeca sufficient for PriorityOverflow.rebeca.
   The dispatching message occupies a slot until its handler completes.
   This file only interprets the handlers in the counterexample. -/
namespace AriaPriority

inductive Actor where
  | idle | worker
  deriving DecidableEq

inductive Message where
  | tick | burst | noop
  deriving DecidableEq

structure State where
  idle : List Message
  worker : List Message
  deriving DecidableEq

inductive Node where
  | ready (state : State)
  | overflow (actor : Actor)
  deriving DecidableEq

def State.queue (s : State) : Actor → List Message
  | .idle => s.idle
  | .worker => s.worker

def State.withQueue (s : State) (actor : Actor) (queue : List Message) : State :=
  match actor with
  | .idle => { s with idle := queue }
  | .worker => { s with worker := queue }

def capacity : Actor → Nat
  | .idle => 3
  | .worker => 2

def sends : Message → List Message
  | .tick => [.tick]
  | .burst => [.noop, .noop, .noop]
  | .noop => []

def run (s : State) (actor : Actor) : Option Node :=
  match s.queue actor with
  | [] => none
  | message :: rest =>
    let outgoing := sends message
    if 1 + rest.length + outgoing.length > capacity actor then
      some (.overflow actor)
    else
      some (.ready (s.withQueue actor (rest ++ outgoing)))

def Full : Node → Node → Prop
  | .ready s, target => ∃ a, run s a = some target
  | .overflow _, _ => False

def rank : Actor → Nat
  | .idle => 1
  | .worker => 2

def HardPriority : Node → Node → Prop
  | .ready s, target =>
    ∃ a, run s a = some target ∧
      ∀ b, (run s b).isSome = true → rank a ≤ rank b
  | .overflow _, _ => False

inductive Path (step : Node → Node → Prop) : Node → Node → Prop where
  | refl (a : Node) : Path step a a
  | snoc {a b c : Node} : Path step a b → step b c → Path step a c

def start : State := ⟨[.tick], [.burst]⟩

theorem full_reaches_overflow : Path Full (.ready start) (.overflow .worker) := by
  apply Path.snoc (Path.refl _)
  exact ⟨.worker, rfl⟩

theorem priority_step_from_start {target : Node}
    (step : HardPriority (.ready start) target) : target = .ready start := by
  obtain ⟨actor, run_eq, minimal⟩ := step
  cases actor with
  | idle =>
    have same : some (Node.ready start) = some target := run_eq
    exact (Option.some.inj same).symm
  | worker =>
    have impossible : 2 ≤ 1 := minimal .idle rfl
    exact (Nat.not_succ_le_self 1 impossible).elim

theorem priority_invariant {target : Node}
    (path : Path HardPriority (.ready start) target) : target = .ready start := by
  induction path with
  | refl => rfl
  | snoc _ edge ih =>
    rw [ih] at edge
    exact priority_step_from_start edge

theorem hard_priority_hides_overflow :
    Path Full (.ready start) (.overflow .worker) ∧
    ¬ Path HardPriority (.ready start) (.overflow .worker) := by
  exact ⟨full_reaches_overflow, fun path => Node.noConfusion (priority_invariant path)⟩

-- Reordering a complete list of candidates, without filtering it, leaves its
-- enabled steps unchanged. Choosing a partial list still needs a POR proof.
def Ordered (order : List Actor) : Node → Node → Prop
  | .ready s, target => ∃ actor ∈ order, run s actor = some target
  | .overflow _, _ => False

theorem candidate_order_preserves_full_steps (order : List Actor)
    (covers : ∀ a, a ∈ order) (source target : Node) :
    Ordered order source target ↔ Full source target := by
  cases source with
  | overflow => exact Iff.rfl
  | ready =>
    constructor
    · intro ⟨actor, _, step⟩
      exact ⟨actor, step⟩
    · intro ⟨actor, step⟩
      exact ⟨actor, covers actor, step⟩

theorem path_congr {a b : Node} {left right : Node → Node → Prop}
    (same : ∀ s t, left s t ↔ right s t) (path : Path left a b) :
    Path right a b := by
  induction path with
  | refl => exact Path.refl _
  | snoc _ edge ih => exact Path.snoc ih ((same _ _).mp edge)

theorem candidate_order_preserves_paths (order : List Actor)
    (covers : ∀ a, a ∈ order) (source target : Node) :
    Path (Ordered order) source target ↔ Path Full source target := by
  exact ⟨path_congr (candidate_order_preserves_full_steps order covers),
    path_congr (fun s t => (candidate_order_preserves_full_steps order covers s t).symm)⟩

#print axioms hard_priority_hides_overflow
#print axioms candidate_order_preserves_paths

end AriaPriority
