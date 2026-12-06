import ClosedRegion

/- A reference semantics and send scanner for the admitted AST fragment.
   Expressions are pure functions of actor-local data. Send targets are
   resolved before scanning, and each dynamic send produces one frame.
   The trace lists attempted sends in execution order; it can be cut at
   an error without increasing the number of frames. -/
namespace AriaSendAnalysis

open AriaClosedRegion

variable {Actor Store : Type}

inductive Program (Actor Store : Type) where
  | skip
  | assign (update : Store → Store)
  | send (target : Actor) (payload : Store → Int)
  | seq (first second : Program Actor Store)
  | branch (test : Store → Bool) (yes no : Program Actor Store)

def targets : Program Actor Store → List Actor
  | .skip | .assign _ => []
  | .send actor _ => [actor]
  | .seq first second => targets first ++ targets second
  | .branch _ yes no => targets yes ++ targets no

def execute : Program Actor Store → Store → Store × List (Frame Actor)
  | .skip, state => (state, [])
  | .assign update, state => (update state, [])
  | .send actor payload, state => (state, [⟨actor, payload state⟩])
  | .seq first second, state =>
    let (middle, sentFirst) := execute first state
    let (finish, sentSecond) := execute second middle
    (finish, sentFirst ++ sentSecond)
  | .branch test yes no, state =>
    if test state then execute yes state else execute no state

/-- Preserve multiplicity: every dynamic send comes from a distinct
    syntactic send occurrence, in the same relative order. -/
theorem runtime_targets_sublist (program : Program Actor Store) (state : Store) :
    ((execute program state).2.map Frame.target).Sublist (targets program) := by
  induction program generalizing state with
  | skip => exact List.Sublist.slnil
  | assign => exact List.Sublist.slnil
  | send => exact List.Sublist.refl _
  | seq first second ihFirst ihSecond =>
    simpa [execute, targets] using
      (ihFirst state).append (ihSecond (execute first state).1)
  | branch test yes no ihYes ihNo =>
    cases active : test state with
    | true =>
      simpa [execute, targets, active] using
        (ihYes state).trans (List.sublist_append_left (targets yes) (targets no))
    | false =>
      simpa [execute, targets, active] using
        (ihNo state).trans (List.sublist_append_right (targets yes) (targets no))

def maySend (handlers : Actor → List (Program Actor Store)) (source target : Actor) : Prop :=
  ∃ program ∈ handlers source, target ∈ targets program

theorem actual_send_is_graph_edge (handlers : Actor → List (Program Actor Store))
    {source : Actor} {program : Program Actor Store} (registered : program ∈ handlers source)
    {state : Store} {frame : Frame Actor} (sent : frame ∈ (execute program state).2) :
    maySend handlers source frame.target := by
  exact ⟨program, registered, (runtime_targets_sublist program state).subset
    (List.mem_map_of_mem sent)⟩

/-- The conservative count bounds sends to any chosen region. -/
theorem actual_send_count_le (program : Program Actor Store) (state : Store)
    (inside : Actor → Bool) :
    ((((execute program state).2.map Frame.target).filter inside).length)
      ≤ ((targets program).filter inside).length :=
  ((runtime_targets_sublist program state).filter inside).length_le

/-- The same bound in terms of actual frames, including a partial send
    trace ending at a failed enqueue. -/
theorem attempted_region_frames_le (program : Program Actor Store) (state : Store)
    (inside : Actor → Bool) {attempted : List (Frame Actor)}
    (trace : attempted.Sublist (execute program state).2) :
    (attempted.filter (fun frame => inside frame.target)).length
      ≤ ((targets program).filter inside).length := by
  have mapped := ((trace.map Frame.target).trans (runtime_targets_sublist program state)).filter inside
  simpa [List.filter_map] using mapped.length_le

theorem checked_handler_emits_at_most_one (program : Program Actor Store) (state : Store)
    (inside : Actor → Bool) (accepted : ((targets program).filter inside).length ≤ 1) :
    ((execute program state).2.filter (fun frame => inside frame.target)).length ≤ 1 :=
  Nat.le_trans (attempted_region_frames_le program state inside (List.Sublist.refl _)) accepted

theorem outside_emits_no_region_messages
    (handlers : Actor → List (Program Actor Store)) (receiver source : Actor)
    (program : Program Actor Store) (registered : program ∈ handlers source) (state : Store)
    (external : ¬ InRegion (maySend handlers) receiver source)
    (inside : Actor → Bool)
    (agrees : ∀ actor, inside actor = true ↔ InRegion (maySend handlers) receiver actor) :
    (execute program state).2.filter (fun frame => inside frame.target) = [] := by
  apply no_incoming_from_outside external
  intro frame present
  obtain ⟨sent, targetInside⟩ := List.mem_filter.mp present
  exact ⟨actual_send_is_graph_edge handlers registered sent,
    (agrees frame.target).mp targetInside⟩

-- Conservatively allow any registered body for the frame's receiver.
-- This overapproximates dispatch by a concrete message-server identifier.
def HandlerRun (handlers : Actor → List (Program Actor Store)) (inside : Actor → Bool)
    (frame : Frame Actor) (before after : Store) (emitted : List (Frame Actor)) : Prop :=
  ∃ program ∈ handlers frame.target,
    after = (execute program before).1 ∧
    emitted = (execute program before).2.filter (fun sent => inside sent.target)

theorem scanned_programs_keep_one_frame
    (handlers : Actor → List (Program Actor Store)) (receiver : Actor)
    (outsideStep : Actor → Store → Store → Prop)
    (inside : Actor → Bool) (initialization : Program Actor Store) (initialStore : Store)
    (seedBound : ((targets initialization).filter inside).length ≤ 1)
    (handlerBound : ∀ actor program, InRegion (maySend handlers) receiver actor →
      program ∈ handlers actor → ((targets program).filter inside).length ≤ 1)
    {final : Configuration Actor Store}
    (path : AriaCond.Path (Step (maySend handlers) receiver outsideStep (HandlerRun handlers inside))
      ⟨(execute initialization initialStore).1,
        (execute initialization initialStore).2.filter (fun f => inside f.target)⟩ final) :
    final.frames.length ≤ 1 := by
  apply one_frame_reachable _ _ path
  · intro frame before after emitted member run
    obtain ⟨program, registered, _, rfl⟩ := run
    exact checked_handler_emits_at_most_one program before inside
      (handlerBound frame.target program member registered)
  · exact checked_handler_emits_at_most_one initialization initialStore inside seedBound

-- The admitted handler consists of a single parameter guard and no else.
def guardedBody (test : Int → Bool) (argument : Int) (body : Program Actor Store) :
    Program Actor Store :=
  .branch (fun _ => test argument) body .skip

theorem false_parameter_guard_is_inert (test : Int → Bool) (argument : Int)
    (body : Program Actor Store) (state : Store) (inactive : test argument = false) :
    execute (guardedBody test argument body) state = (state, []) := by
  simp [guardedBody, execute, inactive]

inductive Comparison where
  | lt | le | eq | ne | ge | gt

def Comparison.holds : Comparison → Int → Int → Prop
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .ge, a, b => a ≥ b
  | .gt, a, b => a > b

def Comparison.mask : Comparison → Nat
  | .lt => 1
  | .le => 3
  | .eq => 2
  | .ne => 5
  | .ge => 6
  | .gt => 4

def comparisonBit (argument bound : Int) : Nat :=
  if argument < bound then 1 else if argument = bound then 2 else 4

def runMask (op : Comparison) (argument bound : Int) : Bool :=
  (op.mask &&& comparisonBit argument bound) != 0

/-- The scan's six masks agree with the arithmetic comparison, given the
    decoded signed argument and bound. -/
theorem mask_matches_comparison (op : Comparison) (argument bound : Int) :
    runMask op argument bound = true ↔ op.holds argument bound := by
  by_cases lt : argument < bound
  · cases op <;> simp [runMask, Comparison.mask, comparisonBit, Comparison.holds, lt] <;> omega
  · by_cases eq : argument = bound
    · cases op <;> simp [runMask, Comparison.mask, comparisonBit, Comparison.holds, lt, eq]
    · cases op <;> simp [runMask, Comparison.mask, comparisonBit, Comparison.holds, lt, eq] <;> omega

#print axioms runtime_targets_sublist
#print axioms scanned_programs_keep_one_frame
#print axioms mask_matches_comparison
#print axioms outside_emits_no_region_messages
#print axioms false_parameter_guard_is_inert

end AriaSendAnalysis
