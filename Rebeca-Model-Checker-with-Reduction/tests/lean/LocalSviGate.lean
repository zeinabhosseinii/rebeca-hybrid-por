import LocalSvi

/- A model of the local-effect scanner and the queue admission gate.
   The adapter supplies a packed queue and names frames by occurrence,
   independently of the integer message server ID. -/
namespace AriaLocalSviGate

open AriaCond AriaPorSafety AriaLocalSvi AriaSendAnalysis AriaArgumentBridge

inductive Program (Store : Type) where
  | skip
  | assign (update : Int → Store → Store)
  | seq (first second : Program Store)
  | branch (test : Int → Store → Bool) (yes no : Program Store)
  | parameterBranch (op : Comparison) (bound : Int) (body : Program Store)
  | unsupported

variable {Store : Type}

def Program.localOnly : Program Store → Bool
  | .skip | .assign _ => true
  | .seq first second | .branch _ first second => first.localOnly && second.localOnly
  | .parameterBranch _ _ body => body.localOnly
  | .unsupported => false

/-- Only defined local executions return a store. This target semantics
    has no operation to enqueue, change time or report an assertion. -/
def Program.execute (arg : Int) : Program Store → Store → Option Store
  | .skip, s => some s
  | .assign update, s => some (update arg s)
  | .seq first second, s => (first.execute arg s).bind (second.execute arg)
  | .branch test yes no, s => if test arg s then yes.execute arg s else no.execute arg s
  | .parameterBranch op bound body, s =>
    if runMask op arg bound then body.execute arg s else some s
  | .unsupported, _ => none

theorem local_total {p : Program Store} (accepted : p.localOnly = true)
    (arg : Int) (s : Store) : ∃ t, p.execute arg s = some t := by
  induction p generalizing s with
  | skip => exact ⟨s, rfl⟩
  | assign update => exact ⟨update arg s, rfl⟩
  | seq first second ihFirst ihSecond =>
    have both : first.localOnly = true ∧ second.localOnly = true := by
      simpa [Program.localOnly] using accepted
    obtain ⟨middle, evaluated⟩ := ihFirst both.1 s
    obtain ⟨finish, executed⟩ := ihSecond both.2 middle
    exact ⟨finish, by simp [Program.execute, evaluated, executed]⟩
  | branch test yes no ihYes ihNo =>
    have both : yes.localOnly = true ∧ no.localOnly = true := by
      simpa [Program.localOnly] using accepted
    cases decision : test arg s with
    | true =>
      obtain ⟨t, ran⟩ := ihYes both.1 s
      exact ⟨t, by simpa [Program.execute, decision] using ran⟩
    | false =>
      obtain ⟨t, ran⟩ := ihNo both.2 s
      exact ⟨t, by simpa [Program.execute, decision] using ran⟩
  | parameterBranch op bound body ih =>
    cases decision : runMask op arg bound with
    | true =>
      obtain ⟨t, ran⟩ := ih accepted s
      exact ⟨t, by simpa [Program.execute, decision] using ran⟩
    | false => exact ⟨s, by simp [Program.execute, decision]⟩
  | unsupported => contradiction

structure Frame (Store : Type) where
  message : Nat
  argument : Int
  payload : Bytes
  arrival : Nat
  priority : Nat
  noDeadline : Bool
  program : Program Store

def Frame.inactive (frame : Frame Store) : Bool :=
  match frame.program with
  | .parameterBranch op bound _ => !runMask op (signed frame.payload) bound
  | _ => false

structure Snapshot (Store : Type) where
  frames : Nat → Frame Store
  queue : List Nat
  others : List (List Nat)
  capacity : Nat
  time : Nat
  executionTime : Nat
  actorTime : Nat
  headPriority : Nat
  int32 : Bool
  paramBytes : Nat

/-- The native equal-priority prefix cannot stop before the end of a
    packed queue if its next slot contains the empty sentinel. -/
theorem prefix_covers_packed_queue (queue : List Nat) (padding count : Nat)
    (within : count ≤ queue.length)
    (empty : (queue.map some ++ List.replicate padding none)[count]? = some none) :
    count = queue.length := by
  by_cases equal : count = queue.length
  · exact equal
  exfalso
  have inside : count < queue.length := by omega
  have insideMap : count < (queue.map some).length := by simpa using inside
  rw [List.getElem?_append_left insideMap, List.getElem?_map,
    List.getElem?_eq_getElem inside] at empty
  simp at empty

def Snapshot.ready (snap : Snapshot Store) (tag : Nat) : Bool :=
  let frame := snap.frames tag
  (frame.arrival == snap.executionTime) && (frame.priority == snap.headPriority) &&
    frame.noDeadline && frame.program.localOnly

/-- The normalized form of the native gate. The adapter turns its
    equal-priority prefix length and following zero sentinel into the
    full queue of frames. The Java peer table supplies the peer ID. -/
def Snapshot.admits (snap : Snapshot Store) (selected peer peerMessage : Nat) : Bool :=
  snap.int32 && (snap.paramBytes == 4) &&
    (snap.executionTime == snap.time) && (snap.actorTime == snap.executionTime) &&
    snap.others.all List.isEmpty && decide (2 ≤ snap.queue.length) &&
    decide (snap.queue.length < snap.capacity) &&
    snap.queue.all snap.ready &&
    decide (selected ∈ snap.queue) && decide (peer ∈ snap.queue) &&
    (selected != peer) && ((snap.frames peer).message == peerMessage) &&
    (snap.frames selected).inactive

def Snapshot.handler (snap : Snapshot Store) (tag : Nat) (s t : Store) : Prop :=
  let frame := snap.frames tag
  frame.program.execute frame.argument s = some t

theorem inactive_is_inert {snap : Snapshot Store} {tag : Nat}
    (payload : (snap.frames tag).payload = encode (snap.frames tag).argument)
    (lower : -2147483648 ≤ (snap.frames tag).argument)
    (upper : (snap.frames tag).argument < 2147483648)
    (inactive : (snap.frames tag).inactive = true) :
    Inert snap.handler tag := by
  intro s t
  unfold Snapshot.handler
  cases shape : (snap.frames tag).program <;> simp [Frame.inactive, shape] at inactive
  case parameterBranch op bound body =>
    rw [payload, signed_encode _ lower upper] at inactive
    simp [shape, Program.execute, inactive, eq_comm]

/-- Admission supplies all queue-side conditions and a total execution
    for each queued frame. Payload agreement is the code-generation
    interface, used only for the selected frame. -/
theorem admission_sound {snap : Snapshot Store} {selected peer peerMessage : Nat}
    (accepted : snap.admits selected peer peerMessage = true)
    (payload : (snap.frames selected).payload = encode (snap.frames selected).argument)
    (lower : -2147483648 ≤ (snap.frames selected).argument)
    (upper : (snap.frames selected).argument < 2147483648) :
    (∀ q ∈ snap.others, q = []) ∧
    snap.executionTime = snap.time ∧ snap.actorTime = snap.executionTime ∧
    2 ≤ snap.queue.length ∧ snap.queue.length < snap.capacity ∧
    (∀ tag ∈ snap.queue,
      (snap.frames tag).arrival = snap.executionTime ∧
      (snap.frames tag).priority = snap.headPriority ∧
      (snap.frames tag).noDeadline = true ∧ ∀ s, ∃ t, snap.handler tag s t) ∧
    selected ∈ snap.queue ∧ Inert snap.handler selected := by
  simp only [Snapshot.admits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.isEmpty_iff, decide_eq_true_eq, bne_iff_ne, and_assoc] at accepted
  obtain ⟨_, _, atTime, actorTime, isolated, enough, within, ready, selectedIn, _, _, _, inactive⟩ :=
    accepted
  refine ⟨isolated, atTime, actorTime, enough, within, ?_, selectedIn,
    inactive_is_inert payload lower upper inactive⟩
  intro tag present
  have checks := ready tag present
  simp only [Snapshot.ready, Bool.and_eq_true, beq_iff_eq, and_assoc] at checks
  obtain ⟨arrival, priority, deadline, localProgram⟩ := checks
  exact ⟨arrival, priority, deadline, local_total localProgram _⟩

/-- An admitted native-style gate produces the queue, inertness and
    capacity certificate consumed by the local SVI POR theorem. -/
theorem admission_supplies_choice {snap : Snapshot Store} {selected peer peerMessage : Nat}
    (accepted : snap.admits selected peer peerMessage = true)
    (payload : (snap.frames selected).payload = encode (snap.frames selected).argument)
    (lower : -2147483648 ≤ (snap.frames selected).argument)
    (upper : (snap.frames selected).argument < 2147483648) (store : Store) :
    let source : AriaLocalSvi.State Store := ⟨store, snap.queue⟩
    selected ∈ source.queue ∧ Inert snap.handler selected ∧ source.queue.length ≤ snap.capacity := by
  obtain ⟨_, _, _, _, capacity, _, inQueue, inert⟩ :=
    admission_sound accepted payload lower upper
  exact ⟨inQueue, inert, Nat.le_of_lt capacity⟩

/-- Close the reference proof chain for any policy whose successful
    choices correspond to an admitted queue snapshot. -/
theorem admitted_policy_preserves_errors
    (handler : Nat → Store → Store → Prop)
    (pick : AriaLocalSvi.State Store → Option Nat) (capacity : Nat)
    (badStore : Store → Prop) (start : AriaLocalSvi.State Store)
    (witness : ∀ s selected, pick s = some selected →
      ∃ (snap : Snapshot Store) (peer peerMessage : Nat),
        snap.queue = s.queue ∧ snap.capacity = capacity ∧ snap.handler = handler ∧
        snap.admits selected peer peerMessage = true ∧
        (snap.frames selected).payload = encode (snap.frames selected).argument ∧
        -2147483648 ≤ (snap.frames selected).argument ∧
        (snap.frames selected).argument < 2147483648) :
    (∃ t, Path (Erase (Step handler)) start t ∧ badStore t.store) ↔
    (∃ t, Path (Erase (SelectedStep handler pick)) start t ∧ badStore t.store) := by
  have soundPick : ∀ s selected, pick s = some selected →
      selected ∈ s.queue ∧ Inert handler selected ∧ s.queue.length ≤ capacity := by
    intro s selected picked
    obtain ⟨snap, peer, peerMessage, queue, size, dispatch, admitted, bytes, lower, upper⟩ :=
      witness s selected picked
    simpa [queue, size, dispatch] using admission_supplies_choice admitted bytes lower upper s.store
  simpa using isolated_svi_preserves_observations handler pick capacity badStore soundPick false start

#print axioms local_total
#print axioms prefix_covers_packed_queue
#print axioms admission_sound
#print axioms admission_supplies_choice
#print axioms admitted_policy_preserves_errors

end AriaLocalSviGate
