import NativeMessageIds
import VerifiedJournalResult
import JournalTranscriptProducer
import SchedulingPriorityGate
import JournalPriorityAdmission

namespace AriaJournalDispatchSymbols

open AriaNativeMessageIds AriaTimedJournalProof

def symbol (name : String) : String := "ARIA_JOURNAL_MSG_" ++ name

theorem symbol_exact (left right : String) : symbol left = symbol right ↔ left = right := by
  constructor
  · intro same
    have data := congrArg String.data same
    simp only [symbol, String.data_append] at data
    have suffix := List.append_cancel_left data
    cases left
    cases right
    cases suffix
    rfl
  · exact congrArg symbol

/-- Constructors are separate from message servers. The generated FTTS
    switch is built from the declaration list beginning at positive ID 1. -/
def emitCases (first : Nat) : List (String × H) → List (Nat × String × H)
  | [] => []
  | (name, body) :: rest => (first, symbol name, body) :: emitCases (first + 1) rest

def switchCase (table : List (Nat × String × H)) (tag : Nat) : Option (String × H) :=
  (table.find? fun entry => entry.1 == tag).map Prod.snd

theorem switch_offset_exact (handlers : List (String × H)) (first offset : Nat) :
    switchCase (emitCases first handlers) (first + offset) =
      handlers[offset]?.map (fun (name, body) => (symbol name, body)) := by
  induction handlers generalizing first offset with
  | nil => simp [emitCases, switchCase]
  | cons handler rest ih =>
    obtain ⟨name, body⟩ := handler
    cases offset with
    | zero => simp [emitCases, switchCase]
    | succ index =>
      have different : first ≠ first + (index + 1) := by omega
      rw [show first + (index + 1) = first + 1 + index from by omega] at different
      simp only [emitCases, switchCase, List.find?_cons, List.getElem?_cons_succ]
      simp only [show first + (index + 1) = first + 1 + index from by omega,
        beq_eq_false_iff_ne.mpr different, Bool.false_eq_true, if_false]
      exact ih (first + 1) index

theorem switch_empty_marker (handlers : List (String × H)) :
    switchCase (emitCases 1 handlers) 0 = none := by
  have empty (start : Nat) (positive : start ≠ 0) :
      switchCase (emitCases start handlers) 0 = none := by
    induction handlers generalizing start with
    | nil => rfl
    | cons handler rest ih =>
      obtain ⟨name, body⟩ := handler
      simp only [emitCases, switchCase, List.find?_cons,
        beq_eq_false_iff_ne.mpr positive, Bool.false_eq_true, if_false]
      exact ih (start + 1) (by omega)
  exact empty 1 (by decide)

/-- Byte encoding, generated symbol, and selected body agree with the
    original declaration even if another name differs only in case. -/
theorem restored_switch_identity (handlers : List (String × H)) (offset : Nat)
    (fits : offset + 1 < 4294967296) :
    switchCase (emitCases 1 handlers) (decode (encode (offset + 1))) =
      handlers[offset]?.map (fun (name, body) => (symbol name, body)) := by
  rw [decode_encode _ fits, Nat.add_comm offset 1]
  exact switch_offset_exact handlers 1 offset

structure Scheduled where
  label : Nat
  actor : Nat
  message : Nat
  clock : Int32
  deadline : Int32
  deriving DecidableEq

def fromDeclarations (declared : Nat → List (String × Handler lookup S)) (a : Scheduled) :
    Option (Candidate lookup S) :=
  if a.message = 0 then none
  else ((declared a.actor)[a.message - 1]?).map (fun (_, body) =>
    ⟨a.label, a.clock, a.deadline, body⟩)

def fromSwitch (declared : Nat → List (String × Handler lookup S)) (a : Scheduled) :
    Option (Candidate lookup S) :=
  (switchCase (emitCases 1 (declared a.actor)) a.message).map (fun (_, body) =>
    ⟨a.label, a.clock, a.deadline, body⟩)

theorem switch_schedule_entry_exact (declared : Nat → List (String × Handler lookup S))
    (a : Scheduled) : fromSwitch declared a = fromDeclarations declared a := by
  unfold fromSwitch fromDeclarations
  split
  · rename_i empty
    rw [empty, switch_empty_marker]
    rfl
  · rename_i positive
    have message : 1 + (a.message - 1) = a.message := by omega
    rw [← message, switch_offset_exact]
    simp only [message, Option.map_map]
    congr 1

/-- The runtime guard reads the eligible prefix of the restored queue.
    A named choice must agree with the message in every selected slot.
    A zero tag denotes the entire eligible actor prefix. -/
def checkChoiceIdentity (eligible : List Nat) (claimed : Nat) (slots : List Nat) : Bool :=
  !slots.isEmpty &&
    if claimed = 0 then decide (slots = List.range eligible.length)
    else slots.all fun slot => eligible[slot]? == some claimed

theorem named_choice_resolves
    {eligible : List Nat} {claimed : Nat} {slots : List Nat}
    (checked : checkChoiceIdentity eligible claimed slots = true)
    (named : claimed ≠ 0) {slot : Nat} (selected : slot ∈ slots) :
    eligible[slot]? = some claimed := by
  simp only [checkChoiceIdentity, named, if_false, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq] at checked
  exact checked.2 slot selected

theorem union_covers_eligible
    {eligible : List Nat} {slots : List Nat}
    (checked : checkChoiceIdentity eligible 0 slots = true) :
    slots = List.range eligible.length := by
  simp [checkChoiceIdentity] at checked
  exact checked.2

theorem named_choice_uses_declared_handler
    (declared : Nat → List (String × Handler lookup S)) (a : Scheduled)
    {eligible : List Nat} {slots : List Nat} {slot : Nat}
    (checked : checkChoiceIdentity eligible a.message slots = true)
    (named : a.message ≠ 0) (selected : slot ∈ slots) :
    fromSwitch declared { a with message := eligible[slot]?.getD 0 } =
      fromDeclarations declared a := by
  have message := named_choice_resolves checked named selected
  cases a
  change fromSwitch declared _ = fromDeclarations declared _
  simp only [message, Option.getD_some]
  exact switch_schedule_entry_exact declared _

/-- Connect the dispatch table to fault reachability after publication.
    The body assigned to each declaration and the scheduled slots are
    inputs to this statement, as in the existing native/reference chain. -/
theorem published_dispatch_fault_exact
    (declared : Nat → List (String × Handler lookup Nat))
    (ready : Nat → List Scheduled) (drained : Nat → Bool) (select : SelectLayouts)
    (accepted : AriaVerifiedJournalResult.publishWithTranscript initial states
      (batch (nativeDispatch select) (fun s => (ready s).filterMap (fromSwitch declared)) drained)
      full observe proposal = some publication)
    (reason : Failure) :
    AriaCond.Path (AriaPorSafety.Erase (graph (batch referenceDispatch
      (fun s => (ready s).filterMap (fromDeclarations declared)) drained))) (.live initial)
      (.observed reason) ↔
    AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
      (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason) := by
  rw [show fromSwitch declared = fromDeclarations declared from
    funext (switch_schedule_entry_exact declared)] at accepted
  exact AriaVerifiedJournalResult.publication_dispatch_faults_exact
    (fun s => (ready s).filterMap (fromDeclarations declared)) drained select accepted reason

/-- A proof about a whole actor requires its entire eligible prefix,
    even if every occurrence has the same positive message ID. -/
def checkCandidateShape (eligible : List Nat) (claimed : Nat) (slots : List Nat)
    (wholeActor : Bool) : Bool :=
  checkChoiceIdentity eligible claimed slots &&
    if wholeActor then decide (slots = List.range eligible.length)
    else decide (claimed ≠ 0 ∧ slots.length = 1)

theorem whole_actor_covers_each_slot {eligible : List Nat} {claimed : Nat} {slots : List Nat}
    (checked : checkCandidateShape eligible claimed slots true = true) :
    ∀ slot, slot ∈ slots ↔ slot < eligible.length := by
  simp only [checkCandidateShape, if_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  intro slot
  rw [checked.2, List.mem_range]

theorem singleton_choice_resolves {eligible : List Nat} {claimed : Nat} {slots : List Nat}
    (checked : checkCandidateShape eligible claimed slots false = true) :
    ∃ slot, slots = [slot] ∧ eligible[slot]? = some claimed := by
  simp only [checkCandidateShape, Bool.false_eq_true, if_false, Bool.and_eq_true,
    decide_eq_true_eq] at checked
  obtain ⟨slot, shape⟩ := List.length_eq_one_iff.mp checked.2.2
  exact ⟨slot, shape, named_choice_resolves checked.1 checked.2.1 (by simp [shape])⟩

example : checkCandidateShape [1, 1] 1 [0] true = false := by decide
example : checkCandidateShape [1, 1] 1 [0, 1] true = true := by decide

theorem certified_switch_transcript
    (declared : Nat → List (String × Handler lookup Nat))
    (ready : Nat → List Scheduled) (drained : Nat → Bool) (select : SelectLayouts)
    (accepted : AriaJournalTranscriptProducer.certify initial states
      (batch (nativeDispatch select) (fun s => (ready s).filterMap (fromSwitch declared)) drained)
      full online observe seen rows = some publication) :
    (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph (batch referenceDispatch
      (fun s => (ready s).filterMap (fromDeclarations declared)) drained))) (.live initial)
      (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid full publication.edges observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row) := by
  rw [show fromSwitch declared = fromDeclarations declared from
    funext (switch_schedule_entry_exact declared), batch_exact] at accepted
  exact AriaJournalTranscriptProducer.certified_faults_and_commits accepted

/-- The modeled scheduler must resolve every promoted occurrence. In
    particular, an unknown ID cannot disappear through filterMap. -/
def checkReady (states : List Nat) (declared : Nat → List (String × Handler lookup Nat))
    (ready : Nat → List Scheduled) (drained : Nat → Bool) : Bool :=
  states.all fun s => (drained s == (ready s).isEmpty) &&
    (ready s).all fun slot => (fromSwitch declared slot).isSome

theorem checked_ready_dispatches_every_slot
    (accepted : checkReady states declared ready drained = true)
    (listed : s ∈ states) (selected : slot ∈ ready s) :
    ∃ handler, fromSwitch declared slot = some handler ∧
      fromDeclarations declared slot = some handler := by
  have row := List.all_eq_true.mp accepted s listed
  simp only [Bool.and_eq_true] at row
  have found := List.all_eq_true.mp row.2 slot selected
  cases h : fromSwitch declared slot with
  | none => simp [h] at found
  | some handler => exact ⟨handler, rfl, (switch_schedule_entry_exact _ _).symm.trans h⟩

def certifyReady (initial : Nat) (states : List Nat)
    (declared : Nat → List (String × Handler lookup Nat)) (ready : Nat → List Scheduled)
    (drained : Nat → Bool) (select : SelectLayouts) (full online : List AriaFinitePor.Edge)
    (observe : Nat → Nat) (seen : List Nat) (rows : List AriaOnlineCommitCertificate.Row) :
    Option AriaVerifiedJournalResult.Publication :=
  if checkReady states declared ready drained then
    AriaJournalTranscriptProducer.certify initial states
      (batch (nativeDispatch select) (fun s => (ready s).filterMap (fromSwitch declared)) drained)
      full online observe seen rows
  else none

theorem certified_ready_preserves_faults
    (accepted : certifyReady initial states declared ready drained select full online observe seen rows =
      some publication) :
    (∀ s ∈ states, ∀ slot ∈ ready s, ∃ handler, fromSwitch declared slot = some handler ∧
      fromDeclarations declared slot = some handler) ∧
    ((∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph (batch referenceDispatch
      (fun s => (ready s).filterMap (fromDeclarations declared)) drained))) (.live initial)
      (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid full publication.edges observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row)) := by
  unfold certifyReady at accepted
  split at accepted
  · rename_i readyOK
    exact ⟨fun _ listed _ selected => checked_ready_dispatches_every_slot readyOK listed selected,
      certified_switch_transcript declared ready drained select accepted⟩
  · contradiction

private def testLookup : String → Option AriaResolvedSend.Binding := fun _ => none
private def testHandlers : Nat → List (String × Handler testLookup Nat) :=
  fun _ => [("run", .terminal (.fault .assertion))]

example : checkReady [0] testHandlers (fun _ => [⟨1, 0, 1, 0, 2147483647⟩])
    (fun _ => false) = true := by decide
example : checkReady [0] testHandlers (fun _ => [⟨1, 0, 2, 0, 2147483647⟩])
    (fun _ => false) = false := by decide
example : checkReady [0] testHandlers (fun _ => [⟨1, 0, 1, 0, 2147483647⟩])
    (fun _ => true) = false := by decide

/-- The same minimum selection applies when the priority is attached to
    the actor or to the queued method. Its input is the ready occurrences
    before priority filtering. The native journal checks queue order
    separately. -/
def priorityReady (priority : Scheduled → Int) (slots : List Scheduled) : List Scheduled :=
  slots.filter fun s => priority s == AriaSchedulingPriorityGate.bestPriority (slots.map priority)

private theorem lower_bound_on_best (table : List Int) (p : Int)
    (fits : p ≤ 2147483647) (least : ∀ q ∈ table, p ≤ q) :
    p ≤ AriaSchedulingPriorityGate.bestPriority table := by
  induction table with
  | nil => exact fits
  | cons q rest ih =>
    have head := least q (by simp)
    have tail := ih (fun v listed => least v (by simp [listed]))
    simp only [AriaSchedulingPriorityGate.bestPriority]
    omega

theorem priority_ready_exact (priority : Scheduled → Int) (slots : List Scheduled)
    (fits : ∀ s ∈ slots, priority s ≤ 2147483647) (slot : Scheduled) :
    slot ∈ priorityReady priority slots ↔
      slot ∈ slots ∧ ∀ other ∈ slots, priority slot ≤ priority other := by
  simp only [priorityReady, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨listed, atBest⟩
    exact ⟨listed, fun other competing => atBest ▸
      AriaSchedulingPriorityGate.best_le_member (List.mem_map.mpr ⟨other, competing, rfl⟩)⟩
  · rintro ⟨listed, least⟩
    have low := lower_bound_on_best (slots.map priority) (priority slot) (fits slot listed)
      (by
        intro q member
        obtain ⟨other, competing, rfl⟩ := List.mem_map.mp member
        exact least other competing)
    have high : AriaSchedulingPriorityGate.bestPriority (slots.map priority) ≤ priority slot :=
      AriaSchedulingPriorityGate.best_le_member
      (List.mem_map.mpr ⟨slot, listed, rfl⟩)
    exact ⟨listed, Int.le_antisymm low high⟩

/-- Check the raw native ready list against the priority-selected list
    before reusing the checked dispatch and publication theorem. -/
def checkPriorityTrace (states : List Nat) (priority : Scheduled → Int)
    (unfiltered native : Nat → List Scheduled) : Bool :=
  states.all fun s => decide (native s = priorityReady priority (unfiltered s))

theorem checked_priority_trace_exact
    (accepted : checkPriorityTrace states priority unfiltered native = true)
    (fits : ∀ s ∈ states, ∀ slot ∈ unfiltered s, priority slot ≤ 2147483647)
    (listed : s ∈ states) (slot : Scheduled) :
    slot ∈ native s ↔ slot ∈ unfiltered s ∧
      ∀ other ∈ unfiltered s, priority slot ≤ priority other := by
  have row : native s = priorityReady priority (unfiltered s) :=
    of_decide_eq_true (List.all_eq_true.mp accepted s listed)
  rw [row]
  exact priority_ready_exact _ _ (fits s listed) slot

theorem certified_priority_dispatch
    (trace : checkPriorityTrace states priority unfiltered native = true)
    (fits : ∀ s ∈ states, ∀ slot ∈ unfiltered s, priority slot ≤ 2147483647)
    (accepted : certifyReady initial states declared native drained select full online observe seen rows =
      some publication) :
    (∀ s ∈ states, ∀ slot, slot ∈ native s ↔ slot ∈ unfiltered s ∧
      ∀ other ∈ unfiltered s, priority slot ≤ priority other) ∧
    ((∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph (batch referenceDispatch
      (fun s => (native s).filterMap (fromDeclarations declared)) drained))) (.live initial)
      (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid full publication.edges observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row)) :=
  ⟨fun _ listed slot => checked_priority_trace_exact trace fits listed slot,
    (certified_ready_preserves_faults accepted).2⟩

/-- The native loop skips an actor with a weaker head. For a selected
    actor it visits the contiguous prefix at the scheduler's minimum. -/
def scanActorQueues (priority : Scheduled → Int) (floor : Int)
    (queues : List (List Scheduled)) : List Scheduled :=
  queues.flatMap (fun queue => queue.takeWhile (fun slot => priority slot == floor))

theorem scan_actor_queues_exact (priority : Scheduled → Int) (floor : Int)
    (queues : List (List Scheduled))
    (ordered : ∀ queue ∈ queues,
      AriaJournalPriorityAdmission.checkOrderFrom priority floor queue = true) :
    scanActorQueues priority floor queues =
      queues.flatten.filter (fun slot => priority slot == floor) := by
  induction queues with
  | nil => rfl
  | cons queue rest ih =>
    have head := AriaJournalPriorityAdmission.checked_priority_prefix_exact
      (ordered queue (by simp)) (Int.le_refl floor)
    have tail := ih (fun q member => ordered q (by simp [member]))
    simp only [scanActorQueues, List.flatMap_cons, List.flatten_cons, List.filter_append]
    unfold scanActorQueues at tail
    rw [head, tail]

/-- At the zero-time journal boundary, ordered actor prefixes reproduce
    global priority filtering without discarding tied occurrences. -/
theorem priority_trace_from_checked_queues (states : List Nat) (priority : Scheduled → Int)
    (queues : Nat → List (List Scheduled))
    (ordered : ∀ s ∈ states, ∀ q ∈ queues s,
      AriaJournalPriorityAdmission.checkOrderFrom priority
        (AriaSchedulingPriorityGate.bestPriority ((queues s).flatten.map priority)) q = true) :
    checkPriorityTrace states priority (fun s => (queues s).flatten)
      (fun s => scanActorQueues priority
        (AriaSchedulingPriorityGate.bestPriority ((queues s).flatten.map priority)) (queues s)) =
      true := by
  apply List.all_eq_true.mpr
  intro s listed
  apply decide_eq_true
  exact scan_actor_queues_exact priority _ _ (ordered s listed)

example : symbol "run" ≠ symbol "RUN" := by decide

#print axioms symbol_exact
#print axioms restored_switch_identity
#print axioms switch_schedule_entry_exact
#print axioms named_choice_uses_declared_handler
#print axioms published_dispatch_fault_exact

end AriaJournalDispatchSymbols
