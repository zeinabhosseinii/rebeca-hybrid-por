import Lean
import ScalarSnapshot
import ScalarCppText

namespace AriaNativeEmptyStorage

def storageLength (length : Nat) : Nat := if length = 0 then 1 else length

theorem head_address_in_bounds (length : Nat) : 0 < storageLength length := by
  unfold storageLength
  split <;> omega

theorem logical_slot_in_bounds {length index : Nat} (logical : index < length) :
    index < storageLength length := by
  unfold storageLength
  split <;> omega

/-- The physical sentinel of a zero-capacity queue is never serialized. -/
theorem serialized_empty_queue (byte : Nat) :
    ([byte] : List Nat).take 0 = [] := rfl

/-- The runtime overflow guard uses logical capacity, independently
    of the extra addressable sentinel used by the scheduler. -/
theorem empty_queue_rejects_enqueue (length : Nat) (empty : length = 0) :
    (0 < storageLength length) ∧ ¬ (0 < length) :=
  ⟨head_address_in_bounds length, by omega⟩

#print axioms head_address_in_bounds
#print axioms logical_slot_in_bounds
#print axioms empty_queue_rejects_enqueue

/-- The nonzero message tag marks occupancy. A slot carries the sender and
    the already encoded payload together with the dispatch tag. -/
structure Envelope where
  tag : Nat
  live : tag ≠ 0
  sender : Nat
  payload : List UInt8

def queueImage (capacity : Nat) (queued : List Envelope) : List (Option Envelope) :=
  queued.map some ++ List.replicate (capacity - queued.length) none

/-- Scan from the reset tail, stopping at the first zero message tag.
    An exhausted logical range reports overflow before any column write. -/
def nativeEnqueue (message : Envelope) : List (Option Envelope) → Option (List (Option Envelope))
  | [] => none
  | none :: rest => some (some message :: rest)
  | some head :: rest => (nativeEnqueue message rest).map (some head :: ·)

def referenceEnqueue (capacity : Nat) (queued : List Envelope)
    (message : Envelope) : Option (List Envelope) :=
  if queued.length < capacity then some (queued ++ [message]) else none

/-- Exact agreement for packed destination queues, including zero capacity.
    On success all old entries and their order are preserved. -/
theorem native_enqueue_exact (capacity : Nat) (queued : List Envelope)
    (message : Envelope) (fits : queued.length ≤ capacity) :
    nativeEnqueue message (queueImage capacity queued) =
      (referenceEnqueue capacity queued message).map (queueImage capacity) := by
  induction queued generalizing capacity with
  | nil =>
    cases capacity with
    | zero => rfl
    | succ capacity => simp [queueImage, nativeEnqueue, referenceEnqueue, List.replicate_succ]
  | cons head tail ih =>
    cases capacity with
    | zero => simp at fits
    | succ capacity =>
      have bound : tail.length ≤ capacity := by simpa using fits
      have step := ih capacity bound
      simp only [queueImage, List.map_cons, List.length_cons, Nat.succ_sub_succ_eq_sub,
        List.cons_append, nativeEnqueue] at step ⊢
      rw [step]
      by_cases free : tail.length < capacity
      · simp [referenceEnqueue, queueImage, free, Nat.succ_lt_succ_iff]
      · simp [referenceEnqueue, free, Nat.succ_lt_succ_iff]

/-- Result observed by the caller, which retains the original queue on overflow. -/
def sendResult (before : List (Option Envelope)) (message : Envelope) :
    Bool × List (Option Envelope) :=
  match nativeEnqueue message before with
  | none => (true, before)
  | some after => (false, after)

theorem full_destination_is_unchanged (capacity : Nat) (queued : List Envelope)
    (message : Envelope) (full : queued.length = capacity) :
    sendResult (queueImage capacity queued) message = (true, queueImage capacity queued) := by
  simp [sendResult, native_enqueue_exact capacity queued message (Nat.le_of_eq full),
    referenceEnqueue, full]

#print axioms native_enqueue_exact
#print axioms full_destination_is_unchanged

/-- Execute sends to one destination in handler order, stopping on the
    first overflow and retaining earlier successful writes. -/
def runSends {State : Type} (send : State → Envelope → Option State) (before : State) :
    List Envelope → Bool × State
  | [] => (false, before)
  | message :: rest =>
    match send before message with
    | none => (true, before)
    | some after => runSends send after rest

theorem destination_sends_exact (capacity : Nat) (queued messages : List Envelope)
    (fits : queued.length ≤ capacity) :
    runSends (fun before message => nativeEnqueue message before) (queueImage capacity queued) messages =
      let (overflow, after) := runSends (referenceEnqueue capacity) queued messages
      (overflow, queueImage capacity after) := by
  induction messages generalizing queued with
  | nil => rfl
  | cons message rest ih =>
    simp only [runSends, native_enqueue_exact capacity queued message fits]
    by_cases free : queued.length < capacity
    · simp only [referenceEnqueue, if_pos free, Option.map_some]
      exact ih (queued ++ [message]) (by simp; omega)
    · simp [referenceEnqueue, free]

#print axioms destination_sends_exact

end AriaNativeEmptyStorage

namespace AriaNativeSendArguments

open AriaScalarAst AriaScalarSnapshot

def argumentResults (store : Store) (args : Arguments) : List Expr → List (List Int)
  | [] => [[]]
  | expr :: rest =>
    (expr.evaluate store args).flatMap fun
      | none => []
      | some value => (argumentResults store args rest).map (value :: ·)

inductive ArgumentsEvaluate (store : Store) (args : Arguments) : List Expr → List Int → Prop
  | nil : ArgumentsEvaluate store args [] []
  | cons : Evaluates store args expr (some value) → ArgumentsEvaluate store args rest values →
      ArgumentsEvaluate store args (expr :: rest) (value :: values)

theorem argument_results_exact (store : Store) (args : Arguments) (exprs : List Expr)
    (values : List Int) :
    values ∈ argumentResults store args exprs ↔ ArgumentsEvaluate store args exprs values := by
  induction exprs generalizing values with
  | nil =>
    constructor
    · intro h
      have : values = [] := by simpa [argumentResults] using h
      subst values
      exact .nil
    · intro h
      cases h
      simp [argumentResults]
  | cons expr rest ih =>
    constructor
    · intro h
      obtain ⟨result, evaluated, decoded⟩ := List.mem_flatMap.mp h
      cases result with
      | none => simp at decoded
      | some value =>
        obtain ⟨tail, possible, rfl⟩ := List.mem_map.mp decoded
        exact .cons (eval_sound evaluated) ((ih tail).mp possible)
    · intro h
      cases h with
      | cons exprResult restResult =>
        exact List.mem_flatMap.mpr ⟨_, eval_complete exprResult,
          List.mem_map.mpr ⟨_, (ih _).mpr restResult, rfl⟩⟩

/-- Successful scalar arguments fit the same fixed-width little-endian payload
    used by the checked int stub, including its zero padding. -/
theorem evaluated_payload_roundtrip {store : Store} {args : Arguments} {exprs : List Expr}
    {values : List Int} {width : Nat}
    (native : values ∈ argumentResults store args exprs)
    (representable : ∀ value ∈ values, fitsInt value)
    (fits : values.length * 4 ≤ width) :
    ArgumentsEvaluate store args exprs values ∧
      (payload width values).length = width ∧ readInts values.length (payload width values) = values :=
  ⟨(argument_results_exact store args exprs values).mp native,
    payload_length _ _ fits, read_payload _ _ representable⟩

#print axioms evaluated_payload_roundtrip

end AriaNativeSendArguments

namespace AriaNativeSequentialSend

/-- An argument evaluator returns its value and the store after its side effects. -/
abbrev Argument (Store : Type) := Store → Int × Store

/-- The generated C++ now assigns each argument to its own local in this order. -/
def evaluate {Store : Type} (store : Store) : List (Argument Store) → List Int × Store
  | [] => ([], store)
  | argument :: rest =>
    let (value, next) := argument store
    let (values, final) := evaluate next rest
    (value :: values, final)

theorem evaluate_cons {Store : Type} (store : Store)
    (argument : Argument Store) (rest : List (Argument Store)) :
    evaluate store (argument :: rest) =
      let (value, next) := argument store
      let (values, final) := evaluate next rest
      (value :: values, final) := rfl

/-- Two postfix increments have one deterministic payload and final store. -/
theorem two_postincrements (initial : Int) :
    evaluate initial [fun n => (n, n + 1), fun n => (n, n + 1)] =
      ([initial, initial + 1], initial + 2) := by
  simp [evaluate]
  omega

#print axioms evaluate_cons
#print axioms two_postincrements

end AriaNativeSequentialSend

namespace AriaNativeFttsInsertion

structure Frame where
  time : Int
  priority : Int
  tag : Nat
  sender : Nat
  deadline : Int
  bytes : List UInt8

def tieBefore (a b : Frame) : Bool :=
  if a.priority ≠ b.priority then decide (a.priority < b.priority)
  else if a.tag ≠ b.tag then decide (a.tag < b.tag)
  else if a.sender ≠ b.sender then decide (a.sender < b.sender)
  else if a.deadline ≠ b.deadline then decide (a.deadline < b.deadline)
  else compare a.bytes b.bytes == .lt

private def nativeKey (a b : Int) (next : Bool) : Bool :=
  if a > b then false else if a = b then next else true

def nativeTieWith (a b : Frame) (payloadBefore : Bool) : Bool :=
  nativeKey a.priority b.priority
    (nativeKey (Int.ofNat a.tag) (Int.ofNat b.tag)
      (nativeKey (Int.ofNat a.sender) (Int.ofNat b.sender)
        (nativeKey a.deadline b.deadline payloadBefore)))

def nativeTieBefore (a b : Frame) : Bool :=
  nativeTieWith a b (compare a.bytes b.bytes == .lt)

private theorem native_key_exact (a b : Int) (next : Bool) :
    nativeKey a b next = (if a ≠ b then decide (a < b) else next) := by
  by_cases lt : a < b
  · have ngt : ¬ a > b := by omega
    have ne : a ≠ b := by omega
    simp [nativeKey, ngt, ne, lt]
  · by_cases same : a = b
    · subst b
      simp [nativeKey]
    · have gt : a > b := by omega
      simp [nativeKey, gt, same, lt]

theorem native_tie_before_exact (a b : Frame) : nativeTieBefore a b = tieBefore a b := by
  simp [nativeTieBefore, nativeTieWith, tieBefore, native_key_exact, Int.ofNat_inj]

def blocked (self : Bool) (earlier : List Frame) : Bool := self && earlier.isEmpty

/-- Traversal is right-to-left, so the executable queue prefix is reversed.
    Each swap moves a whole frame, including its payload and time fields. -/
def nativeTies (self : Bool) (new : Frame) : List Frame → List Frame
  | [] => [new]
  | prev :: earlier =>
    if !blocked self earlier && new.time == prev.time && nativeTieBefore new prev then
      prev :: nativeTies self new earlier
    else new :: prev :: earlier

def nativePolicy (self : Bool) (new : Frame) : List Frame → List Frame
  | [] => [new]
  | prev :: earlier =>
    if !blocked self earlier && decide (new.time < prev.time) then
      prev :: nativePolicy self new earlier
    else nativeTies self new (prev :: earlier)

def referenceInsert (self : Bool) (new : Frame) : List Frame → List Frame
  | [] => [new]
  | prev :: earlier =>
    if !blocked self earlier &&
        (decide (new.time < prev.time) || (new.time == prev.time && tieBefore new prev)) then
      prev :: referenceInsert self new earlier
    else new :: prev :: earlier

private theorem tie_phase_exact (self : Bool) (new : Frame) (reversed : List Frame)
    (bounded : ∀ prev ∈ reversed, prev.time ≤ new.time) :
    nativeTies self new reversed = referenceInsert self new reversed := by
  induction reversed with
  | nil => rfl
  | cons prev earlier ih =>
    have notEarlier : ¬ new.time < prev.time := by
      have := bounded prev (by simp)
      omega
    simp [nativeTies, referenceInsert, native_tie_before_exact, notEarlier, and_assoc, ih (fun p h => bounded p (by simp [h]))]

/-- The two C++ passes equal a single lexicographic insertion on a prefix
    already ordered by time, with the executing self head kept in place. -/
theorem ftts_insertion_exact (self : Bool) (new : Frame) (reversed : List Frame)
    (ordered : reversed.Pairwise (fun later earlier => earlier.time ≤ later.time)) :
    nativePolicy self new reversed = referenceInsert self new reversed := by
  induction reversed with
  | nil => rfl
  | cons prev earlier ih =>
    obtain ⟨earlierBound, tailOrdered⟩ := List.pairwise_cons.mp ordered
    by_cases headBlocked : blocked self earlier = true
    · simp [nativePolicy, nativeTies, referenceInsert, headBlocked]
    · have unblocked : blocked self earlier = false := Bool.eq_false_iff.mpr headBlocked
      by_cases comesFirst : new.time < prev.time
      · simp [nativePolicy, referenceInsert, unblocked, comesFirst, ih tailOrdered]
      · rw [nativePolicy]
        simp only [unblocked, Bool.not_false, decide_eq_false comesFirst, Bool.and_false, if_false]
        apply tie_phase_exact
        intro frame member
        rcases List.mem_cons.mp member with rfl | earlierMember
        · omega
        · have := earlierBound frame earlierMember
          omega

#print axioms ftts_insertion_exact

end AriaNativeFttsInsertion

namespace AriaNativeFttsInsertion

private theorem protected_ties (new head : Frame) (pending : List Frame) :
    nativeTies true new (pending ++ [head]) = nativeTies false new pending ++ [head] := by
  induction pending with
  | nil => simp [nativeTies, blocked]
  | cons prev earlier ih =>
    simp [nativeTies, blocked, ih]
    split <;> rfl

/-- In FTTS a self-send leaves the executing slot in place. Only the pending
    suffix participates in insertion, even when its first arrival is earlier. -/
theorem protected_head_is_separate (new head : Frame) (pending : List Frame) :
    nativePolicy true new (pending ++ [head]) = nativePolicy false new pending ++ [head] := by
  induction pending with
  | nil => simp [nativePolicy, nativeTies, blocked]
  | cons prev earlier ih =>
    by_cases earlierTime : new.time < prev.time
    · simp [nativePolicy, blocked, earlierTime, ih]
    · simpa [nativePolicy, blocked, earlierTime] using protected_ties new head (prev :: earlier)

private theorem insert_membership (self : Bool) (new item : Frame) (frames : List Frame) :
    item ∈ referenceInsert self new frames ↔ item = new ∨ item ∈ frames := by
  induction frames with
  | nil => simp [referenceInsert]
  | cons prev earlier ih =>
    rw [referenceInsert]
    split <;> simp [ih, or_left_comm]

theorem pending_insertion_preserves_time_order (new : Frame) (pending : List Frame)
    (ordered : pending.Pairwise (fun a b => b.time ≤ a.time)) :
    (nativePolicy false new pending).Pairwise (fun a b => b.time ≤ a.time) := by
  rw [ftts_insertion_exact false new pending ordered]
  induction pending with
  | nil => simp [referenceInsert]
  | cons prev earlier ih =>
    obtain ⟨bound, tailOrdered⟩ := List.pairwise_cons.mp ordered
    simp only [referenceInsert, blocked, Bool.false_and, Bool.not_false, Bool.true_and]
    split
    · rename_i moves
      refine List.pairwise_cons.mpr ⟨?_, ih tailOrdered⟩
      intro frame member
      rcases (insert_membership false new frame earlier).mp member with rfl | old
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at moves
        rcases moves with earlierTime | sameTime <;> omega
      · exact bound _ old
    · rename_i stops
      have after : prev.time ≤ new.time := by
        by_cases earlierTime : new.time < prev.time
        · simp [earlierTime] at stops
        · omega
      refine List.pairwise_cons.mpr ⟨?_, ordered⟩
      intro frame member
      rcases List.mem_cons.mp member with rfl | old
      · exact after
      · exact Int.le_trans (bound _ old) after

private def sample (time : Int) : Frame := ⟨time, 0, 1, 0, 0, []⟩

/-- The exposed queue, including the executing head, can be unsorted before a
    second send. A negative after offset produces precisely this case. -/
theorem executing_queue_need_not_be_time_sorted :
    ¬ (nativePolicy true (sample (-1)) [sample 0]).Pairwise
      (fun later earlier => earlier.time ≤ later.time) := by
  decide

end AriaNativeFttsInsertion

namespace AriaNativeSendArguments

/-- Two postfix arguments on one variable give opposite payloads under the
    two permitted C++ function-argument schedules. -/
def postfixPair (leftFirst : Bool) (initial : Int) : List Int :=
  if leftFirst then [initial, initial + 1] else [initial + 1, initial]

theorem postfix_argument_order_is_observable (initial : Int) :
    postfixPair true initial ≠ postfixPair false initial := by
  have different : initial ≠ initial + 1 := by omega
  simp [postfixPair, different]

end AriaNativeSendArguments

namespace AriaNativeSendContinuation

/-- Each argument can branch or fail after updating the store. A fault
    skips the remaining arguments and the handler continuation. -/
def run (eval : Expr → Store → List (Except Fault (Value × Store)))
    (store : Store) : List Expr → List (Except Fault (List Value × Store))
  | [] => [.ok ([], store)]
  | expr :: rest => (eval expr store).flatMap fun
    | .error fault => [.error fault]
    | .ok (value, next) =>
      (run eval next rest).map (Except.map fun (values, final) => (value :: values, final))

theorem arguments_agree
    {native reference : Expr → Store → List (Except Fault (Value × Store))}
    (step : ∀ expr store, native expr store = reference expr store)
    (exprs : List Expr) (store : Store) :
    run native store exprs = run reference store exprs := by
  induction exprs generalizing store with
  | nil => rfl
  | cons expr rest ih => simp [run, step, ih]

def finish (encode : List Value → Bytes)
    (continueHandler : Bytes → Store → List (Except Fault Outcome))
    (results : List (Except Fault (List Value × Store))) :
    List (Except Fault Outcome) :=
  results.flatMap fun
    | .error fault => [.error fault]
    | .ok (values, store) => continueHandler (encode values) store

/-- Compose argument agreement with the rest of the handler, including
    any queue insertion failures reported by the continuation. -/
theorem handler_send_agrees
    {native reference : Expr → Store → List (Except Fault (Value × Store))}
    {encodeNative encodeReference : List Value → Bytes}
    {continueNative continueReference : Bytes → Store → List (Except Fault Outcome)}
    (step : ∀ expr store, native expr store = reference expr store)
    (encode : ∀ values, encodeNative values = encodeReference values)
    (continuation : ∀ bytes store, continueNative bytes store = continueReference bytes store)
    (exprs : List Expr) (store : Store) :
    finish encodeNative continueNative (run native store exprs) =
      finish encodeReference continueReference (run reference store exprs) := by
  rw [arguments_agree step]
  have enc : encodeNative = encodeReference := funext encode
  have cont : continueNative = continueReference := funext fun bytes => funext (continuation bytes)
  rw [enc, cont]

#print axioms handler_send_agrees

end AriaNativeSendContinuation

namespace AriaScalarSendReplay

open AriaScalarAst AriaScalarNative AriaScalarSnapshot AriaUntimedReplay

def compileArgs (store : Store) (args : Arguments) : List Expr → Tree (Option (List Int))
  | [] => .leaf (some [])
  | expr :: rest => (compileExpr store args expr).bind fun
    | none => .leaf none
    | some value => (compileArgs store args rest).bind fun tail =>
        .leaf (tail.map (value :: ·))

def referenceArgs (store : Store) (args : Arguments) : List Expr → List (Option (List Int))
  | [] => [some []]
  | expr :: rest => (expr.evaluate store args).flatMap fun
    | none => [none]
    | some value => (referenceArgs store args rest).map (Option.map (value :: ·))

theorem args_exact (store : Store) (args : Arguments) (exprs : List Expr)
    (result : Option (List Int)) :
    Reaches (compileArgs store args exprs) result ↔ result ∈ referenceArgs store args exprs := by
  induction exprs generalizing result with
  | nil => simp [compileArgs, referenceArgs, leaf_exact, eq_comm]
  | cons expr rest ih =>
    simp only [compileArgs, referenceArgs, reaches_bind, compiled_expr_exact, List.mem_flatMap]
    apply exists_congr
    intro value
    cases value <;> simp [reaches_bind, ih, leaf_exact, eq_comm]

/-- End-to-end replay of the modeled scalar send and its continuation.
    The reference receives values, while replay decodes the packed bytes. -/
theorem packed_send_replay_exact (store : Store) (args : Arguments) (exprs : List Expr)
    (width : Nat) (rejected : Outcome) (next : List Int → Tree Outcome)
    (representable : ∀ values, some values ∈ referenceArgs store args exprs →
      ∀ value ∈ values, fitsInt value)
    (outcome : Outcome) :
    outcome ∈ replay ((compileArgs store args exprs).bind fun
      | none => .leaf rejected
      | some values => next (readInts values.length (payload width values))) ↔
    ∃ result ∈ referenceArgs store args exprs,
      match result with
      | none => rejected = outcome
      | some values => Reaches (next values) outcome := by
  rw [replay_exact, reaches_bind]
  simp only [args_exact]
  constructor
  · rintro ⟨result, member, reached⟩
    refine ⟨result, member, ?_⟩
    cases result with
    | none => exact (leaf_exact _ _).mp reached
    | some values =>
      simpa only [read_payload width values (representable values member)] using reached
  · rintro ⟨result, member, reached⟩
    refine ⟨result, member, ?_⟩
    cases result with
    | none => exact (leaf_exact _ _).mpr reached
    | some values =>
      simpa only [read_payload width values (representable values member)] using reached

#print axioms packed_send_replay_exact

end AriaScalarSendReplay

namespace AriaCheckedSendExpression

abbrev Store := Nat → Int

inductive Fault where
  | bounds
  | overflow
  deriving DecidableEq

inductive Expr where
  | literal (value : Int)
  | postIncrement (slot : Nat)
  | index (array : List Int) (offset : Expr)

abbrev Result := Except Fault (Int × Store)

def reference : Expr → Store → Result
  | .literal value, store => .ok (value, store)
  | .postIncrement slot, store =>
    match AriaScalarAst.checkedInt (store slot + 1) with
    | none => .error .overflow
    | some next => .ok (store slot, fun i => if i = slot then next else store i)
  | .index array offset, store => do
    let (i, next) ← reference offset store
    if i < 0 then throw .bounds
    else
      match array[i.toNat]? with
      | none => throw .bounds
      | some value => pure (value, next)

/-- Model the emitted checked index and the int postfix helper.
    Signed values and array lengths are assumed representable by C++ long. -/
def emitted : Expr → Store → Result
  | .literal value, store => .ok (value, store)
  | .postIncrement slot, store => do
    let previous := store slot
    let sum := previous + 1
    if -2147483648 ≤ sum ∧ sum < 2147483648 then
      pure (previous, fun i => if i = slot then sum else store i)
    else throw .overflow
  | .index array offset, store => do
    let (i, next) ← emitted offset store
    if safe : 0 ≤ i ∧ i < (array.length : Int) then
      have inside : i.toNat < array.length := by omega
      pure (array[i.toNat], next)
    else throw .bounds

theorem emitted_exact (expr : Expr) (store : Store) :
    emitted expr store = reference expr store := by
  induction expr generalizing store with
  | literal => rfl
  | postIncrement => simp [emitted, reference, AriaScalarAst.checkedInt]; split <;> rfl
  | index array offset ih =>
    simp only [emitted, reference, ih]
    cases reference offset store with
    | error => rfl
    | ok pair =>
      obtain ⟨i, next⟩ := pair
      change (if safe : 0 ≤ i ∧ i < (array.length : Int) then
          Except.ok (array[i.toNat]'(by omega), next) else Except.error Fault.bounds) =
        (if i < 0 then Except.error Fault.bounds else
          match array[i.toNat]? with
          | none => Except.error Fault.bounds
          | some value => Except.ok (value, next))
      by_cases negative : i < 0
      · rw [if_pos negative, dif_neg (by omega)]
      · rw [if_neg negative]
        by_cases inside : i.toNat < array.length
        · rw [dif_pos (by omega), getElem?_pos array i.toNat inside]
        · rw [dif_neg (by omega), getElem?_neg array i.toNat inside]

theorem send_handler_exact
    {encode : List Int → Bytes}
    {next : Bytes → Store → List (Except Fault Outcome)}
    (exprs : List Expr) (store : Store) :
    AriaNativeSendContinuation.finish encode next
      (AriaNativeSendContinuation.run (fun e s => [emitted e s]) store exprs) =
    AriaNativeSendContinuation.finish encode next
      (AriaNativeSendContinuation.run (fun e s => [reference e s]) store exprs) :=
  AriaNativeSendContinuation.handler_send_agrees
    (fun e s => congrArg (fun r => [r]) (emitted_exact e s))
    (fun _ => rfl) (fun _ _ => rfl) exprs store

#print axioms send_handler_exact

end AriaCheckedSendExpression

namespace AriaCheckedSendText

open AriaCheckedSendExpression

/-- Slot and array names belong to the enclosing handler's symbol table.
    The line number is used solely in the generated bounds diagnostic. -/
inductive Argument where
  | natLiteral (value : Nat)
  | increment (name : String) (slot : Nat)
  | read (name : String) (contents : List Int) (line : Nat) (offset : Argument)

def Argument.referenceExpr : Argument → Expr
  | .natLiteral value => .literal value
  | .increment _ slot => .postIncrement slot
  | .read _ contents _ offset => .index contents offset.referenceExpr

def Argument.cpp : Argument → String
  | .natLiteral value => toString value
  | .increment name _ => "ariaPostUpdateInt(_ref_" ++ name ++ ", AriaIntOp::add)"
  | .read name contents line offset =>
    "_ref_" ++ name ++ "[([&](long checkedIndex) { assertion(checkedIndex >= 0 && checkedIndex <" ++
    toString contents.length ++
    ", string(\"Array index out of bound: \") + to_string(checkedIndex)" ++
    " + \", method \\\"\" + reactiveClassName + \".\" + methodName + \"\\\" line " ++
    toString line ++ "\"); return checkedIndex; })(" ++ offset.cpp ++ ")]"

def argumentLocals (index : Nat) : List Argument → String
  | [] => ""
  | arg :: rest =>
    "auto __aria_send_arg_" ++ toString index ++ " = " ++ arg.cpp ++ "; " ++
      argumentLocals (index + 1) rest

/-- Check the entire supplied argument-declaration span, including order
    and number of initializers. Outer send syntax is checked separately. -/
def check (declarations : String) (args : List Argument) : Bool :=
  decide (declarations = argumentLocals 0 args)

/-- Only an exact match is eligible for the argument semantics. -/
def checkedExecution (declarations : String) (args : List Argument) (store : Store)
    (encode : List Int → Bytes) (next : Bytes → Store → List (Except Fault Outcome)) :
    Option (List (Except Fault Outcome)) :=
  if check declarations args then
    some (AriaNativeSendContinuation.finish encode next
      (AriaNativeSendContinuation.run (fun e s => [emitted e s])
        store (args.map Argument.referenceExpr)))
  else none

theorem accepted_arguments_continue_exact
    {declarations : String} {args : List Argument} (accepted : check declarations args = true)
    (store : Store) (encode : List Int → Bytes)
    (next : Bytes → Store → List (Except Fault Outcome)) :
    declarations = argumentLocals 0 args ∧
    checkedExecution declarations args store encode next =
      some (AriaNativeSendContinuation.finish encode next
        (AriaNativeSendContinuation.run (fun e s => [reference e s])
          store (args.map Argument.referenceExpr))) := by
  refine ⟨of_decide_eq_true accepted, ?_⟩
  simp only [checkedExecution, accepted, if_true]
  rw [send_handler_exact]

#print axioms accepted_arguments_continue_exact

end AriaCheckedSendText

namespace AriaResolvedSend

open AriaCheckedSendText AriaCheckedSendExpression AriaNativeEmptyStorage

inductive Binding where
  | intSlot (slot : Nat)
  | intArray (values : List Int)

inductive SourceArg where
  | literal (value : Nat)
  | increment (name : String)
  | read (name : String) (line : Nat) (offset : SourceArg)

/-- Resolve the supported int expressions before checking C++ text.
    A missing name or use of the wrong kind of binding rejects the send. -/
def resolve (lookup : String → Option Binding) : SourceArg → Option Argument
  | .literal n =>
    if n < 2147483648 then some (.natLiteral n) else none
  | .increment name =>
    match lookup name with
    | some (.intSlot slot) => some (.increment name slot)
    | _ => none
  | .read name line offset => do
    match ← lookup name with
    | .intArray values => return .read name values line (← resolve lookup offset)
    | .intSlot _ => none

def checkSource (lookup : String → Option Binding) (source : List SourceArg)
    (cpp : String) : Bool :=
  match source.mapM (resolve lookup) with
  | none => false
  | some args => check cpp args

/-- If the source and C++ declarations pass the check, replacing both
    argument evaluation and packed queue insertion preserves the continuation.
    The same envelope builder fixes the tag, sender and bytes on both sides. -/
theorem checked_send_queue_exact
    (lookup : String → Option Binding) (source : List SourceArg) (cpp : String)
    (accepted : checkSource lookup source cpp = true)
    (store : Store) (capacity : Nat) (queued : List Envelope)
    (fits : queued.length ≤ capacity)
    (message : List Int → Envelope)
    (resume : Option (List (Option Envelope)) → Store → List (Except Fault Outcome)) :
    ∃ args, source.mapM (resolve lookup) = some args ∧
      cpp = argumentLocals 0 args ∧
      checkedExecution cpp args store message
        (fun frame next => resume (nativeEnqueue frame (queueImage capacity queued)) next) =
      some (AriaNativeSendContinuation.finish message
        (fun frame next =>
          resume ((referenceEnqueue capacity queued frame).map (queueImage capacity)) next)
        (AriaNativeSendContinuation.run (fun e s => [reference e s]) store
          (args.map Argument.referenceExpr))) := by
  cases h : source.mapM (resolve lookup) with
  | none => simp [checkSource, h] at accepted
  | some args =>
    have checked : check cpp args = true := by simpa [checkSource, h] using accepted
    have result := accepted_arguments_continue_exact checked store message
      (fun frame next => resume (nativeEnqueue frame (queueImage capacity queued)) next)
    refine ⟨args, rfl, result.1, ?_⟩
    simpa only [native_enqueue_exact capacity queued _ fits] using result.2

#print axioms checked_send_queue_exact

end AriaResolvedSend

namespace AriaIntSendBytes

open AriaScalarSnapshot AriaNativeEmptyStorage AriaCheckedSendExpression
open AriaCheckedSendText AriaResolvedSend

/-- The generated int stub clears the buffer, copies a four-byte word,
    advances the offset, and repeats. This model assumes little-endian
    four-byte int object representations and room for every copy. -/
def copyWords : List Int → Nat → List Int
  | [], remaining => List.replicate remaining 0
  | value :: rest, remaining => intBytes value ++ copyWords rest (remaining - 4)

theorem copy_words_exact (values : List Int) (width : Nat)
    (room : values.length * 4 ≤ width) :
    copyWords values width = payload width values := by
  induction values generalizing width with
  | nil => rfl
  | cons value rest ih =>
    have tailRoom : rest.length * 4 ≤ width - 4 := by simp only [List.length_cons] at room; omega
    rw [copyWords, ih _ tailRoom]
    simp only [payload, packInts, List.flatMap_cons, List.length_append,
      List.append_assoc]
    change intBytes value ++ rest.flatMap intBytes ++
      List.replicate (width - 4 - (rest.flatMap intBytes).length) 0 =
      intBytes value ++ rest.flatMap intBytes ++
      List.replicate (width - (4 + (rest.flatMap intBytes).length)) 0
    rw [Nat.sub_sub]

def nativeFrame (width tag sender : Nat) (live : tag ≠ 0) (values : List Int) : Envelope :=
  ⟨tag, live, sender, (copyWords values width).map (fun b => UInt8.ofNat b.toNat)⟩

def referenceFrame (width tag sender : Nat) (live : tag ≠ 0) (values : List Int) : Envelope :=
  ⟨tag, live, sender, (payload width values).map (fun b => UInt8.ofNat b.toNat)⟩

theorem frame_exact (width tag sender : Nat) (live : tag ≠ 0) (values : List Int)
    (room : values.length * 4 ≤ width) :
    nativeFrame width tag sender live values = referenceFrame width tag sender live values := by
  simp [nativeFrame, referenceFrame, copy_words_exact values width room]

/-- Compose the separately modeled byte writer with argument evaluation and
    queue insertion. The width is specialized to the int argument count. -/
theorem checked_int_send_exact
    (lookup : String → Option Binding) (source : List SourceArg) (cpp : String)
    (accepted : checkSource lookup source cpp = true)
    (store : Store) (capacity : Nat) (queued : List Envelope)
    (fits : queued.length ≤ capacity) (tag sender : Nat) (live : tag ≠ 0)
    (resume : Option (List (Option Envelope)) → Store → List (Except Fault Outcome)) :
    ∃ args, source.mapM (resolve lookup) = some args ∧
      checkedExecution cpp args store
        (fun vs => nativeFrame (vs.length * 4) tag sender live vs)
        (fun frame next => resume (nativeEnqueue frame (queueImage capacity queued)) next) =
      some (AriaNativeSendContinuation.finish
        (fun vs => referenceFrame (vs.length * 4) tag sender live vs)
        (fun frame next =>
          resume ((referenceEnqueue capacity queued frame).map (queueImage capacity)) next)
        (AriaNativeSendContinuation.run (fun e s => [reference e s]) store
          (args.map Argument.referenceExpr))) := by
  have bytes : (fun vs => nativeFrame (vs.length * 4) tag sender live vs) =
      (fun vs => referenceFrame (vs.length * 4) tag sender live vs) :=
    funext fun vs => frame_exact _ _ _ _ vs (Nat.le_refl _)
  obtain ⟨args, resolved, _, execution⟩ := checked_send_queue_exact lookup source cpp
    accepted store capacity queued fits
    (fun vs => referenceFrame (vs.length * 4) tag sender live vs) resume
  exact ⟨args, resolved, by rw [bytes]; exact execution⟩

#print axioms checked_int_send_exact

end AriaIntSendBytes

namespace AriaSendHandlerCertificate

open AriaResolvedSend AriaCheckedSendText AriaCheckedSendExpression

/-- A projection of the compiler AST. An unsupported statement occupies
    its own position and cannot disappear from the exported handler. -/
inductive AstStatement where
  | selfSend (target : String) (args : List SourceArg)
  | unsupported

structure Send where
  target : String
  args : List SourceArg

def extract : List AstStatement → Option (List Send)
  | [] => some []
  | .unsupported :: _ => none
  | .selfSend target args :: tail =>
    (extract tail).map (fun sends => ⟨target, args⟩ :: sends)

inductive Extracts : List AstStatement → List Send → Prop where
  | nil : Extracts [] []
  | cons : Extracts tail sends →
      Extracts (.selfSend target args :: tail) (⟨target, args⟩ :: sends)

theorem extraction_exact (ast : List AstStatement) (sends : List Send) :
    extract ast = some sends ↔ Extracts ast sends := by
  induction ast generalizing sends with
  | nil =>
    constructor
    · intro h
      cases h
      exact .nil
    · intro h
      cases h
      rfl
  | cons head tail ih =>
    cases head with
    | unsupported =>
      constructor
      · intro h
        cases h
      · intro h
        cases h
    | selfSend target args =>
      constructor
      · intro h
        cases htail : extract tail with
        | none => simp [extract, htail] at h
        | some rest =>
          have eq : ⟨target, args⟩ :: rest = sends := by simpa [extract, htail] using h
          subst sends
          exact .cons ((ih rest).mp htail)
      · intro h
        cases h with
        | cons rest => simp [extract, (ih _).mpr rest]

/-- Every checked send is instantiated with the continuation for its suffix.
    This higher-order interface lets the per-send proof account for early
    faults and queue effects before invoking the next statement. -/
abbrev Step (State Outcome : Type) := (State → Outcome) → State → Outcome

def run (step : Send → Step State Outcome) (done : State → Outcome) :
    List Send → State → Outcome
  | [] => done
  | send :: tail => step send (run step done tail)

theorem whole_handler_exact
    {ast : List AstStatement} {sends : List Send} (exported : extract ast = some sends)
    (native reference : Send → Step State Outcome) (done : State → Outcome)
    (each : ∀ send ∈ sends, ∀ next state, native send next state = reference send next state)
    (state : State) :
    Extracts ast sends ∧ run native done sends state = run reference done sends state := by
  refine ⟨(extraction_exact _ _).mp exported, ?_⟩
  clear exported ast
  induction sends generalizing state with
  | nil => rfl
  | cons send rest ih =>
    have tail : ∀ next, run native done rest next = run reference done rest next := by
      intro next
      exact ih (fun s member => each s (by simp [member])) next
    simp only [run]
    rw [funext tail]
    exact each send (by simp) _ _

#print axioms extraction_exact
#print axioms whole_handler_exact

end AriaSendHandlerCertificate

namespace AriaCertifiedSendHandler

open AriaResolvedSend AriaCheckedSendText AriaCheckedSendExpression
open AriaNativeEmptyStorage AriaIntSendBytes AriaSendHandlerCertificate

structure Certificate (lookup : String → Option Binding) where
  send : Send
  declarations : String
  args : List Argument
  resolved : send.args.mapM (resolve lookup) = some args
  accepted : checkSource lookup send.args declarations = true

structure FrameContext where
  store : Store
  capacity : Nat
  queued : List Envelope
  fits : queued.length ≤ capacity
  tag : Nat
  sender : Nat
  live : tag ≠ 0

abbrev Results (Outcome : Type) := List (Except Fault Outcome)

def nativeStep (cert : Certificate lookup) (ctx : FrameContext)
    (resume : Option (List (Option Envelope)) → Store → Results Outcome) :
    Option (Results Outcome) :=
  checkedExecution cert.declarations cert.args ctx.store
    (fun vs => nativeFrame (vs.length * 4) ctx.tag ctx.sender ctx.live vs)
    (fun frame next => resume (nativeEnqueue frame (queueImage ctx.capacity ctx.queued)) next)

def referenceStep (cert : Certificate lookup) (ctx : FrameContext)
    (resume : Option (List (Option Envelope)) → Store → Results Outcome) : Results Outcome :=
  AriaNativeSendContinuation.finish
    (fun vs => referenceFrame (vs.length * 4) ctx.tag ctx.sender ctx.live vs)
    (fun frame next =>
      resume ((referenceEnqueue ctx.capacity ctx.queued frame).map (queueImage ctx.capacity)) next)
    (AriaNativeSendContinuation.run (fun e s => [reference e s]) ctx.store
      (cert.args.map Argument.referenceExpr))

theorem step_exact (cert : Certificate lookup) (ctx : FrameContext)
    (resume : Option (List (Option Envelope)) → Store → Results Outcome) :
    nativeStep cert ctx resume = some (referenceStep cert ctx resume) := by
  obtain ⟨args, resolved, exactStep⟩ := checked_int_send_exact lookup cert.send.args
    cert.declarations cert.accepted ctx.store ctx.capacity ctx.queued ctx.fits
    ctx.tag ctx.sender ctx.live resume
  rw [cert.resolved] at resolved
  cases resolved
  exact exactStep

/-- The adapter supplies the packed queue image for a send and interprets
    its result. It decides whether to stop or enter the suffix handler. -/
structure Adapter (State Outcome : Type) where
  context : Send → State → FrameContext
  resume : Send → State → (State → Results Outcome) →
    Option (List (Option Envelope)) → Store → Results Outcome

def runNative (adapter : Adapter State Outcome) (done : State → Results Outcome) :
    List (Certificate lookup) → State → Results Outcome
  | [], state => done state
  | cert :: rest, state =>
    (nativeStep cert (adapter.context cert.send state)
      (adapter.resume cert.send state (runNative adapter done rest))).getD []

def runReference (adapter : Adapter State Outcome) (done : State → Results Outcome) :
    List (Certificate lookup) → State → Results Outcome
  | [], state => done state
  | cert :: rest, state =>
    referenceStep cert (adapter.context cert.send state)
      (adapter.resume cert.send state (runReference adapter done rest))

/-- Certificates discharge step agreement at every position, even when
    earlier sends change the state passed to the suffix. -/
theorem certified_handler_exact (ast : List AstStatement) (certs : List (Certificate lookup))
    (exported : extract ast = some (certs.map Certificate.send))
    (adapter : Adapter State Outcome) (done : State → Results Outcome) (state : State) :
    Extracts ast (certs.map Certificate.send) ∧
    runNative adapter done certs state = runReference adapter done certs state := by
  refine ⟨(extraction_exact _ _).mp exported, ?_⟩
  clear exported ast
  induction certs generalizing state with
  | nil => rfl
  | cons cert rest ih =>
    simp only [runNative, runReference, step_exact, Option.getD_some]
    rw [funext ih]

#print axioms certified_handler_exact

end AriaCertifiedSendHandler

namespace AriaConcreteSendHandler

open AriaCertifiedSendHandler AriaNativeEmptyStorage AriaCheckedSendExpression
open AriaSendHandlerCertificate

structure State (capacity : Nat) where
  store : Store
  queued : List Envelope
  fits : queued.length ≤ capacity

inductive Outcome (capacity : Nat) where
  | complete (state : State capacity)
  | queueOverflow (state : State capacity)
  | invalidImage

def decode : List (Option Envelope) → List Envelope
  | [] => []
  | none :: rest => decode rest
  | some next :: rest => next :: decode rest

theorem decode_image (capacity : Nat) (queued : List Envelope) :
    decode (queueImage capacity queued) = queued := by
  have empty : ∀ n, decode (List.replicate n (none : Option Envelope)) = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, decode, ih]
  unfold queueImage
  induction queued with
  | nil => simp [empty]
  | cons first rest _ =>
    have go : ∀ xs : List Envelope, ∀ n,
        decode (xs.map some ++ List.replicate n none) = xs := by
      intro xs n
      induction xs with
      | nil => simp [empty]
      | cons x xs ih => simp [decode, ih]
    apply go

/-- Overflow keeps prior sends and the effects of argument evaluation.
    A successful send gives its updated store and queue to the suffix. -/
def resume (before : State capacity) (next : State capacity → Results (Outcome capacity))
    (image : Option (List (Option Envelope))) (store : Store) : Results (Outcome capacity) :=
  match image with
  | none => [.ok (.queueOverflow { before with store := store })]
  | some image =>
    let queued := decode image
    if fits : queued.length ≤ capacity then next ⟨store, queued, fits⟩
    else [.ok .invalidImage]

theorem resume_on_image (before : State capacity)
    (next : State capacity → Results (Outcome capacity))
    (queued : List Envelope) (fits : queued.length ≤ capacity) (store : Store) :
    resume before next (some (queueImage capacity queued)) store =
      next ⟨store, queued, fits⟩ := by
  simp [resume, decode_image, fits]

def adapter (tag : Send → { n : Nat // n ≠ 0 }) (sender : Nat) :
    Adapter (State capacity) (Outcome capacity) where
  context send state :=
    ⟨state.store, capacity, state.queued, state.fits, (tag send).val, sender, (tag send).property⟩
  resume := fun _ before next => resume before next

theorem concrete_handler_exact
    (ast : List AstStatement) (certs : List (Certificate lookup))
    (exported : extract ast = some (certs.map Certificate.send))
    (tag : Send → { n : Nat // n ≠ 0 }) (sender : Nat) (state : State capacity) :
    Extracts ast (certs.map Certificate.send) ∧
      runNative (adapter tag sender) (fun s => [.ok (.complete s)]) certs state =
      runReference (adapter tag sender) (fun s => [.ok (.complete s)]) certs state :=
  certified_handler_exact ast certs exported (adapter tag sender) _ state

#print axioms concrete_handler_exact

end AriaConcreteSendHandler

namespace AriaFttsHandlerQueue

open AriaNativeFttsInsertion

abbrev Ordered (pending : List Frame) :=
  pending.Pairwise (fun later earlier => earlier.time ≤ later.time)

def nativeSends (head : Frame) (pending : List Frame) (sends : List Frame) : List Frame :=
  (sends.foldl (fun queue frame => nativePolicy true frame queue) (pending ++ [head])).reverse

def referenceSends (head : Frame) (pending : List Frame) (sends : List Frame) : List Frame :=
  ((sends.foldl (fun queue frame => referenceInsert false frame queue) pending) ++ [head]).reverse

/-- Successful sends compose on the pending suffix, with the executing
    head protected throughout, including on equal-time payload swaps. -/
theorem sends_exact (head : Frame) (pending sends : List Frame) (ordered : Ordered pending) :
    nativeSends head pending sends = referenceSends head pending sends := by
  induction sends generalizing pending with
  | nil => rfl
  | cons frame rest ih =>
    simp only [nativeSends, referenceSends, List.foldl_cons]
    rw [protected_head_is_separate]
    have preserved := pending_insertion_preserves_time_order frame pending ordered
    have step := ftts_insertion_exact false frame pending ordered
    rw [← step]
    exact ih _ preserved

private def frame (tag : Nat) (bytes : List UInt8) : Frame :=
  ⟨0, 0, tag, 0, 100, bytes⟩

/-- With every time equal, the earlier append-only model is observably
    different from FTTS even in the untimed priority fragment. -/
theorem equal_time_payloads_disprove_append :
    (nativeSends (frame 1 []) [] [frame 2 [9, 0, 0, 0], frame 2 [7, 0, 0, 0]]).map
      Frame.bytes = [[], [7, 0, 0, 0], [9, 0, 0, 0]] ∧
    (nativeSends (frame 1 []) [] [frame 2 [9, 0, 0, 0], frame 2 [7, 0, 0, 0]]).map
      Frame.bytes ≠ [[], [9, 0, 0, 0], [7, 0, 0, 0]] := by
  decide

#print axioms sends_exact
#print axioms equal_time_payloads_disprove_append

end AriaFttsHandlerQueue

namespace AriaCertifiedFttsHandler

open AriaNativeFttsInsertion AriaFttsHandlerQueue AriaCertifiedSendHandler
open AriaCheckedSendExpression AriaCheckedSendText AriaSendHandlerCertificate

abbrev Pending := { frames : List Frame // Ordered frames }

structure State where
  store : Store
  pending : Pending

inductive Outcome where
  | complete (state : State)
  | overflow (state : State)
  | argumentFault (fault : Fault)

structure Action (lookup : String → Option AriaResolvedSend.Binding) where
  cert : Certificate lookup
  /-- Scheduling metadata is supplied by the enclosing runtime proof. -/
  header : Frame

def insertNative (frame : Frame) (pending : Pending) : Pending :=
  ⟨nativePolicy false frame pending.val,
    pending_insertion_preserves_time_order frame pending.val pending.property⟩

def insertReference (frame : Frame) (pending : Pending) : Pending :=
  ⟨referenceInsert false frame pending.val, by
    rw [← ftts_insertion_exact false frame pending.val pending.property]
    exact pending_insertion_preserves_time_order frame pending.val pending.property⟩

theorem insert_exact (frame : Frame) (pending : Pending) :
    insertNative frame pending = insertReference frame pending :=
  Subtype.ext (ftts_insertion_exact false frame pending.val pending.property)

/-- One physical slot belongs to the executing actor. Evaluate arguments
    before checking capacity, and retain prior sends on overflow. -/
def execute (eval : Expr → Store → Result)
    (encode : List Int → List UInt8) (insert : Frame → Pending → Pending)
    (capacity : Nat) (state : State) : List (Action lookup) → List Outcome
  | [] => [.complete state]
  | action :: remaining =>
    (AriaNativeSendContinuation.run (fun e s => [eval e s]) state.store
      (action.cert.args.map Argument.referenceExpr)).flatMap fun
    | .error fault => [.argumentFault fault]
    | .ok (values, store) =>
      if state.pending.val.length + 1 < capacity then
        let frame := { action.header with bytes := encode values }
        execute eval encode insert capacity ⟨store, insert frame state.pending⟩ remaining
      else [.overflow { state with store := store }]

def nativeBytes (values : List Int) : List UInt8 :=
  (AriaIntSendBytes.copyWords values (values.length * 4)).map (fun b => UInt8.ofNat b.toNat)

def referenceBytes (values : List Int) : List UInt8 :=
  (AriaScalarSnapshot.payload (values.length * 4) values).map (fun b => UInt8.ofNat b.toNat)

theorem certified_ftts_handler_exact
    (ast : List AstStatement) (actions : List (Action lookup))
    (exported : extract ast = some (actions.map fun action => action.cert.send))
    (capacity : Nat) (state : State) :
    Extracts ast (actions.map fun action => action.cert.send) ∧
      execute emitted nativeBytes insertNative capacity state actions =
      execute reference referenceBytes insertReference capacity state actions := by
  refine ⟨(extraction_exact _ _).mp exported, ?_⟩
  have evalEq : emitted = reference := funext fun e => funext (emitted_exact e)
  have bytesEq : nativeBytes = referenceBytes := funext fun vs => by
    simp [nativeBytes, referenceBytes, AriaIntSendBytes.copy_words_exact vs _ (Nat.le_refl _)]
  have insertEq : insertNative = insertReference := funext fun frame => funext (insert_exact frame)
  rw [evalEq, bytesEq, insertEq]

/-- The suffix update also describes the physical queue with the head
    still present. The state used by execute omits that immutable slot. -/
theorem native_pending_is_physical_suffix (frame head : Frame) (pending : Pending) :
    nativePolicy true frame (pending.val ++ [head]) =
      (insertNative frame pending).val ++ [head] :=
  protected_head_is_separate frame head pending.val

#print axioms certified_ftts_handler_exact

end AriaCertifiedFttsHandler

namespace AriaFttsTimingCertificate

structure Timing where
  after : Option Int
  deadline : Option Int

def literalCpp (value : Int) : String :=
  if value < 0 then "(" ++ toString value ++ ")" else toString value

def initializer (offset : Option Int) (otherwise : String) : String :=
  match offset with
  | none => otherwise
  | some value => "ariaCheckedClockAdd({" ++ literalCpp value ++ ", _ref_now})"

def declarations (timing : Timing) : String :=
  "auto __aria_send_after = " ++ initializer timing.after "_ref_now" ++ "; " ++
  "auto __aria_send_deadline = " ++ initializer timing.deadline "MAX_TIME" ++ "; "

/-- Integers denote mathematical times. Native signed arithmetic bounds
    and the runtime's MAX_TIME configuration are separate checks. -/
def times (timing : Timing) (now maxTime : Int) : Int × Int :=
  (timing.after.elim now (· + now), timing.deadline.elim maxTime (· + now))

def check (timing : Timing) (cpp : String) : Bool :=
  decide (cpp = declarations timing)

structure CheckedAction (lookup : String → Option AriaResolvedSend.Binding) where
  cert : AriaCertifiedSendHandler.Certificate lookup
  timing : Timing
  cppTiming : String
  checked : check timing cppTiming = true

def CheckedAction.action (item : CheckedAction lookup)
    (now maxTime priority : Int) (tag sender : Nat) : AriaCertifiedFttsHandler.Action lookup :=
  let (atTime, deadline) := times item.timing now maxTime
  ⟨item.cert, ⟨atTime, priority, tag, sender, deadline, []⟩⟩

theorem checked_timing_exact (item : CheckedAction lookup)
    (now maxTime priority : Int) (tag sender : Nat) :
    item.cppTiming = declarations item.timing ∧
      ((item.action now maxTime priority tag sender).header.time,
       (item.action now maxTime priority tag sender).header.deadline) =
      times item.timing now maxTime :=
  ⟨of_decide_eq_true item.checked, rfl⟩

/-- Use the checked AST offsets to construct the whole handler's frames.
    Labels and runtime clock values are inputs from the enclosing state. -/
theorem timed_handler_exact
    (ast : List AriaSendHandlerCertificate.AstStatement)
    (actions : List (CheckedAction lookup))
    (now maxTime priority : Int) (tag sender capacity : Nat)
    (state : AriaCertifiedFttsHandler.State)
    (covered : AriaSendHandlerCertificate.extract ast =
      some (actions.map fun item => item.cert.send)) :
    let plan := actions.map fun item => item.action now maxTime priority tag sender
    AriaCertifiedFttsHandler.execute AriaCheckedSendExpression.emitted
      AriaCertifiedFttsHandler.nativeBytes AriaCertifiedFttsHandler.insertNative capacity state plan =
    AriaCertifiedFttsHandler.execute AriaCheckedSendExpression.reference
      AriaCertifiedFttsHandler.referenceBytes AriaCertifiedFttsHandler.insertReference capacity state plan := by
  exact (AriaCertifiedFttsHandler.certified_ftts_handler_exact ast _
    (by simpa [List.map_map, CheckedAction.action] using covered) capacity state).2

def checkedOffset (offset : Option Int) (now defaultValue : Int) : Option Int :=
  match offset with
  | none => some defaultValue
  | some value => AriaScalarAst.checkedInt (value + now)

def checkedTimes (timing : Timing) (now maxTime : Int) : Option (Int × Int) := do
  let arrival ← checkedOffset timing.after now now
  let expiry ← checkedOffset timing.deadline now maxTime
  pure (arrival, expiry)

theorem wide_time_sum_safe (offset now : Int)
    (offsetFits : AriaScalarSnapshot.fitsInt offset) (nowFits : AriaScalarSnapshot.fitsInt now) :
    -(2^63 : Int) ≤ offset + now ∧ offset + now < (2^63 : Int) := by
  unfold AriaScalarSnapshot.fitsInt at *
  omega

theorem checked_times_in_range (timing : Timing) (now maxTime arrival expiry : Int)
    (clock : AriaScalarSnapshot.fitsInt now) (maximum : AriaScalarSnapshot.fitsInt maxTime)
    (success : checkedTimes timing now maxTime = some (arrival, expiry)) :
    (arrival, expiry) = times timing now maxTime ∧
      AriaScalarSnapshot.fitsInt arrival ∧ AriaScalarSnapshot.fitsInt expiry := by
  cases timing with
  | mk after deadline =>
    cases after <;> cases deadline <;>
      simp_all [checkedTimes, checkedOffset, times, AriaScalarAst.checkedInt,
        AriaScalarSnapshot.fitsInt] <;> split at success <;> simp_all
    all_goals try (split at success <;> simp_all)
    all_goals omega

namespace CheckedRun

open AriaCheckedSendExpression AriaCertifiedFttsHandler AriaNativeFttsInsertion

inductive Outcome where
  | complete (state : State)
  | queueOverflow (state : State)
  | clockOverflow (state : State)
  | argumentFault (fault : Fault)

def referenceTimes (timing : Timing) (now maxTime : Int) : Option (Int × Int) :=
  let result := times timing now maxTime
  if (-2147483648 ≤ result.1 ∧ result.1 < 2147483648) ∧
      (-2147483648 ≤ result.2 ∧ result.2 < 2147483648) then
    some result else none

theorem time_step_exact (timing : Timing) (now maxTime : Int)
    (clock : AriaScalarSnapshot.fitsInt now) (maximum : AriaScalarSnapshot.fitsInt maxTime) :
    checkedTimes timing now maxTime = referenceTimes timing now maxTime := by
  cases timing with
  | mk after deadline =>
    cases after <;> cases deadline <;>
      simp_all [checkedTimes, checkedOffset, times, referenceTimes,
        AriaScalarAst.checkedInt, AriaScalarSnapshot.fitsInt]
    all_goals try (split <;> simp_all)
    all_goals try (split <;> simp_all)
    all_goals omega

def execute (eval : Expr → Store → Result) (time : Timing → Int → Int → Option (Int × Int))
    (encode : List Int → List UInt8) (insert : Frame → Pending → Pending)
    (now maxTime priority : Int) (tag sender capacity : Nat) (state : State) :
    List (CheckedAction lookup) → List Outcome
  | [] => [.complete state]
  | item :: tail =>
    (AriaNativeSendContinuation.run (fun e s => [eval e s]) state.store
      (item.cert.args.map AriaCheckedSendText.Argument.referenceExpr)).flatMap fun
    | .error fault => [.argumentFault fault]
    | .ok (values, store) =>
      let afterArgs := { state with store := store }
      match time item.timing now maxTime with
      | none => [.clockOverflow afterArgs]
      | some (arrival, expiry) =>
        if state.pending.val.length + 1 < capacity then
          let frame : Frame := ⟨arrival, priority, tag, sender, expiry, encode values⟩
          execute eval time encode insert now maxTime priority tag sender capacity
            ⟨store, insert frame state.pending⟩ tail
        else [.queueOverflow afterArgs]

theorem handler_exact (actions : List (CheckedAction lookup))
    (now maxTime priority : Int) (tag sender capacity : Nat) (state : State)
    (clock : AriaScalarSnapshot.fitsInt now) (maximum : AriaScalarSnapshot.fitsInt maxTime) :
    execute emitted checkedTimes nativeBytes insertNative now maxTime priority tag sender capacity state actions =
      execute reference referenceTimes referenceBytes insertReference now maxTime priority tag sender capacity state actions := by
  induction actions generalizing state with
  | nil => rfl
  | cons item tail ih =>
    rw [execute, execute]
    have evalEq : emitted = reference := funext fun e => funext (emitted_exact e)
    have bytesEq : nativeBytes = referenceBytes := funext fun vs => by
      simp [nativeBytes, referenceBytes, AriaIntSendBytes.copy_words_exact vs _ (Nat.le_refl _)]
    have insertEq : insertNative = insertReference := funext fun frame => funext (insert_exact frame)
    rw [evalEq, bytesEq, insertEq] at ih
    rw [evalEq, bytesEq, insertEq, time_step_exact item.timing now maxTime clock maximum]
    congr 1
    funext result
    cases result with
    | error => rfl
    | ok pair =>
      obtain ⟨values, store⟩ := pair
      cases h : referenceTimes item.timing now maxTime with
      | none => simp [h]
      | some frame =>
        obtain ⟨arrival, expiry⟩ := frame
        simp only [h]
        split
        · exact ih _
        · rfl

#print axioms handler_exact
end CheckedRun

#print axioms checked_times_in_range
#print axioms timed_handler_exact
#print axioms checked_timing_exact

end AriaFttsTimingCertificate

namespace AriaVerifiedSendExport

open AriaResolvedSend AriaSendHandlerCertificate AriaFttsTimingCertificate

/-- Timing offsets are projected from the same typed AST node as the arguments. -/
structure Entry where
  source : AstStatement
  timing : Timing

structure Emitted where
  target : String
  arguments : String
  timing : String

abbrev Covered (lookup : String → Option Binding) (entries : List Entry) :=
  { plan : List (CheckedAction lookup) //
    extract (entries.map Entry.source) = some (plan.map fun item => item.cert.send) }

private def certifyOne (lookup : String → Option Binding)
    (target : String) (args : List SourceArg) (timing : Timing) (cpp : Emitted) :
    Option { item : CheckedAction lookup // item.cert.send = ⟨target, args⟩ } :=
  if cpp.target != target then none
  else
    match resolved : args.mapM (resolve lookup) with
    | none => none
    | some bound =>
      if accepted : checkSource lookup args cpp.arguments = true then
        if clock : check timing cpp.timing = true then
          some ⟨⟨⟨⟨target, args⟩, cpp.arguments, bound, resolved, accepted⟩,
            timing, cpp.timing, clock⟩, rfl⟩
        else none
      else none

/-- Traverse the projected handler and emitted calls in lockstep. Any
    unsupported statement, missing call, or failed check rejects the handler. -/
def certify (lookup : String → Option Binding) :
    (entries : List Entry) → List Emitted → Option (Covered lookup entries)
  | [], [] => some ⟨[], rfl⟩
  | ⟨.selfSend target args, timing⟩ :: tail, cpp :: rest => do
    let ⟨item, same⟩ ← certifyOne lookup target args timing cpp
    let ⟨suffix, covered⟩ ← certify lookup tail rest
    pure ⟨item :: suffix, by
      change (extract (tail.map Entry.source)).map (fun sends => ⟨target, args⟩ :: sends) =
        some (item.cert.send :: suffix.map fun item => item.cert.send)
      rw [covered, same]
      rfl⟩
  | _, _ => none

/-- Declarative admission conditions for the supported AST projection. -/
inductive Matches (lookup : String → Option Binding) : List Entry → List Emitted → Prop where
  | nil : Matches lookup [] []
  | cons : cpp.target = target →
      checkSource lookup args cpp.arguments = true →
      check timing cpp.timing = true →
      Matches lookup entries calls →
      Matches lookup (⟨.selfSend target args, timing⟩ :: entries) (cpp :: calls)

theorem certify_complete (matched : Matches lookup entries calls) :
    (certify lookup entries calls).isSome = true := by
  induction matched with
  | nil => rfl
  | @cons target args timing entries calls cpp named checked timed rest ih =>
    cases h : args.mapM (resolve lookup) with
    | none => simp [checkSource, h] at checked
    | some bound =>
      cases c : certify lookup entries calls with
      | none => simp [c] at ih
      | some proof =>
        simp [certify, certifyOne, named, h, checked, timed, c]
        split <;> simp_all

theorem certified_export_handler_exact
    {lookup : String → Option Binding} {entries : List Entry} {cpp : List Emitted}
    {certificate : Covered lookup entries}
    (_accepted : certify lookup entries cpp = some certificate)
    (now maxTime priority : Int) (tag sender capacity : Nat)
    (state : AriaCertifiedFttsHandler.State)
    (clock : AriaScalarSnapshot.fitsInt now) (maximum : AriaScalarSnapshot.fitsInt maxTime) :
    Extracts (entries.map Entry.source) (certificate.val.map fun item => item.cert.send) ∧
      CheckedRun.execute AriaCheckedSendExpression.emitted checkedTimes
        AriaCertifiedFttsHandler.nativeBytes AriaCertifiedFttsHandler.insertNative
        now maxTime priority tag sender capacity state certificate.val =
      CheckedRun.execute AriaCheckedSendExpression.reference CheckedRun.referenceTimes
        AriaCertifiedFttsHandler.referenceBytes AriaCertifiedFttsHandler.insertReference
        now maxTime priority tag sender capacity state certificate.val :=
  ⟨(extraction_exact _ _).mp certificate.property,
    CheckedRun.handler_exact certificate.val now maxTime priority tag sender capacity state clock maximum⟩

#print axioms certified_export_handler_exact

end AriaVerifiedSendExport

namespace AriaSendSourceAudit

open AriaResolvedSend AriaVerifiedSendExport AriaSendHandlerCertificate

/-- Recognize declarations only at the current brace level. -/
private def candidates (signature : List String) : Nat → List String → List (List String)
  | _, [] => []
  | depth, token :: rest =>
    let found := candidates signature
      (if token == "{" then depth + 1 else if token == "}" then depth - 1 else depth) rest
    if depth == 0 && (token :: rest).take signature.length == signature then
      (token :: rest).drop signature.length :: found
    else found

private def enclosed : Nat → List String → List String → Option (List String)
  | _, [], _ => none
  | depth, "{" :: rest, acc => enclosed (depth + 1) rest ("{" :: acc)
  | 0, "}" :: _, acc => some acc.reverse
  | depth + 1, "}" :: rest, acc => enclosed depth rest ("}" :: acc)
  | depth, token :: rest, acc => enclosed depth rest (token :: acc)

inductive Field where
  | scalar (name : String)
  | array (name : String) (length : Nat)

def fieldTokens : Field → List String
  | .scalar name => ["int", name, ";"]
  | .array name length => ["int", "[", toString length, "]", name, ";"]

def lookupFields (fields : List Field) (contents : String → Nat → Int) : String → Option Binding :=
  let rec find (slot : Nat) : List Field → String → Option Binding
    | [], _ => none
    | .scalar name :: rest, key =>
      if name = key then some (.intSlot slot) else find (slot + 1) rest key
    | .array name length :: rest, key =>
      if name = key then some (.intArray ((List.range length).map (contents name))) else find slot rest key
  find 0 fields

def argTokens : SourceArg → List String
  | .literal value => [toString value]
  | .increment name => [name, "++"]
  | .read name _ offset => [name, "["] ++ argTokens offset ++ ["]"]

private def timingTokens (keyword : String) : Option Int → List String
  | none => []
  | some value =>
    [keyword, "("] ++
      (if value < 0 then ["-", toString (-value)] else [toString value]) ++ [")"]

def entryTokens (entry : Entry) : Option (List String) :=
  match entry.source with
  | .unsupported => none
  | .selfSend target args =>
    some (["self", ".", target, "("] ++ List.intercalate [","] (args.map argTokens) ++ [")"] ++
      timingTokens "after" entry.timing.after ++ timingTokens "deadline" entry.timing.deadline ++ [";"])

private def fieldNames : List String → Option (List String)
  | [name] => some [name]
  | name :: "," :: rest => (fieldNames rest).map (name :: ·)
  | _ => none

private def declarationTokens (declaration : List String) : Option (List String) := do
  match declaration with
  | "int" :: "[" :: length :: "]" :: names =>
    let size ← length.toNat?
    let identifiers ← fieldNames names
    pure (identifiers.flatMap fun name => fieldTokens (.array name size))
  | "int" :: names =>
    let identifiers ← fieldNames names
    pure (identifiers.flatMap fun name => fieldTokens (.scalar name))
  | _ => none

private def normalizeGroups : List (List String) → Option (List String)
  | [[]] => some []
  | head :: tail => do
    let fields ← declarationTokens head
    pure (fields ++ (← normalizeGroups tail))
  | [] => none

private def splitDeclarations : List String → List String → List (List String)
  | [], current => [current.reverse]
  | ";" :: tail, current => current.reverse :: splitDeclarations tail []
  | token :: tail, current => splitDeclarations tail (token :: current)

/-- Java exports one binding per declarator, so group syntax is normalized
    independently before checking field order, type and array dimensions. -/
def normalizeFields (tokens : List String) : Option (List String) :=
  normalizeGroups (splitDeclarations tokens [])

def sourceParameterTokens (parameters : List String) : List String :=
  List.intercalate [","] (parameters.map fun name => ["int", name])

def nativeParameterTokens (parameters : List String) : List String :=
  List.intercalate [","] (parameters.map fun name => ["int", "_ref_" ++ name])

def checkNativeParameters (parameters : List String) (cpp : String) : Bool :=
  decide (AriaScalarCppText.lex cpp = some (nativeParameterTokens parameters))

theorem native_parameters_exact (parameters : List String) (cpp : String) :
    checkNativeParameters parameters cpp = true ↔
      AriaScalarCppText.lex cpp = some (nativeParameterTokens parameters) := by
  simp [checkNativeParameters]

private def classMembers (source actor : String) : Option (List String) := do
  let tokens ← AriaScalarCppText.lex source
  let [declaration] := candidates ["reactiveclass", actor] 0 tokens | none
  let header ← match declaration with
    | "implements" :: first :: remaining =>
      if first = "(" then none else some (remaining.dropWhile (· != "("))
    | "(" :: _ => some declaration
    | _ => none
  let "(" :: capacity :: ")" :: "{" :: classTail := header | none
  let _ ← capacity.toNat?
  enclosed 0 classTail []

def declaresReferenceType (source name : String) : Bool :=
  match AriaScalarCppText.lex source with
  | none => false
  | some tokens =>
    match candidates ["reactiveclass", name] 0 tokens, candidates ["interface", name] 0 tokens with
    | ["(" :: _], [] | ["extends" :: _], [] | ["implements" :: _], [] => true
    | [], ["{" :: _] | [], ["extends" :: _] => true
    | _, _ => false

/-- Read the selected handler's complete formal-parameter token list.
    Array dimensions and all formal types remain visible to the audit. -/
def handlerSignature (source actor handler : String) : Option (List String) := do
  let members ← classMembers source actor
  let [tail] := candidates ["msgsrv", handler, "("] 0 members | none
  let parameters := tail.takeWhile (· != ")")
  match tail.drop parameters.length with
  | ")" :: "{" :: _ => some parameters
  | _ => none

def sourceParts (source actor handler : String) (parameters : List String) : Option (List String × List String) := do
  let members ← classMembers source actor
  let fields ← match candidates ["statevars", "{"] 0 members with
    | [] => some []
    | [tail] => enclosed 0 tail []
    | _ => none
  let [tail] := candidates (["msgsrv", handler, "("] ++ sourceParameterTokens parameters ++ [")", "{"]) 0 members | none
  let body ← enclosed 0 tail []
  pure (← normalizeFields fields, body)

def checkSourceProjection (source actor handler : String) (parameters : List String) (fields : List Field)
    (entries : List Entry) : Bool :=
  match entries.mapM entryTokens with
  | none => false
  | some body =>
    decide (sourceParts source actor handler parameters = some (fields.flatMap fieldTokens, body.flatten))

theorem source_projection_iff (source actor handler : String)
    (parameters : List String) (fields : List Field) (entries : List Entry) :
    checkSourceProjection source actor handler parameters fields entries = true ↔
      ∃ body, entries.mapM entryTokens = some body ∧
        sourceParts source actor handler parameters = some (fields.flatMap fieldTokens, body.flatten) := by
  cases h : entries.mapM entryTokens <;> simp [checkSourceProjection, h]

/-- Compare the export against the entire selected source body and field
    declarations before using its C++ certificate. Diagnostic line numbers
    are checked by the C++ argument declaration certificate. -/
theorem source_checked_handler_exact
    {source actor handler cppSignature : String} {parameters : List String} {fields : List Field} {entries : List Entry}
    {cpp : List Emitted} {contents : String → Nat → Int}
    {certificate : Covered (lookupFields fields contents) entries}
    (sourceOK : checkSourceProjection source actor handler parameters fields entries = true)
    (signatureOK : checkNativeParameters parameters cppSignature = true)
    (cppOK : certify (lookupFields fields contents) entries cpp = some certificate)
    (now maxTime priority : Int) (tag sender capacity : Nat)
    (state : AriaCertifiedFttsHandler.State)
    (clock : AriaScalarSnapshot.fitsInt now) (maximum : AriaScalarSnapshot.fitsInt maxTime) :
    AriaScalarCppText.lex cppSignature = some (nativeParameterTokens parameters) ∧
    (∃ body, entries.mapM entryTokens = some body ∧
      sourceParts source actor handler parameters = some (fields.flatMap fieldTokens, body.flatten)) ∧
    AriaFttsTimingCertificate.CheckedRun.execute AriaCheckedSendExpression.emitted
      AriaFttsTimingCertificate.checkedTimes AriaCertifiedFttsHandler.nativeBytes
      AriaCertifiedFttsHandler.insertNative now maxTime priority tag sender capacity state certificate.val =
    AriaFttsTimingCertificate.CheckedRun.execute AriaCheckedSendExpression.reference
      AriaFttsTimingCertificate.CheckedRun.referenceTimes AriaCertifiedFttsHandler.referenceBytes
      AriaCertifiedFttsHandler.insertReference now maxTime priority tag sender capacity state certificate.val := by
  refine ⟨(native_parameters_exact _ _).mp signatureOK, ?_,
    (certified_export_handler_exact cppOK now maxTime priority tag sender capacity state clock maximum).2⟩
  cases h : entries.mapM entryTokens with
  | none => simp [checkSourceProjection, h] at sourceOK
  | some body =>
    exact ⟨body, rfl, of_decide_eq_true (by simpa only [checkSourceProjection, h] using sourceOK)⟩

#print axioms source_checked_handler_exact

end AriaSendSourceAudit

namespace AriaFttsActorReferences

open AriaNativeFttsInsertion AriaFttsHandlerQueue

inductive Value where
  | scalarBytes (bytes : List UInt8)
  | nullActor
  | actor (id : UInt32)

inductive Stored where
  | scalarBytes (bytes : List UInt8)
  | nullPointer
  | pointer (address : Nat)

/-- A typed projection of one queue payload, after identifying fields
    using the handler signature. The actor address is local to one run. -/
def storeValue (address : UInt32 → Nat) : Value → Stored
  | .scalarBytes bytes => .scalarBytes bytes
  | .nullActor => .nullPointer
  | .actor id => .pointer (address id)

def loadValue (identify : Nat → Option UInt32) : Stored → Option Value
  | .scalarBytes bytes => some (.scalarBytes bytes)
  | .nullPointer => some .nullActor
  | .pointer address => (identify address).map Value.actor

theorem load_payload (address : UInt32 → Nat) (identify : Nat → Option UInt32)
    (inverse : ∀ id, identify (address id) = some id) (fields : List Value) :
    (fields.map (storeValue address)).mapM (loadValue identify) = some fields := by
  induction fields with
  | nil => rfl
  | cons first rest ih =>
    cases first with
    | scalarBytes bytes => simp [storeValue, loadValue, ih]
    | nullActor => simp [storeValue, loadValue, ih]
    | actor id => simp [storeValue, loadValue, inverse, ih]

/-- Canonical comparison bytes. Existing scalar bytes are unchanged.
    References use a presence byte and a fixed-width big-endian ID. -/
def canonical : Value → List UInt8
  | .scalarBytes bytes => bytes
  | .nullActor => [0, 0, 0, 0, 0]
  | .actor id =>
    let n := id.toNat
    [1, UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536),
     UInt8.ofNat (n / 256), UInt8.ofNat n]

structure Message where
  header : Frame
  fields : List Value

def key (message : Message) : Frame :=
  { message.header with bytes := message.fields.flatMap canonical }

def normalize (identify : Nat → Option UInt32) (header : Frame) (payload : List Stored) :
    Option Frame := do
  let fields ← payload.mapM (loadValue identify)
  pure (key ⟨header, fields⟩)

theorem normalize_exact (address : UInt32 → Nat) (identify : Nat → Option UInt32)
    (inverse : ∀ id, identify (address id) = some id) (message : Message) :
    normalize identify message.header (message.fields.map (storeValue address)) =
      some (key message) := by
  simp [normalize, load_payload address identify inverse]

def normalizeRun (address : UInt32 → Nat) (identify : Nat → Option UInt32)
    (head : Frame) (pending : List Frame) (messages : List Message) : Option (List Frame) := do
  let frames ← messages.mapM fun m => normalize identify m.header (m.fields.map (storeValue address))
  pure (nativeSends head pending frames)

theorem normalized_run_exact (address : UInt32 → Nat) (identify : Nat → Option UInt32)
    (inverse : ∀ id, identify (address id) = some id)
    (head : Frame) (pending : List Frame) (ordered : Ordered pending) (messages : List Message) :
    normalizeRun address identify head pending messages =
      some (referenceSends head pending (messages.map key)) := by
  have decoded : (messages.mapM fun m =>
      normalize identify m.header (m.fields.map (storeValue address))) = some (messages.map key) := by
    induction messages with
    | nil => rfl
    | cons m tail ih =>
      rw [List.mapM_cons, ih, normalize_exact address identify inverse]
      rfl
  simp [normalizeRun, decoded, sends_exact head pending _ ordered]

/-- With stable reference encoding, changes in addresses cannot change
    the resulting FTTS order of pending sends. -/
theorem actor_layout_independent
    (addressA addressB : UInt32 → Nat) (identifyA identifyB : Nat → Option UInt32)
    (inverseA : ∀ id, identifyA (addressA id) = some id)
    (inverseB : ∀ id, identifyB (addressB id) = some id)
    (head : Frame) (pending : List Frame) (ordered : Ordered pending) (messages : List Message) :
    normalizeRun addressA identifyA head pending messages =
      normalizeRun addressB identifyB head pending messages := by
  rw [normalized_run_exact addressA identifyA inverseA head pending ordered,
      normalized_run_exact addressB identifyB inverseB head pending ordered]

example : compare (canonical (.actor 255)) (canonical (.actor 256)) = .lt := by decide
example : compare (canonical .nullActor) (canonical (.actor 0)) = .lt := by decide

#print axioms actor_layout_independent

end AriaFttsActorReferences


namespace AriaFttsSegmentedPayload

open AriaNativeFttsInsertion

abbrev Chunk := List UInt8 × List UInt8

def thenCompare (first rest : Ordering) : Ordering :=
  if first = .eq then rest else first

def segmented : List Chunk → Ordering
  | [] => .eq
  | (left, right) :: rest => thenCompare (compare left right) (segmented rest)

private theorem compare_append_aligned {α : Type} [Ord α]
    (left right tailL tailR : List α) (width : left.length = right.length) :
    compare (left ++ tailL) (right ++ tailR) =
      thenCompare (compare left right) (compare tailL tailR) := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => simp [thenCompare, List.instOrd, List.compareLex]
    | cons => simp at width
  | cons a rest ih =>
    cases right with
    | nil => simp at width
    | cons b more =>
      have aligned : rest.length = more.length := by simpa using width
      change List.compareLex compare (a :: (rest ++ tailL)) (b :: (more ++ tailR)) =
        thenCompare (List.compareLex compare (a :: rest) (b :: more)) (compare tailL tailR)
      have suffix := ih more aligned
      change List.compareLex compare (rest ++ tailL) (more ++ tailR) =
        thenCompare (List.compareLex compare rest more) (compare tailL tailR) at suffix
      cases order : compare a b <;> simp [List.compareLex, order, thenCompare, suffix]

/-- FTTS only compares payloads with the same message tag. Each pair of
    chunks therefore has the same width in the receiver's parameter layout.
    A chunk can be a scalar span, a canonical actor key, or trailing bytes. -/
theorem segmented_exact (chunks : List Chunk)
    (width : ∀ part ∈ chunks, part.1.length = part.2.length) :
    segmented chunks = compare (chunks.flatMap Prod.fst) (chunks.flatMap Prod.snd) := by
  induction chunks with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨left, right⟩ := first
    simp only [segmented, List.flatMap_cons]
    rw [ih (fun part member => width part (List.mem_cons_of_mem _ member))]
    exact (compare_append_aligned left right _ _ (width (left, right) (by simp))).symm

/-- The generated short-circuit comparison and the reference FTTS tie
    predicate agree for a common payload layout. -/
theorem segmented_tie_exact (left right : Frame) (chunks : List Chunk)
    (width : ∀ part ∈ chunks, part.1.length = part.2.length)
    (leftBytes : left.bytes = chunks.flatMap Prod.fst)
    (rightBytes : right.bytes = chunks.flatMap Prod.snd) :
    nativeTieWith left right (segmented chunks == .lt) = tieBefore left right := by
  rw [segmented_exact chunks width, ← leftBytes, ← rightBytes]
  exact native_tie_before_exact left right

-- The actor field decides even when a later scalar span favors the other message.
example : segmented [([7], [7]),
    (AriaFttsActorReferences.canonical (.actor 255), AriaFttsActorReferences.canonical (.actor 256)),
    ([9], [2])] = .lt := by decide

#print axioms segmented_tie_exact

end AriaFttsSegmentedPayload

namespace AriaFttsPayloadLayout

/-- Scalar widths include all array elements. Packed booleans consume no
    offset during the ordinary-field pass and occupy bytes at the end. -/
inductive Field where
  | scalar (bytes : Nat)
  | reference (count : Nat)
  | booleans (count : Nat)

def width (pointerSize : Nat) : Field → Nat
  | .scalar bytes => bytes
  | .reference count => count * pointerSize
  | .booleans _ => 0

def ordinaryWidth (pointerSize : Nat) (fields : List Field) : Nat :=
  (fields.map (width pointerSize)).sum

structure Span where
  offset : Nat
  bytes : Nat
  isReference : Bool

def referenceSpans (pointerSize offset : Nat) : Nat → List Span
  | 0 => []
  | count + 1 =>
    ⟨offset, pointerSize, true⟩ :: referenceSpans pointerSize (offset + pointerSize) count

/-- `offset` and `scalarStart` correspond to the C++ cursors.
    Zero-length scalar spans represent a skipped comparison. -/
def scan (pointerSize capacity : Nat) : List Field → Nat → Nat → List Span
  | [], _, scalarStart => [⟨scalarStart, capacity - scalarStart, false⟩]
  | .scalar bytes :: tail, offset, scalarStart =>
    scan pointerSize capacity tail (offset + bytes) scalarStart
  | .booleans _ :: tail, offset, scalarStart =>
    scan pointerSize capacity tail offset scalarStart
  | .reference count :: tail, offset, scalarStart =>
    let stop := offset + count * pointerSize
    ⟨scalarStart, offset - scalarStart, false⟩ ::
      (referenceSpans pointerSize offset count ++ scan pointerSize capacity tail stop stop)

/-- Each comparison ends exactly where the next begins. -/
inductive Tiles : Nat → Nat → List Span → Prop where
  | nil : Tiles pos pos []
  | cons : Tiles (pos + bytes) finish tail →
      Tiles pos finish (⟨pos, bytes, ref⟩ :: tail)

private theorem tiles_append (first : Tiles start middle xs) (next : Tiles middle finish ys) :
    Tiles start finish (xs ++ ys) := by
  induction first with
  | nil => exact next
  | cons _ ih => exact .cons (ih next)

private theorem reference_tiles (pointerSize offset count : Nat) :
    Tiles offset (offset + count * pointerSize) (referenceSpans pointerSize offset count) := by
  induction count generalizing offset with
  | zero => simpa [referenceSpans] using (Tiles.nil (pos := offset))
  | succ count ih =>
    have step := Tiles.cons (ref := true) (ih (offset + pointerSize))
    simpa [referenceSpans, Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step

theorem scan_tiles (pointerSize capacity : Nat) (fields : List Field)
    (offset scalarStart : Nat) (cursor : scalarStart ≤ offset)
    (room : offset + ordinaryWidth pointerSize fields ≤ capacity) :
    Tiles scalarStart capacity (scan pointerSize capacity fields offset scalarStart) := by
  induction fields generalizing offset scalarStart with
  | nil =>
    have bound : scalarStart ≤ capacity := by simp [ordinaryWidth] at room; omega
    simpa [scan, Nat.add_sub_of_le bound] using (Tiles.cons (ref := false)
      (Tiles.nil (pos := scalarStart + (capacity - scalarStart))))
  | cons field tail ih =>
    have room' : offset + width pointerSize field + ordinaryWidth pointerSize tail ≤ capacity := by
      simpa [ordinaryWidth, Nat.add_assoc] using room
    cases field with
    | scalar bytes =>
      exact ih (offset + bytes) scalarStart (by omega) (by simpa [width] using room')
    | booleans count =>
      exact ih offset scalarStart cursor (by simpa [width] using room')
    | reference count =>
      have suffix := ih (offset + count * pointerSize) (offset + count * pointerSize)
        (Nat.le_refl _) (by simpa [width] using room')
      have rest := tiles_append (reference_tiles pointerSize offset count) suffix
      apply Tiles.cons
      simpa [Nat.add_sub_of_le cursor] using rest

def referenceOffsets (pointerSize : Nat) : List Field → Nat → List Nat
  | [], _ => []
  | field :: tail, offset =>
    let next := referenceOffsets pointerSize tail (offset + width pointerSize field)
    match field with
    | .reference count => (List.range count).map (fun i => offset + i * pointerSize) ++ next
    | _ => next

private theorem reference_spans_offsets (pointerSize offset count : Nat) :
    (referenceSpans pointerSize offset count).map Span.offset =
      (List.range count).map (fun i => offset + i * pointerSize) := by
  induction count generalizing offset with
  | zero => rfl
  | succ count ih =>
    simp [referenceSpans, List.range_succ_eq_map, ih, Nat.succ_mul,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem scan_reference_offsets (pointerSize capacity : Nat) (fields : List Field)
    (offset scalarStart : Nat) :
    ((scan pointerSize capacity fields offset scalarStart).filter Span.isReference).map Span.offset =
      referenceOffsets pointerSize fields offset := by
  induction fields generalizing offset scalarStart with
  | nil => rfl
  | cons field tail ih =>
    cases field with
    | scalar bytes => exact ih _ _
    | booleans count => simpa [scan, referenceOffsets, width] using ih offset scalarStart
    | reference count =>
      have allRefs : (referenceSpans pointerSize offset count).filter Span.isReference =
          referenceSpans pointerSize offset count := by
        induction count generalizing offset with
        | zero => rfl
        | succ count ih => simp [referenceSpans, ih]
      simp [scan, referenceOffsets, width, List.filter_append, allRefs, reference_spans_offsets, ih]

theorem Tiles.starts_le_finish (tiled : Tiles start finish spans) : start ≤ finish := by
  induction tiled with
  | nil => exact Nat.le_refl _
  | cons _ ih => omega

theorem Tiles.span_in_bounds (tiled : Tiles start finish spans) (span : Span)
    (member : span ∈ spans) : start ≤ span.offset ∧ span.offset + span.bytes ≤ finish := by
  induction tiled with
  | nil => simp at member
  | @cons pos bytes finish tail ref next ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨Nat.le_refl _, next.starts_le_finish⟩
    · have bound := ih member
      exact ⟨by omega, bound.2⟩

open AriaFttsActorReferences AriaFttsSegmentedPayload

def comparisonBytes (payload : List UInt8) (identity : Nat → Option UInt32)
    (span : Span) : List UInt8 :=
  if span.isReference then canonical ((identity span.offset).elim .nullActor .actor)
  else (payload.drop span.offset).take span.bytes

def comparisonChunks (spans : List Span) (left right : List UInt8)
    (leftID rightID : Nat → Option UInt32) : List Chunk :=
  spans.map fun span => (comparisonBytes left leftID span, comparisonBytes right rightID span)

theorem layout_supports_segmented_comparison (pointerSize capacity : Nat) (fields : List Field)
    (room : ordinaryWidth pointerSize fields ≤ capacity)
    (left right : List UInt8) (leftSize : left.length = capacity) (rightSize : right.length = capacity)
    (leftID rightID : Nat → Option UInt32) :
    let chunks := comparisonChunks (scan pointerSize capacity fields 0 0) left right leftID rightID
    segmented chunks = compare (chunks.flatMap Prod.fst) (chunks.flatMap Prod.snd) := by
  dsimp only
  apply segmented_exact
  intro chunk member
  obtain ⟨span, inside, rfl⟩ := List.mem_map.mp member
  have bounds := (scan_tiles pointerSize capacity fields 0 0 (by omega)
    (by simpa using room)).span_in_bounds span inside
  simp only [comparisonBytes]
  split
  · cases leftID span.offset <;> cases rightID span.offset <;> rfl
  · have fits : span.bytes ≤ capacity - span.offset := by omega
    simp [List.length_take, List.length_drop, leftSize, rightSize, Nat.min_eq_left fits]

example : referenceOffsets 8 [.scalar 12, .booleans 9, .reference 2, .scalar 4] 0 =
    [12, 20] := by decide

#print axioms scan_tiles
#print axioms scan_reference_offsets
#print axioms layout_supports_segmented_comparison

end AriaFttsPayloadLayout

namespace AriaTypedFttsLayout

open AriaFttsPayloadLayout AriaFttsSegmentedPayload

inductive Kind where
  | bool | byte | short | int | float | double | reference
  deriving DecidableEq

structure Parameter where
  name : String
  kind : Kind
  shape : List Nat
  deriving DecidableEq

structure Placement where
  offset : Nat
  width : Nat
  deriving DecidableEq

def storage (param : Parameter) : Field :=
  let count := param.shape.foldl (· * ·) 1
  match param.kind with
  | .bool => .booleans count
  | .reference => .reference count
  | .byte => .scalar count
  | .short => .scalar (count * 2)
  | .int | .float => .scalar (count * 4)
  | .double => .scalar (count * 8)

def placements (pointerSize : Nat) : List Parameter → Nat → Nat → List Placement
  | [], _, _ => []
  | param :: tail, bytes, bits =>
    match storage param with
    | .booleans count => ⟨bits, count⟩ :: placements pointerSize tail bytes (bits + count)
    | field =>
      let n := width pointerSize field
      ⟨bytes, n⟩ :: placements pointerSize tail (bytes + n) bits

def boolBits (fields : List Field) : Nat :=
  (fields.map fun f => match f with | .booleans bits => bits | _ => 0).sum

def check (pointerSize capacity : Nat) (params : List Parameter)
    (exported : List Placement) (ordinary packed : Nat) : Bool :=
  let fields := params.map storage
  decide (exported = placements pointerSize params 0 0 ∧
    ordinary = ordinaryWidth pointerSize fields ∧ packed = boolBits fields ∧
    ordinary + (packed + 7) / 8 ≤ capacity)

theorem checked_layout (pointerSize capacity : Nat) (params : List Parameter)
    (exported : List Placement) (ordinary packed : Nat)
    (accepted : check pointerSize capacity params exported ordinary packed = true) :
    exported = placements pointerSize params 0 0 ∧
    Tiles 0 capacity (scan pointerSize capacity (params.map storage) 0 0) ∧
    ((scan pointerSize capacity (params.map storage) 0 0).filter
      Span.isReference).map Span.offset =
      referenceOffsets pointerSize (params.map storage) 0 := by
  obtain ⟨offsets, bytes, _, room⟩ := of_decide_eq_true accepted
  have fits : ordinaryWidth pointerSize (params.map storage) ≤ capacity := by omega
  exact ⟨offsets, scan_tiles _ _ _ 0 0 (by omega) (by simpa using fits),
    scan_reference_offsets _ _ _ 0 0⟩

/-- A checked layout supplies the payload comparison used at the FTTS tie
    inside a handler. Actor identities are supplied by the runtime model. -/
theorem checked_payload_comparison (pointerSize capacity : Nat) (params : List Parameter)
    (exported : List Placement) (ordinary packed : Nat)
    (accepted : check pointerSize capacity params exported ordinary packed = true)
    (left right : List UInt8) (leftSize : left.length = capacity) (rightSize : right.length = capacity)
    (leftID rightID : Nat → Option UInt32) :
    let chunks := comparisonChunks (scan pointerSize capacity (params.map storage) 0 0)
      left right leftID rightID
    segmented chunks = compare (chunks.flatMap Prod.fst) (chunks.flatMap Prod.snd) := by
  obtain ⟨_, bytes, _, room⟩ := of_decide_eq_true accepted
  apply layout_supports_segmented_comparison _ _ _ _ _ _ leftSize rightSize
  omega

theorem checked_ftts_tie (pointerSize capacity : Nat) (params : List Parameter)
    (exported : List Placement) (ordinary packed : Nat)
    (accepted : check pointerSize capacity params exported ordinary packed = true)
    (left right : List UInt8) (leftSize : left.length = capacity) (rightSize : right.length = capacity)
    (leftID rightID : Nat → Option UInt32) (leftHeader rightHeader : AriaNativeFttsInsertion.Frame) :
    let chunks := comparisonChunks (scan pointerSize capacity (params.map storage) 0 0)
      left right leftID rightID
    let a := { leftHeader with bytes := chunks.flatMap Prod.fst }
    let b := { rightHeader with bytes := chunks.flatMap Prod.snd }
    AriaNativeFttsInsertion.nativeTieWith a b (segmented chunks == .lt) =
      AriaNativeFttsInsertion.tieBefore a b := by
  dsimp only
  rw [checked_payload_comparison _ _ _ _ _ _ accepted _ _ leftSize rightSize leftID rightID]
  exact AriaNativeFttsInsertion.native_tie_before_exact _ _

#print axioms checked_ftts_tie
#print axioms checked_layout
#print axioms checked_payload_comparison

end AriaTypedFttsLayout

namespace AriaLayoutCheckedHandler

open AriaNativeFttsInsertion AriaFttsPayloadLayout AriaFttsSegmentedPayload
open AriaTypedFttsLayout AriaCertifiedFttsHandler AriaFttsTimingCertificate

/-- A same-tag comparison uses one checked layout and two payloads.
    The frame keys retain the logical identity of the actual references. -/
structure PairLayout (a b : Frame) where
  pointerSize : Nat
  capacity : Nat
  params : List Parameter
  reported : List Placement
  ordinary : Nat
  packed : Nat
  accepted : check pointerSize capacity params reported ordinary packed = true
  left : List UInt8
  right : List UInt8
  leftSize : left.length = capacity
  rightSize : right.length = capacity
  leftID : Nat → Option UInt32
  rightID : Nat → Option UInt32
  leftKey : a.bytes = (comparisonChunks (scan pointerSize capacity (params.map storage) 0 0)
    left right leftID rightID).flatMap Prod.fst
  rightKey : b.bytes = (comparisonChunks (scan pointerSize capacity (params.map storage) 0 0)
    left right leftID rightID).flatMap Prod.snd

def tie (select : (a b : Frame) → Option (PairLayout a b)) (a b : Frame) : Bool :=
  match select a b with
  | none => nativeTieBefore a b
  | some pair =>
    let chunks := comparisonChunks
      (scan pair.pointerSize pair.capacity (pair.params.map storage) 0 0)
      pair.left pair.right pair.leftID pair.rightID
    nativeTieWith a b (segmented chunks == .lt)

theorem tie_exact (select : (a b : Frame) → Option (PairLayout a b)) (a b : Frame) :
    tie select a b = nativeTieBefore a b := by
  unfold tie
  split
  · rfl
  · rename_i pair _
    unfold nativeTieBefore
    rw [pair.leftKey, pair.rightKey]
    have agreement := checked_payload_comparison pair.pointerSize pair.capacity pair.params
      pair.reported pair.ordinary pair.packed pair.accepted pair.left pair.right
      pair.leftSize pair.rightSize pair.leftID pair.rightID
    dsimp only at agreement ⊢
    rw [agreement]

private def tiesWith (before : Frame → Frame → Bool) (frame : Frame) : List Frame → List Frame
  | [] => [frame]
  | prev :: earlier =>
    if frame.time == prev.time && before frame prev then prev :: tiesWith before frame earlier
    else frame :: prev :: earlier

private def policyWith (before : Frame → Frame → Bool) (frame : Frame) : List Frame → List Frame
  | [] => [frame]
  | prev :: earlier =>
    if frame.time < prev.time then prev :: policyWith before frame earlier
    else tiesWith before frame (prev :: earlier)

private theorem policy_exact (frame : Frame) (pending : List Frame) :
    policyWith nativeTieBefore frame pending = nativePolicy false frame pending := by
  have ties (rest : List Frame) :
      tiesWith nativeTieBefore frame rest = nativeTies false frame rest := by
    induction rest with
    | nil => rfl
    | cons prev earlier ih => simp [tiesWith, nativeTies, blocked, ih]
  induction pending with
  | nil => rfl
  | cons prev earlier ih =>
    simp [policyWith, nativePolicy, blocked, ih, ties]

def insert (select : (a b : Frame) → Option (PairLayout a b))
    (frame : Frame) (pending : Pending) : Pending :=
  ⟨policyWith (tie select) frame pending.val, by
    have ht : tie select = nativeTieBefore := funext fun a => funext (tie_exact select a)
    rw [ht, policy_exact]
    exact pending_insertion_preserves_time_order frame pending.val pending.property⟩

theorem insert_agrees (select : (a b : Frame) → Option (PairLayout a b)) :
    insert select = insertNative := by
  funext frame pending
  apply Subtype.ext
  change policyWith (tie select) frame pending.val = nativePolicy false frame pending.val
  rw [show tie select = nativeTieBefore from funext fun a => funext (tie_exact select a), policy_exact]

/-- Replace the insertion step in the checked-send handler by comparison
    through the accepted AST layout certificates. -/
theorem handler_exact (select : (a b : Frame) → Option (PairLayout a b))
    (actions : List (CheckedAction lookup))
    (now maxTime priority : Int) (tag sender capacity : Nat) (state : State)
    (clock : AriaScalarSnapshot.fitsInt now) (maximum : AriaScalarSnapshot.fitsInt maxTime) :
    CheckedRun.execute AriaCheckedSendExpression.emitted checkedTimes nativeBytes (insert select)
      now maxTime priority tag sender capacity state actions =
    CheckedRun.execute AriaCheckedSendExpression.reference CheckedRun.referenceTimes referenceBytes
      insertReference now maxTime priority tag sender capacity state actions := by
  rw [insert_agrees]
  exact CheckedRun.handler_exact actions now maxTime priority tag sender capacity state clock maximum

#print axioms handler_exact

end AriaLayoutCheckedHandler

namespace AriaJavaLayoutLoop

open AriaTypedFttsLayout AriaFttsPayloadLayout

abbrev Limit : Nat := 2147483647

/-- The Java loop multiplies the positive extents in order, rejecting
    an intermediate result that Math.multiplyExact cannot represent. -/
def elements : List Nat → Nat → Option Nat
  | [], acc => some acc
  | d :: rest, acc =>
    if 0 < d ∧ acc * d ≤ Limit then elements rest (acc * d) else none

theorem elements_exact (shape : List Nat) (acc result : Nat)
    (success : elements shape acc = some result) :
    shape.foldl (· * ·) acc = result := by
  induction shape generalizing acc with
  | nil => simpa [elements] using success
  | cons d rest ih =>
    simp only [elements] at success
    split at success
    · exact ih _ success
    · contradiction

def unit (pointerSize : Nat) : Kind → Nat
  | .bool | .byte => 1
  | .short => 2
  | .int | .float => 4
  | .double => 8
  | .reference => pointerSize

structure Export where
  placements : List Placement
  ordinary : Nat
  packed : Nat
  deriving DecidableEq

def prepend (placement : Placement) (result : Export) : Export :=
  { result with placements := placement :: result.placements }

/-- Model exportLayout's checked arithmetic over its typed AST projection. -/
def loop (pointerSize : Nat) : List Parameter → Nat → Nat → Option Export
  | [], bytes, bits => some ⟨[], bytes, bits⟩
  | p :: rest, bytes, bits => do
    let count ← elements p.shape 1
    let size := unit pointerSize p.kind * count
    if size > Limit then none
    else if p.kind = .bool then
      if bits + size > Limit then none
      else (loop pointerSize rest bytes (bits + size)).map (prepend ⟨bits, size⟩)
    else
      if bytes + size > Limit then none
      else (loop pointerSize rest (bytes + size) bits).map (prepend ⟨bytes, size⟩)

def reference (pointerSize : Nat) (params : List Parameter) (bytes bits : Nat) : Export :=
  ⟨placements pointerSize params bytes bits,
   bytes + ordinaryWidth pointerSize (params.map storage),
   bits + boolBits (params.map storage)⟩

theorem loop_exact (pointerSize : Nat) (params : List Parameter) (bytes bits : Nat)
    (result : Export) (success : loop pointerSize params bytes bits = some result) :
    result = reference pointerSize params bytes bits := by
  induction params generalizing bytes bits result with
  | nil =>
    simp only [loop, Option.some.injEq] at success
    subst result
    simp [reference, placements, ordinaryWidth, boolBits]
  | cons p rest ih =>
    cases h : elements p.shape 1 with
    | none => simp [loop, h] at success
    | some count =>
      have ec := elements_exact p.shape 1 count h
      obtain ⟨name, kind, shape⟩ := p
      cases kind <;> simp [loop, h, unit] at success
      all_goals
        obtain ⟨_, _, suffix, ran, eq⟩ := success
        subst result
        rw [ih _ _ _ ran]
        simp [prepend, reference, placements, ordinaryWidth, boolBits, storage, width, ec,
          Nat.add_assoc, Nat.mul_comm]

private theorem product_extends (shape : List Nat) (acc : Nat)
    (positive : ∀ d ∈ shape, 0 < d) : acc ≤ shape.foldl (· * ·) acc := by
  induction shape generalizing acc with
  | nil => exact Nat.le_refl _
  | cons d rest ih =>
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (positive d (by simp)))
      (ih _ (fun n mem => positive n (List.mem_cons_of_mem _ mem)))

theorem elements_complete (shape : List Nat) (acc : Nat)
    (positive : ∀ d ∈ shape, 0 < d) (fits : shape.foldl (· * ·) acc ≤ Limit) :
    elements shape acc = some (shape.foldl (· * ·) acc) := by
  induction shape generalizing acc with
  | nil => rfl
  | cons d rest ih =>
    have tailPositive : ∀ n ∈ rest, 0 < n :=
      fun n mem => positive n (List.mem_cons_of_mem _ mem)
    have bound : acc * d ≤ Limit :=
      Nat.le_trans (product_extends rest _ tailPositive) fits
    simp [elements, positive d (by simp), bound, ih _ tailPositive fits]

/-- Positive dimensions and representable totals suffice for every checked
    multiply and add in the Java loop, regardless of parameter order. -/
theorem loop_complete (pointerSize : Nat) (params : List Parameter) (bytes bits : Nat)
    (ptr : 0 < pointerSize)
    (positive : ∀ param ∈ params, ∀ d ∈ param.shape, 0 < d)
    (byteRoom : bytes + ordinaryWidth pointerSize (params.map storage) ≤ Limit)
    (bitRoom : bits + boolBits (params.map storage) ≤ Limit) :
    loop pointerSize params bytes bits = some (reference pointerSize params bytes bits) := by
  induction params generalizing bytes bits with
  | nil => simp [loop, reference, placements, ordinaryWidth, boolBits]
  | cons p rest ih =>
    let n := p.shape.foldl (· * ·) 1
    let size := unit pointerSize p.kind * n
    have suffixPositive : ∀ param ∈ rest, ∀ d ∈ param.shape, 0 < d :=
      fun param mem => positive param (List.mem_cons_of_mem _ mem)
    have unitPositive : 0 < unit pointerSize p.kind := by cases p.kind <;> simp [unit, ptr]
    have byteSum : ordinaryWidth pointerSize ((p :: rest).map storage) =
        (if p.kind = .bool then 0 else size) + ordinaryWidth pointerSize (rest.map storage) := by
      cases hk : p.kind <;> simp [hk, ordinaryWidth, storage, width, size, n, unit, Nat.mul_comm]
    have bitSum : boolBits ((p :: rest).map storage) =
        (if p.kind = .bool then size else 0) + boolBits (rest.map storage) := by
      cases hk : p.kind <;> simp [hk, boolBits, storage, size, n, unit]
    rw [byteSum] at byteRoom
    rw [bitSum] at bitRoom
    have sizeBound : size ≤ Limit := by
      by_cases h : p.kind = .bool
      · simp [h] at bitRoom; omega
      · simp [h] at byteRoom; omega
    have ec : elements p.shape 1 = some n :=
      elements_complete _ _ (positive p (by simp))
        (Nat.le_trans (Nat.le_mul_of_pos_left n unitPositive) sizeBound)
    by_cases h : p.kind = .bool
    · simp only [h, if_true, Nat.zero_add] at byteRoom bitRoom
      have ran := ih bytes (bits + size) suffixPositive byteRoom (by omega)
      have step : ¬ bits + size > Limit := by omega
      have offsets : placements pointerSize (p :: rest) bytes bits =
          ⟨bits, size⟩ :: placements pointerSize rest bytes (bits + size) := by
        simp [placements, storage, h, size, n, unit]
      have result : prepend ⟨bits, size⟩ (reference pointerSize rest bytes (bits + size)) =
          reference pointerSize (p :: rest) bytes bits := by
        unfold prepend reference
        rw [offsets, byteSum, bitSum]
        simp [h, Nat.add_assoc]
      simp only [loop, ec, Option.bind_some]
      change (if size > Limit then none else if p.kind = .bool then
        if bits + size > Limit then none else
          (loop pointerSize rest bytes (bits + size)).map (prepend ⟨bits, size⟩)
        else _) = _
      rw [if_neg (Nat.not_lt.mpr sizeBound), if_pos h, if_neg step, ran]
      exact congrArg some result
    · simp only [h, if_false, Nat.zero_add] at byteRoom bitRoom
      have ran := ih (bytes + size) bits suffixPositive (by omega) bitRoom
      have step : ¬ bytes + size > Limit := by omega
      have offsets : placements pointerSize (p :: rest) bytes bits =
          ⟨bytes, size⟩ :: placements pointerSize rest (bytes + size) bits := by
        cases hk : p.kind <;> simp_all [placements, storage, width, size, n, unit, Nat.mul_comm]
      have result : prepend ⟨bytes, size⟩ (reference pointerSize rest (bytes + size) bits) =
          reference pointerSize (p :: rest) bytes bits := by
        unfold prepend reference
        rw [offsets, byteSum, bitSum]
        simp [h, Nat.add_assoc]
      simp only [loop, ec, Option.bind_some]
      change (if size > Limit then none else if p.kind = .bool then _ else
        if bytes + size > Limit then none else
          (loop pointerSize rest (bytes + size) bits).map (prepend ⟨bytes, size⟩)) = _
      rw [if_neg (Nat.not_lt.mpr sizeBound), if_neg h, if_neg step, ran]
      exact congrArg some result

/-- Successful extraction supplies the acceptance premise of the layout
    comparison, as soon as the actual receiver buffer is large enough. -/
theorem successful_export_checked (pointerSize capacity : Nat) (params : List Parameter)
    (result : Export) (success : loop pointerSize params 0 0 = some result)
    (room : result.ordinary + (result.packed + 7) / 8 ≤ capacity) :
    check pointerSize capacity params result.placements result.ordinary result.packed = true := by
  rw [loop_exact pointerSize params 0 0 result success] at room ⊢
  simp_all [check, reference]

open AriaNativeFttsInsertion AriaLayoutCheckedHandler

/-- A successful layout export constructs the certificate consumed by the
    handler theorem. The runtime still supplies the two payloads and IDs. -/
def comparisonCertificate
    (a b : Frame) (pointerSize capacity : Nat) (params : List Parameter)
    (result : Export) (success : loop pointerSize params 0 0 = some result)
    (room : result.ordinary + (result.packed + 7) / 8 ≤ capacity)
    (left right : List UInt8) (leftSize : left.length = capacity) (rightSize : right.length = capacity)
    (leftID rightID : Nat → Option UInt32)
    (leftKey : a.bytes = (comparisonChunks (scan pointerSize capacity (params.map storage) 0 0)
      left right leftID rightID).flatMap Prod.fst)
    (rightKey : b.bytes = (comparisonChunks (scan pointerSize capacity (params.map storage) 0 0)
      left right leftID rightID).flatMap Prod.snd) : PairLayout a b :=
  ⟨pointerSize, capacity, params, result.placements, result.ordinary, result.packed,
    successful_export_checked _ _ _ _ success room, left, right, leftSize, rightSize,
    leftID, rightID, leftKey, rightKey⟩

#print axioms loop_exact
#print axioms loop_complete
#print axioms successful_export_checked

end AriaJavaLayoutLoop

namespace AriaExecutableLayout

open Lean AriaTypedFttsLayout AriaJavaLayoutLoop AriaFttsPayloadLayout

def decodeKind : String → Except String Kind
  | "boolean" => .ok .bool
  | "byte" => .ok .byte
  | "short" => .ok .short
  | "int" => .ok .int
  | "float" => .ok .float
  | "double" => .ok .double
  | "reference" => .ok .reference
  | _ => .error "unsupported AST parameter type"

structure AstFormal where
  parameter : Parameter
  baseName : String
  deriving DecidableEq

def decodeParameter (row : Json) : Except String AstFormal := do
  let name ← row.getObjValAs? String "name"
  let kindName ← row.getObjValAs? String "kind"
  let kind ← decodeKind kindName
  let baseName ← row.getObjValAs? String "base"
  if kind != .reference && baseName != kindName then
    throw "AST primitive and layout kinds disagree"
  let shape ← row.getObjValAs? (List Nat) "shape"
  pure ⟨⟨name, kind, shape⟩, baseName⟩

def decodeSignature (text : String) : Except String (List AstFormal) := do
  let root ← Json.parse text
  let rows ← (← root.getObjVal? "fields").getArr?
  rows.toList.mapM decodeParameter

private def sourceKind (source base : String) : Option Kind :=
  match decodeKind base with
  | .ok .reference | .error _ =>
    if AriaSendSourceAudit.declaresReferenceType source base then some .reference else none
  | .ok kind => some kind

private def identifier (name : String) : Bool :=
  match name.toList with
  | [] => false
  | head :: rest =>
    (head.isAlpha || head == '_') &&
      rest.all (fun c => c.isAlphanum || c == '_')

private def parseShape : List String → Option (List Nat × String)
  | "[" :: size :: "]" :: tail => do
    let extent ← size.toNat?
    if extent == 0 then none else
      let (shape, name) ← parseShape tail
      some (extent :: shape, name)
  | [name] => if identifier name then some ([], name) else none
  | _ => none

private def parseFormal (source : String) : List String → Option AstFormal
  | base :: tail => do
    let kind ← sourceKind source base
    let (shape, name) ← parseShape tail
    some ⟨⟨name, kind, shape⟩, base⟩
  | [] => none

private def commaGroups : List String → List String → List (List String)
  | [], current => [current.reverse]
  | "," :: tail, current => current.reverse :: commaGroups tail []
  | token :: tail, current => commaGroups tail (token :: current)

def signatureRows (tokens : List String) : List (List String) :=
  if tokens.isEmpty then [] else commaGroups tokens []

/-- Independently parse the source signature. Classifying a reference
    requires a reactive class or interface declared in the model. -/
def sourceFormals (source actor handler : String) : Option (List AstFormal) := do
  let tokens ← AriaSendSourceAudit.handlerSignature source actor handler
  (signatureRows tokens).mapM (parseFormal source)

/-- The reference relation records the lexical extent and the value it
    denotes, so accepted spelling need not be a canonical decimal string. -/
inductive ShapeSyntax (name : String) : List String → List Nat → Prop where
  | scalar : identifier name = true → ShapeSyntax name [name] []
  | array : size.toNat? = some extent → 0 < extent →
      ShapeSyntax name tail shape → ShapeSyntax name ("[" :: size :: "]" :: tail) (extent :: shape)

inductive FormalSyntax (source : String) : List String → AstFormal → Prop where
  | declaration : sourceKind source base = some kind → ShapeSyntax name tail shape →
      FormalSyntax source (base :: tail) ⟨⟨name, kind, shape⟩, base⟩

private theorem parse_shape_complete (derivation : ShapeSyntax name tokens shape) :
    parseShape tokens = some (shape, name) := by
  induction derivation with
  | scalar nameOK => simp [parseShape, nameOK]
  | array number positive _ ih =>
    simp [parseShape, number, Nat.ne_of_gt positive, ih]

theorem parse_formal_complete (derivation : FormalSyntax source tokens formal) :
    parseFormal source tokens = some formal := by
  cases derivation with
  | declaration kind shape => simp [parseFormal, kind, parse_shape_complete shape]

inductive LayoutRows (source : String) : List (List String) → List AstFormal → Prop where
  | nil : LayoutRows source [] []
  | cons : FormalSyntax source row formal → LayoutRows source rows formals →
      LayoutRows source (row :: rows) (formal :: formals)

theorem parse_rows_complete
    (matched : LayoutRows source rows formals) :
    rows.mapM (parseFormal source) = some formals := by
  induction matched with
  | nil => rfl
  | cons head _ ih => simp [parse_formal_complete head, ih]

/-- Every supported AST projection that faithfully describes all source
    rows is admitted, for arbitrary field shapes and signature length. -/
theorem faithful_signature_accepted (source actor handler : String)
    (tokens : List String) (formals : List AstFormal)
    (signature : AriaSendSourceAudit.handlerSignature source actor handler = some tokens)
    (faithful : LayoutRows source (signatureRows tokens) formals) :
    sourceFormals source actor handler = some formals := by
  simp [sourceFormals, signature, parse_rows_complete faithful]

def checkSourceSignature (source actor handler : String) (formals : List AstFormal) : Bool :=
  decide (sourceFormals source actor handler = some formals)

theorem signature_checked_exact (source actor handler : String) (formals : List AstFormal) :
    checkSourceSignature source actor handler formals = true ↔
      sourceFormals source actor handler = some formals := by
  simp [checkSourceSignature]

/-- Admission is functional for every ordered AST projection: there is no
    alternative accepted sequence of names, kinds, or dimensions. -/
theorem accepted_signature_unique (source actor handler : String) (a b : List AstFormal)
    (acceptedA : checkSourceSignature source actor handler a = true)
    (acceptedB : checkSourceSignature source actor handler b = true) : a = b := by
  have ha := (signature_checked_exact _ _ _ _).mp acceptedA
  have hb := (signature_checked_exact _ _ _ _).mp acceptedB
  exact Option.some.inj (ha.symm.trans hb)

structure Verified (pointerSize capacity : Nat) (params : List Parameter) where
  result : Export
  ran : loop pointerSize params 0 0 = some result
  fits : result.ordinary + (result.packed + 7) / 8 ≤ capacity

def compute (pointerSize capacity : Nat) (params : List Parameter) :
    Option (Verified pointerSize capacity params) :=
  match ran : loop pointerSize params 0 0 with
  | none => none
  | some result =>
    if fits : result.ordinary + (result.packed + 7) / 8 ≤ capacity then
      some ⟨result, ran, fits⟩
    else none

/-- The arithmetic used by the executable verifier is the same function
    whose correctness and completeness were proved, including the buffer check. -/
theorem compute_complete (pointerSize capacity : Nat) (params : List Parameter)
    (pointer : 0 < pointerSize)
    (positive : ∀ param ∈ params, ∀ d ∈ param.shape, 0 < d)
    (byteRoom : ordinaryWidth pointerSize (params.map storage) ≤ Limit)
    (bitRoom : boolBits (params.map storage) ≤ Limit)
    (bufferRoom : ordinaryWidth pointerSize (params.map storage) +
      (boolBits (params.map storage) + 7) / 8 ≤ capacity) :
    (compute pointerSize capacity params).isSome = true := by
  have ran := loop_complete pointerSize params 0 0 pointer positive
    (by simpa using byteRoom) (by simpa using bitRoom)
  unfold compute
  split
  · simp_all
  · rename_i result success
    rw [ran, Option.some.injEq] at success
    subst result
    simpa [reference] using bufferRoom

structure AuditedLayout (source actor handler : String) (pointerSize capacity : Nat)
    (formals : List AstFormal) where
  signature : checkSourceSignature source actor handler formals = true
  layout : Verified pointerSize capacity (formals.map AstFormal.parameter)

/-- This is the executable source validation and layout computation path;
    only the typed projection is provided by Java. -/
def computeFromSource (source actor handler : String) (pointerSize capacity : Nat)
    (formals : List AstFormal) : Option (AuditedLayout source actor handler pointerSize capacity formals) :=
  if verified : checkSourceSignature source actor handler formals = true then
    (compute pointerSize capacity (formals.map AstFormal.parameter)).map
      (fun result => ⟨verified, result⟩)
  else none

theorem compute_source_complete (source actor handler : String) (pointerSize capacity : Nat)
    (formals : List AstFormal)
    (signature : checkSourceSignature source actor handler formals = true)
    (pointer : 0 < pointerSize)
    (positive : ∀ param ∈ formals.map AstFormal.parameter, ∀ d ∈ param.shape, 0 < d)
    (byteRoom : ordinaryWidth pointerSize ((formals.map AstFormal.parameter).map storage) ≤ Limit)
    (bitRoom : boolBits ((formals.map AstFormal.parameter).map storage) ≤ Limit)
    (bufferRoom : ordinaryWidth pointerSize ((formals.map AstFormal.parameter).map storage) +
      (boolBits ((formals.map AstFormal.parameter).map storage) + 7) / 8 ≤ capacity) :
    (computeFromSource source actor handler pointerSize capacity formals).isSome = true := by
  have ran := compute_complete pointerSize capacity _ pointer positive byteRoom bitRoom bufferRoom
  simp [computeFromSource, signature, ran]

theorem faithful_signature_certifies (source actor handler : String)
    (tokens : List String) (pointerSize capacity : Nat) (formals : List AstFormal)
    (parsed : AriaSendSourceAudit.handlerSignature source actor handler = some tokens)
    (faithful : LayoutRows source (signatureRows tokens) formals)
    (pointer : 0 < pointerSize)
    (positive : ∀ param ∈ formals.map AstFormal.parameter, ∀ d ∈ param.shape, 0 < d)
    (byteRoom : ordinaryWidth pointerSize ((formals.map AstFormal.parameter).map storage) ≤ Limit)
    (bitRoom : boolBits ((formals.map AstFormal.parameter).map storage) ≤ Limit)
    (bufferRoom : ordinaryWidth pointerSize ((formals.map AstFormal.parameter).map storage) +
      (boolBits ((formals.map AstFormal.parameter).map storage) + 7) / 8 ≤ capacity) :
    (computeFromSource source actor handler pointerSize capacity formals).isSome = true := by
  apply compute_source_complete _ _ _ _ _ _
    ((signature_checked_exact _ _ _ _).mpr (faithful_signature_accepted _ _ _ _ _ parsed faithful))
    pointer positive byteRoom bitRoom bufferRoom

theorem AuditedLayout.ast_matches_source
    (cert : AuditedLayout source actor handler pointerSize capacity formals) :
    sourceFormals source actor handler = some formals :=
  (signature_checked_exact _ _ _ _).mp cert.signature

def Verified.accepted (cert : Verified pointerSize capacity params) :
    check pointerSize capacity params cert.result.placements cert.result.ordinary cert.result.packed = true :=
  successful_export_checked _ _ _ _ cert.ran cert.fits

def Verified.encode (cert : Verified pointerSize capacity params) : Json :=
  Json.mkObj [
    ("placements", toJson (cert.result.placements.map (fun p => [p.offset, p.width]))),
    ("ordinaryBytes", toJson cert.result.ordinary),
    ("packedBits", toJson cert.result.packed)]

abbrev WireCertificate (source actor handler : String) (pointerSize capacity : Nat) :=
  Σ formals : List AstFormal, AuditedLayout source actor handler pointerSize capacity formals

/-- The CLI checks actual input bytes. A JSON projection cannot supply
    proof fields or choose its own offsets. -/
def verifyWire (source actor handler wire : String) (pointerSize capacity : Nat) :
    Except String (WireCertificate source actor handler pointerSize capacity) :=
  match decodeSignature wire with
  | .error reason => .error reason
  | .ok formals =>
    match computeFromSource source actor handler pointerSize capacity formals with
    | none => .error "AST signature or payload capacity disagrees with source"
    | some cert => .ok ⟨formals, cert⟩

theorem verify_wire_exact (source actor handler wire : String) (pointerSize capacity : Nat)
    (cert : WireCertificate source actor handler pointerSize capacity)
    (accepted : verifyWire source actor handler wire pointerSize capacity = .ok cert) :
    decodeSignature wire = .ok cert.1 ∧ sourceFormals source actor handler = some cert.1 := by
  refine ⟨?_, cert.2.ast_matches_source⟩
  cases decoded : decodeSignature wire with
  | error message => simp [verifyWire, decoded] at accepted
  | ok formals =>
    cases result : computeFromSource source actor handler pointerSize capacity formals with
    | none => simp [verifyWire, decoded, result] at accepted
    | some audit =>
      have same : (⟨formals, audit⟩ : WireCertificate source actor handler pointerSize capacity) = cert := by
        simpa [verifyWire, decoded, result] using accepted
      rw [← same]

theorem verify_wire_complete (source actor handler wire : String) (pointerSize capacity : Nat)
    (formals : List AstFormal)
    (decoded : decodeSignature wire = .ok formals)
    (available : (computeFromSource source actor handler pointerSize capacity formals).isSome = true) :
    ∃ cert, verifyWire source actor handler wire pointerSize capacity = .ok cert := by
  cases h : computeFromSource source actor handler pointerSize capacity formals with
  | none => simp [h] at available
  | some audit => exact ⟨⟨formals, audit⟩, by simp [verifyWire, decoded, h]⟩

#print axioms verify_wire_exact

open AriaNativeFttsInsertion AriaCertifiedFttsHandler AriaFttsTimingCertificate

/-- A comparison can only use an audited signature together with the
    runtime payloads that realize its normalized frame keys. -/
structure SourcePair (a b : Frame) where
  source : String
  actor : String
  handler : String
  pointerSize : Nat
  capacity : Nat
  wire : String
  checked : WireCertificate source actor handler pointerSize capacity
  verified : verifyWire source actor handler wire pointerSize capacity = .ok checked
  left : List UInt8
  right : List UInt8
  leftSize : left.length = capacity
  rightSize : right.length = capacity
  leftID : Nat → Option UInt32
  rightID : Nat → Option UInt32
  leftKey : a.bytes = (comparisonChunks
    (scan pointerSize capacity ((checked.1.map AstFormal.parameter).map storage) 0 0)
    left right leftID rightID).flatMap Prod.fst
  rightKey : b.bytes = (comparisonChunks
    (scan pointerSize capacity ((checked.1.map AstFormal.parameter).map storage) 0 0)
    left right leftID rightID).flatMap Prod.snd

def SourcePair.certificate {a b : Frame} (pair : SourcePair a b) :
    AriaLayoutCheckedHandler.PairLayout a b :=
  comparisonCertificate a b pair.pointerSize pair.capacity _ pair.checked.2.layout.result
    pair.checked.2.layout.ran pair.checked.2.layout.fits pair.left pair.right pair.leftSize
    pair.rightSize pair.leftID pair.rightID pair.leftKey pair.rightKey

theorem SourcePair.certificate_matches_input {a b : Frame} (pair : SourcePair a b) :
    decodeSignature pair.wire = .ok pair.checked.1 ∧
    sourceFormals pair.source pair.actor pair.handler = some pair.checked.1 :=
  verify_wire_exact _ _ _ _ _ _ _ pair.verified

theorem source_layout_handler_exact (select : (a b : Frame) → Option (SourcePair a b))
    (actions : List (CheckedAction lookup))
    (now maxTime priority : Int) (tag sender capacity : Nat) (state : State)
    (clock : AriaScalarSnapshot.fitsInt now) (maximum : AriaScalarSnapshot.fitsInt maxTime) :
    CheckedRun.execute AriaCheckedSendExpression.emitted checkedTimes nativeBytes
      (AriaLayoutCheckedHandler.insert (fun a b => (select a b).map SourcePair.certificate))
      now maxTime priority tag sender capacity state actions =
    CheckedRun.execute AriaCheckedSendExpression.reference CheckedRun.referenceTimes referenceBytes
      insertReference now maxTime priority tag sender capacity state actions :=
  AriaLayoutCheckedHandler.handler_exact _ actions now maxTime priority tag sender capacity state clock maximum

#print axioms source_layout_handler_exact
#print axioms accepted_signature_unique
#print axioms compute_complete
#print axioms compute_source_complete
#print axioms faithful_signature_certifies

end AriaExecutableLayout
