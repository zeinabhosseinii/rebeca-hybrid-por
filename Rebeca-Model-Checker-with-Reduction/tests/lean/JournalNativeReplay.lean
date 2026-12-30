import JournalNativeAttempts
namespace AriaNativeReplay
open AriaTimedJournalProof AriaJournalJavaArraySend AriaFinitePor AriaFaultAuditCertificate
open AriaOnlineCommitCertificate AriaJournalReadyFrames AriaNativeAttempts

structure Trace where
  widths : Nat → Nat → List Nat
  started : List (String × String × String) := []
  ids : List (String × Nat) := []
  slots : List ((String × String × String) × Nat) := []
  actors : List (String × String) := []
  rows : List Row := []
  frames : List (Nat × Frame) := []
  bindings : List (List Nat) := []
  sources : List String := []

def failure : String → Option Nat
  | "assertion" => some (fault .assertion)
  | "queueOverflow" => some (fault .queueOverflow)
  | "numericOverflow" => some (fault .numericOverflow)
  | "zeroDivisor" => some (fault .zeroDivisor)
  | "invalidShift" => some (fault .invalidShift)
  | "clockOverflow" => some (fault .clockOverflow)
  | "deadlineMissed" => some (fault .deadlineMissed)
  | "deadlock" => some (fault .deadlock)
  | "arrayBounds" => some (fault .arrayBounds)
  | _ => none

def Trace.ordinal (t : Trace) (s a k : String) (act : Nat) :=
  let prior := t.slots.reverse.takeWhile fun entry => entry.1 != (s,a,k)
  (prior.filter fun entry => entry.1.1 == s && entry.2 == act).length

def Trace.names (t : Trace) : Names where
  state := fun s => (t.ids.lookup s).map live
  action := fun s a k => t.slots.lookup (s,a,k)
  actor := fun a => t.actors.lookup a
  failure := failure
  width := fun s a k => do
    let id ← t.ids.lookup s
    let act ← t.slots.lookup (s,a,k)
    (t.widths id act)[t.ordinal s a k act]?

def bindId (t : Trace) (key : String) (id : Nat) : Option Trace := do
  match t.ids.lookup key with
  | some old => guard (old == id); return t
  | none =>
    guard (!t.ids.any (fun p => p.2 == id))
    return {t with ids := (key,id) :: t.ids}

def enter (t : Trace) (s : String) : Option Trace := do
  let t ← if t.ids.isEmpty then bindId t s 0 else some t
  guard ((t.ids.lookup s).isSome && !t.sources.contains s)
  return {t with sources := s :: t.sources}

def hex (bytes : List UInt8) : String :=
  if bytes.isEmpty then "-" else
    String.mk (bytes.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

def frame (ready : Nat → List Frame) (t : Trace) (s a k : String) (data : List String) :
    Option Trace := do
  let id ← t.ids.lookup s
  let fs := (ready id).filter fun f => toString f.slot.actor == a
  let idx := (t.slots.filter fun p => p.1.1 == s && p.1.2.1 == a).length
  let f ← fs[idx]?
  guard (data == [toString f.slot.message,toString f.sender,toString f.slot.clock,
    toString f.slot.deadline,hex f.payload] && (t.slots.lookup (s,a,k)).isNone)
  return {t with slots := ((s,a,k),f.slot.label)::t.slots, frames := (id,f)::t.frames}

/-- The flattened expansion concatenates the branches of each occurrence. -/
def branchIndex (widths : List Nat) (ordinal attempt : Nat) (more : Bool) : Option Nat := do
  let width ← widths[ordinal]?
  if attempt < width ∧ more = decide (attempt + 1 < width) then
    some ((widths.take ordinal).sum + attempt)
  else none

theorem branchIndex_exact :
    branchIndex widths ordinal attempt more = some idx ↔
    ∃ width, widths[ordinal]? = some width ∧ attempt < width ∧
      more = decide (attempt + 1 < width) ∧ (widths.take ordinal).sum + attempt = idx := by
  cases h : widths[ordinal]? <;> simp [branchIndex,h,and_assoc]

theorem branchIndex_lookup {α : Type} {block : List α} (blocks : List (List α)) (atSlot : blocks[ordinal]? = some block)
    (ok : branchIndex (blocks.map List.length) ordinal attempt more = some idx) :
    blocks.flatten[idx]? = block[attempt]? := by
  obtain ⟨width,hw,lt,_,rfl⟩ := branchIndex_exact.mp ok
  simp [List.getElem?_map,atSlot] at hw
  subst width
  clear ok
  induction blocks generalizing ordinal with
  | nil => simp at atSlot
  | cons x xs ih =>
    cases ordinal with
    | zero => simp at atSlot; subst block; simp_all [List.getElem?_append]
    | succ n =>
      simp only [List.getElem?_cons_succ] at atSlot
      simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih atSlot

/-- Every legal occurrence and attempt has an accepted index, including
    faults and repeated outcomes. This direction does not assume acceptance. -/
theorem branchIndex_complete {α : Type} {block : List α} (blocks : List (List α))
    (atSlot : blocks[ordinal]? = some block) (inRange : attempt < block.length) :
    ∃ idx, branchIndex (blocks.map List.length) ordinal attempt
        (decide (attempt + 1 < block.length)) = some idx ∧
      blocks.flatten[idx]? = some block[attempt] := by
  let idx := ((blocks.map List.length).take ordinal).sum + attempt
  have ok : branchIndex (blocks.map List.length) ordinal attempt
      (decide (attempt + 1 < block.length)) = some idx :=
    branchIndex_exact.mpr ⟨block.length, by simp [List.getElem?_map, atSlot],
      inRange, rfl, rfl⟩
  exact ⟨idx, ok, (branchIndex_lookup blocks atSlot ok).trans (List.getElem?_eq_getElem inRange)⟩

#print axioms branchIndex_complete

def advance (ready : Nat → List Frame) (full : List Edge) (t : Trace) (s a k : String) (i : Nat)
    (more : Bool) (kind dst : String) : Option Trace := do
  let src ← t.names.state s
  let act ← t.names.action s a k
  let outcomes := full.filter fun e => e.1 == src && e.2.1 == act
  let id ← t.ids.lookup s
  let count := ((ready id).filter fun f => f.slot.label == act).length
  let ordinal := t.ordinal s a k act
  let sizes := t.widths id act
  guard (sizes.length == count && sizes.sum == outcomes.length)
  let idx ← branchIndex sizes ordinal i more
  guard (i != 0 || !t.started.contains (s,a,k))
  let t := if i == 0 then {t with started := (s,a,k) :: t.started} else t
  let edge ← outcomes[idx]?
  let target := edge.2.2
  if kind == "fault" then
    guard (failure dst == some target)
    return t
  guard (kind == "advance" && target % 2 == 0)
  bindId t dst (target / 2)

def recordCommit (ready : Nat → List Frame) (full : List Edge) (t : Trace) (s name ks : String)
    (targets : List String) : Option Trace := do
  let src ← t.names.state s
  guard (!t.rows.any (fun r => r.source == src))
  let owner ← t.actors.lookup name
  let groups ← commitGroups t.names s owner ks targets
  let mut next := t
  let mut chosen := []
  let mut destinations := []
  for (k,ds) in groups do
    let act ← t.names.action s owner k
    chosen := act :: chosen
    for (d,i) in ds.zipIdx do
      next ← advance ready full next s owner k i (i + 1 < ds.length) "advance" d
      destinations := (← next.names.state d) :: destinations
  return {next with rows := t.rows ++ [⟨src,chosen.reverse,destinations.reverse⟩]}

def scan (online : Bool) (ready : Nat → List Frame) (full : List Edge)
    (t : Trace) (line : String) : Option Trace := do
  match line.splitOn " " with
  | "FTTS_ACTOR_BINDINGS" :: id :: vals =>
    guard (id == toString t.bindings.length)
    return {t with bindings := t.bindings ++ [← vals.mapM String.toNat?]}
  | ["FTTS_AUDIT","INITIAL_FAULT","1_0",_] =>
    if online then enter t "1_0" else some t
  | ["POR_STATE",key] =>
    guard (online && key.startsWith "state=")
    enter t (key.drop 6 ++ "_0")
  | ["FTTS_AUDIT","ROW",s] => if online then some t else enter t s
  | "POR_READY_FRAME" :: s :: a :: k :: data =>
    guard online
    frame ready t s a k data
  | "FTTS_AUDIT" :: "FRAME" :: s :: a :: k :: data =>
    if online then some t else frame ready t s a k data
  | ["FTTS_AUDIT","ATTEMPT",s,a,k,i,m,kind,d] =>
    advance ready full t s a k (← i.toNat?) (m == "1") kind d
  | "POR_COMMIT" :: s :: name :: ks :: targets =>
    guard online
    recordCommit ready full t s name ks targets
  | _ => some t

private def readTrace (widths : Nat → Nat → List Nat) (online : Bool) (ready : Nat → List Frame) (full : List Edge)
    (text : String) : Option Trace := do
  let lines := text.splitOn "\n"
  let mut actors : List (String × String) := []
  for (x,y) in lines.zip lines.tail do
    match x.splitOn " ", y.splitOn " " with
    | ["POR_READY_SLOT",s,name,k], "POR_READY_FRAME" :: u :: a :: j :: _ =>
      guard (s == u && k == j && ((actors.lookup name).getD a == a))
      actors := (name,a)::actors
    | _,_ => pure ()
  lines.foldlM (scan online ready full) ({actors,widths} : Trace)

def Trace.emitted (t : Trace) (id : Nat) :=
  (t.frames.reverse.filter fun p => p.1 == id).map Prod.snd

def reconstruct (widths : Nat → Nat → List Nat) (online : Bool) (ready : Nat → List Frame)
    (full : List Edge) (text : String) : Option (Trace × List Edge) := do
  let t ← readTrace widths online ready full text
  guard (t.ids.length == t.sources.length)
  guard (t.ids.all fun entry => decide (t.emitted entry.2 = ready entry.2))
  return (t, ← decode t.names text)

theorem reconstructed (ok : reconstruct widths online ready full text = some (t,edges)) :
    decode t.names text = some edges ∧ t.ids.length = t.sources.length ∧
    ∀ entry ∈ t.ids, t.emitted entry.2 = ready entry.2 := by
  cases h : readTrace widths online ready full text with
  | none => simp [reconstruct,h] at ok
  | some r =>
    cases d : decode r.names text with
    | none => simp [reconstruct,h,d,guard] at ok
    | some es =>
      simp [reconstruct,h,d,guard] at ok
      split at ok
      · split at ok
        · simp at ok
          obtain ⟨rfl,rfl⟩ := ok
          simp_all
          assumption
        · contradiction
      · contradiction

#print axioms reconstructed

/-- Even a drained mailbox must have a native state ID. Equality of two
    empty frame lists by itself cannot distinguish a missing state. -/
def covers (states : List Nat) (base : Trace) : Bool :=
  states.all (fun id => (base.ids.map Prod.snd).contains id)

theorem covered_frames (ok : reconstruct widths online ready full text = some (base,edges))
    (allIds : covers states base = true) :
    checkFrames states ready base.emitted = true := by
  apply List.all_eq_true.mpr
  intro s hs
  have member := List.all_eq_true.mp allIds s hs
  simp only [List.contains_iff, List.mem_map] at member
  obtain ⟨entry,listed,rfl⟩ := member
  exact decide_eq_true ((reconstructed ok).2.2 entry listed).symm

#print axioms covered_frames

def seenOf (raw : List Edge) := (raw.flatMap fun e => [e.1,e.2.2]).eraseDups

def verify (ast exhaustive online : String) (fuel : Nat) (observe : Nat → Nat) :
    Option (List Edge × List Row) := do
  let (states,ready,reference) ← model ast fuel
  let full := edgesOf states reference
  let widths ← branchWidths ast fuel
  let (base,allEdges) ← reconstruct widths false ready full exhaustive
  if !(decide (allEdges.Perm full) && covers states base) then return ← (none : Option (List Edge × List Row))
  let (t,raw) ← reconstruct widths true ready full online
  let accepted ← auditLog t.names online ast base.bindings fuel states base.emitted full
    observe (seenOf raw) t.rows
  if accepted == raw then some (accepted,t.rows) else none

private theorem bindSome {α β : Type} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ z, x = some z ∧ f z = some y := by
  cases x <;> simp

theorem verify_sound (ok : verify ast exhaustive online fuel observe = some (raw,rows)) :
    ∃ states ready reference,
      model ast fuel = some (states,ready,reference) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step raw)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows, AriaJournalFaultAwareAudit.CommitValid (edgesOf states reference)
        raw observe (AriaJournalTranscriptProducer.proposal states (edgesOf states reference)
          raw (seenOf raw) rows).rank row) := by
  simp only [verify, bindSome] at ok
  obtain ⟨⟨states,ready,reference⟩,h,widths,_,⟨base,allEdges⟩,b,rest⟩ := ok
  try dsimp only at rest
  split at rest
  · simp at rest
  simp only [pure_bind, bindSome] at rest
  obtain ⟨⟨t,recorded⟩,o,result,a,last⟩ := rest
  try dsimp only at last
  split at last
  · rename_i eq
    have same := beq_iff_eq.mp eq
    subst recorded
    cases last
    obtain ⟨expected,ref,built,_,_,errors,valid⟩ := branchAudit_sound (log_exact.mp a).2
    rw [h] at built
    cases built
    exact ⟨states,ready,reference,h,errors,valid⟩
  · contradiction
/-- Each complete native row pays for one world expansion. The existing
    closure and full-edge tests still reject missing worlds. -/
def rowBudget (text : String) : Nat :=
  ((text.splitOn "\n").filter (fun line => line.startsWith "FTTS_AUDIT ROW ")).length

def replay (ast exhaustive online : String) (observe : Nat → Nat) :=
  verify ast exhaustive online (rowBudget exhaustive) observe

theorem replay_sound (ok : replay ast exhaustive online observe = some (raw,rows)) :
    ∃ states ready reference,
      model ast (rowBudget exhaustive) = some (states,ready,reference) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step raw)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows, AriaJournalFaultAwareAudit.CommitValid (edgesOf states reference)
        raw observe (AriaJournalTranscriptProducer.proposal states (edgesOf states reference)
          raw (seenOf raw) rows).rank row) :=
  verify_sound ok

/-- Transfer the error and commit result to the interpreter using the
    checked C++ primitive equations. The log still needs independent validation. -/
theorem cpp_replay_sound (ok : replay ast exhaustive online observe = some (raw,rows)) :
    ∃ states ready reference,
      @modelWith AriaJournalPrimitives.cpp ast (rowBudget exhaustive) = some (states,ready,reference) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step raw)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows, AriaJournalFaultAwareAudit.CommitValid (edgesOf states reference)
        raw observe (AriaJournalTranscriptProducer.proposal states (edgesOf states reference)
          raw (seenOf raw) rows).rank row) :=
  by
    obtain ⟨states,ready,reference,built,errors,commits⟩ := replay_sound ok
    exact ⟨states,ready,reference,(cpp_model_exact _ _).1.trans built,errors,commits⟩

#print axioms cpp_replay_sound
#print axioms replay_sound
#print axioms verify_sound
end AriaNativeReplay
