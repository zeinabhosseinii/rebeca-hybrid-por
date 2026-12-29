import JournalNativeAttempts
namespace AriaNativeReplay
open AriaTimedJournalProof AriaJournalJavaArraySend AriaFinitePor AriaFaultAuditCertificate
open AriaOnlineCommitCertificate AriaJournalReadyFrames AriaNativeAttempts

structure Trace where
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

def Trace.names (t : Trace) : Names where
  state := fun s => (t.ids.lookup s).map live
  action := fun s a k => t.slots.lookup (s,a,k)
  actor := fun a => t.actors.lookup a
  failure := failure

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

/-- RegisterFrame reuses labels. Recover an occurrence by its slot in the
    ordered ready list, not by the label alone. Ambiguous branch partitions
    for repeated nondeterministic frames are rejected. -/
def outcomeIndex (multiplicity ordinal branches attempt : Nat) : Option Nat :=
  if multiplicity == 1 then some attempt
  else if branches == multiplicity && ordinal < multiplicity && attempt == 0 then
    some ordinal
  else none

theorem deterministic_index (lt : ordinal < count) :
    outcomeIndex count ordinal count 0 = some ordinal := by
  by_cases h : count = 1
  · have z : ordinal = 0 := by omega
    simp [outcomeIndex,h,z]
  · simp [outcomeIndex,h,lt]

def advance (ready : Nat → List Frame) (full : List Edge) (t : Trace) (s a k : String) (i : Nat)
    (kind dst : String) : Option Trace := do
  let src ← t.names.state s
  let act ← t.names.action s a k
  let outcomes := full.filter fun e => e.1 == src && e.2.1 == act
  let id ← t.ids.lookup s
  let count := ((ready id).filter fun f => f.slot.label == act).length
  let prior := t.slots.reverse.takeWhile fun entry => entry.1 != (s,a,k)
  let ordinal := (prior.filter fun entry => entry.1.1 == s && entry.2 == act).length
  let idx ← outcomeIndex count ordinal outcomes.length i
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
  let pairs ← commitPairs ks targets
  let mut next := t
  let mut chosen := []
  let mut destinations := []
  for (k,d) in pairs do
    let act ← t.names.action s owner k
    let id ← t.ids.lookup s
    guard ((full.filter fun e => e.1 == src && e.2.1 == act).length ==
      ((ready id).filter fun f => f.slot.label == act).length)
    next ← advance ready full next s owner k 0 "advance" d
    chosen := act :: chosen
    destinations := (← next.names.state d) :: destinations
  return {next with rows := t.rows ++ [⟨src,chosen.reverse,destinations.reverse⟩]}

def scan (online : Bool) (ready : Nat → List Frame) (full : List Edge)
    (t : Trace) (line : String) : Option Trace := do
  match line.splitOn " " with
  | "FTTS_ACTOR_BINDINGS" :: id :: vals =>
    guard (id == toString t.bindings.length)
    return {t with bindings := t.bindings ++ [← vals.mapM String.toNat?]}
  | ["POR_STATE",key] =>
    guard (online && key.startsWith "state=")
    enter t (key.drop 6 ++ "_0")
  | ["FTTS_AUDIT","ROW",s] => if online then some t else enter t s
  | "POR_READY_FRAME" :: s :: a :: k :: data =>
    guard online
    frame ready t s a k data
  | "FTTS_AUDIT" :: "FRAME" :: s :: a :: k :: data =>
    if online then some t else frame ready t s a k data
  | ["FTTS_AUDIT","ATTEMPT",s,a,k,i,_,kind,d] =>
    advance ready full t s a k (← i.toNat?) kind d
  | "POR_COMMIT" :: s :: name :: ks :: targets =>
    guard online
    recordCommit ready full t s name ks targets
  | _ => some t

def reconstruct (online : Bool) (ready : Nat → List Frame) (full : List Edge)
    (text : String) : Option (Trace × List Edge) := do
  let lines := text.splitOn "\n"
  let mut actors : List (String × String) := []
  for (x,y) in lines.zip lines.tail do
    match x.splitOn " ", y.splitOn " " with
    | ["POR_READY_SLOT",s,name,k], "POR_READY_FRAME" :: u :: a :: j :: _ =>
      guard (s == u && k == j && ((actors.lookup name).getD a == a))
      actors := (name,a)::actors
    | _,_ => pure ()
  let t ← lines.foldlM (scan online ready full) ({actors} : Trace)
  guard (t.ids.length == t.sources.length)
  for (_,id) in t.ids do
    guard (decide (((t.frames.reverse.filter fun p => p.1 == id).map Prod.snd) = ready id))
  return (t, ← decode t.names text)

def Trace.emitted (t : Trace) (id : Nat) :=
  (t.frames.reverse.filter fun p => p.1 == id).map Prod.snd

def seenOf (raw : List Edge) := (raw.flatMap fun e => [e.1,e.2.2]).eraseDups

def verify (ast exhaustive online : String) (fuel : Nat) (observe : Nat → Nat) :
    Option (List Edge × List Row) := do
  let (states,ready,reference) ← model ast fuel
  let full := edgesOf states reference
  let (base,allEdges) ← reconstruct false ready full exhaustive
  if !decide (allEdges.Perm full) then return ← (none : Option (List Edge × List Row))
  let (t,raw) ← reconstruct true ready full online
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
  obtain ⟨⟨states,ready,reference⟩,h,⟨base,allEdges⟩,b,rest⟩ := ok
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

#print axioms replay_sound
#print axioms verify_sound
end AriaNativeReplay
