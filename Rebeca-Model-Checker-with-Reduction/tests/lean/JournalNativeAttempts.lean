import JournalJavaArraySend

namespace AriaNativeAttempts
open AriaJournalJavaArraySend AriaFinitePor AriaFaultAuditCertificate
open AriaOnlineCommitCertificate AriaJournalReadyFrames

structure Names where
  state : String → Option Nat
  action : String → String → String → Option Nat
  actor : String → Option String
  failure : String → Option Nat

structure Cursor where
  pending : Option (String × String × String × Nat) := none
  rev : List Edge := []
  complete : Bool := false

/-- Pair native slots and targets only when the correspondence is unambiguous. -/
def commitPairs (slots : String) (targets : List String) : Option (List (String × String)) := do
  guard (slots.endsWith ",")
  let ks := (slots.dropRight 1).splitOn ","
  guard (!targets.isEmpty && ks.length == targets.length && decide ks.Nodup &&
    ks.all (fun k => k.toNat?.isSome))
  return ks.zip targets

theorem commitPairs_exact (h : commitPairs slots targets = some pairs) :
    pairs.map Prod.fst = (slots.dropRight 1).splitOn "," ∧ pairs.map Prod.snd = targets := by
  unfold commitPairs at h
  simp only [guard] at h
  split at h
  · simp only [pure_bind] at h
    split at h
    · rename_i valid
      simp only [Bool.and_eq_true, beq_iff_eq] at valid
      simp at h
      subst pairs
      simp [List.map_fst_zip, List.map_snd_zip, valid.1.1.2]
    · contradiction
  · contradiction

def consume (n : Names) (c : Cursor) (line : String) : Option Cursor := do
  match line.splitOn " " with
  | ["FTTS_AUDIT","ATTEMPT",s,a,k,i,m,t,d] =>
    guard (!c.complete && (m == "0" || m == "1"))
    let idx ← i.toNat?
    guard (c.pending == if idx == 0 then none else some (s,a,k,idx))
    let dst ← match t with
      | "advance" => n.state d
      | "fault" => n.failure d
      | _ => none
    let edge := (← n.state s, ← n.action s a k, dst)
    return {c with rev := edge :: c.rev, pending := if m == "1" then some (s,a,k,idx+1) else none}
  | ["FTTS_AUDIT","QUIESCENT",s] =>
    guard (!c.complete && c.pending.isNone)
    return {c with rev := (← n.state s,0,fault .deadlock) :: c.rev}
  | "POR_COMMIT" :: s :: a :: slots :: targets =>
    guard (!c.complete && c.pending.isNone)
    let owner ← n.actor a
    let src ← n.state s
    let pairs ← commitPairs slots targets
    let edges ← pairs.mapM fun (k,d) => do
      return (src, ← n.action s owner k, ← n.state d)
    return {c with rev := edges.reverse ++ c.rev}
  | ["FTTS_AUDIT","COMPLETE"] =>
    guard (!c.complete && c.pending.isNone)
    return {c with complete := true}
  | "POR_COMMIT" :: _ | "FTTS_AUDIT" :: "ATTEMPT" :: _
  | "FTTS_AUDIT" :: "QUIESCENT" :: _ | "FTTS_AUDIT" :: "COMPLETE" :: _ => none
  | _ => some c

def decode (n : Names) (text : String) : Option (List Edge) := do
  let c ← (text.splitOn "\n").foldlM (consume n) ({} : Cursor)
  guard c.complete
  return c.rev.reverse

def auditLog (n : Names) (text exported : String) (bindings : List (List Nat)) (fuel : Nat)
    (states : List Nat) (emitted : Nat → List Frame) (full : List Edge)
    (observe : Nat → Nat) (seen : List Nat) (rows : List Row) : Option (List Edge) := do
  let raw ← decode n text
  if branchAudit exported bindings fuel states emitted full raw observe seen rows then some raw else none

theorem log_exact :
    auditLog n text exported bindings fuel states emitted full observe seen rows = some raw ↔
    decode n text = some raw ∧
    branchAudit exported bindings fuel states emitted full raw observe seen rows = true := by
  cases h : decode n text with
  | none => simp [auditLog,h]
  | some xs =>
    cases a : branchAudit exported bindings fuel states emitted full xs observe seen rows <;>
      by_cases e : xs = raw <;> simp_all [auditLog, guard]

theorem accept_replay
    (parsed : decode n text = some raw)
    (bound : expectedActorBindings exported = some bindings)
    (built : model exported fuel = some (states, expected, reference))
    (frames : checkFrames states expected emitted = true)
    (attempts : raw.Perm (requiredAttempts full seen rows))
    (policy : AriaJournalFaultAwareAudit.checkProposal 0 states reference full observe
      (AriaJournalTranscriptProducer.proposal states full raw seen rows) = true) :
    auditLog n text exported bindings fuel states emitted full observe seen rows = some raw := by
  apply log_exact.mpr
  refine ⟨parsed, branchAudit_exact.mpr ⟨List.perm_iff_count.mp attempts, strict_iff.mpr ?_⟩⟩
  refine ⟨?_, bound, expected, reference, built, frames, policy⟩
  simp [AriaJournalTranscriptProducer.completeFrontier]

#print axioms accept_replay
#print axioms log_exact
end AriaNativeAttempts
