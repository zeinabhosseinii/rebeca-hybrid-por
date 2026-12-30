import JournalJavaArraySend

namespace AriaNativeAttempts
open AriaJournalJavaArraySend AriaFinitePor AriaFaultAuditCertificate
open AriaOnlineCommitCertificate AriaJournalReadyFrames

structure Names where
  state : String → Option Nat
  action : String → String → String → Option Nat
  actor : String → Option String
  failure : String → Option Nat
  width : String → String → String → Option Nat := fun _ _ _ => some 1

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

/-- Loop order in the native publication code: slots outside, all successful
    trials for a slot inside. Do not infer the widths from target equality. -/
def unpack : List (String × Nat) → List String → Option (List (String × List String))
  | [], ds => if ds.isEmpty then some [] else none
  | (k,w) :: ks, ds => do
    guard (0 < w && w ≤ ds.length)
    let rest ← unpack ks (ds.drop w)
    return (k, ds.take w) :: rest

theorem unpack_published (groups : List (String × List String))
    (nonempty : ∀ g ∈ groups, g.2 ≠ []) :
    unpack (groups.map fun g => (g.1,g.2.length)) (groups.flatMap Prod.snd) = some groups := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨k,ds⟩ := g
    have pos : 0 < ds.length := List.length_pos_iff.mpr (nonempty (k,ds) (by simp))
    have rest := ih (fun g h => nonempty g (by simp [h]))
    simp [unpack, pos, List.take_left, List.drop_left, rest, guard]

/-- A trial that reaches a fault does not publish. For a committed trial,
    replay the two append loops over its nonempty successful branches.
    Target strings are the state IDs returned by native publication. -/
def appendTrials (out : List String) (group : String × List String) :=
  group.2.foldl (fun ds d => ds ++ [d]) out

theorem appendTrials_exact (groups : List (String × List String)) (out : List String) :
    groups.foldl appendTrials out = out ++ groups.flatMap Prod.snd := by
  have one (xs acc : List String) :
      xs.foldl (fun ds d => ds ++ [d]) acc = acc ++ xs := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => simp [ih]
  induction groups generalizing out with
  | nil => simp
  | cons g gs ih => simp [ih, appendTrials, one]

theorem publish_roundtrip (groups : List (String × List String))
    (nonempty : ∀ g ∈ groups, g.2 ≠ []) :
    unpack (groups.map fun g => (g.1,g.2.length)) (groups.foldl appendTrials []) =
      some groups := by
  rw [appendTrials_exact, List.nil_append]
  exact unpack_published groups nonempty

theorem unpack_exact (ok : unpack sizes ds = some groups) :
    groups.map (fun g => (g.1,g.2.length)) = sizes ∧
      groups.foldl appendTrials [] = ds := by
  rw [appendTrials_exact, List.nil_append]
  induction sizes generalizing ds groups with
  | nil =>
    cases ds <;> simp [unpack] at ok
    subst groups
    simp
  | cons g gs ih =>
    obtain ⟨k,w⟩ := g
    simp only [unpack, guard] at ok
    split at ok
    · rename_i h
      have le : w ≤ ds.length := by simp at h; exact h.2
      cases t : unpack gs (ds.drop w) with
      | none => simp [t] at ok
      | some rest =>
        simp [t] at ok
        subst groups
        obtain ⟨widths,targets⟩ := ih t
        simp [widths, targets, Nat.min_eq_left le, List.take_append_drop]
    · contradiction

#print axioms publish_roundtrip
#print axioms unpack_exact

def commitGroups (n : Names) (s owner slots : String) (targets : List String) := do
  guard (slots.endsWith ",")
  let ks := (slots.dropRight 1).splitOn ","
  guard (!ks.isEmpty && decide ks.Nodup && ks.all (fun k => k.toNat?.isSome))
  let sizes ← ks.mapM fun k => do return (k, ← n.width s owner k)
  unpack sizes targets

#print axioms unpack_published

private theorem read_sizes (n : Names) (s owner : String) (groups : List (String × List String))
    (width : ∀ g ∈ groups, n.width s owner g.1 = some g.2.length) :
    (groups.map Prod.fst).mapM (fun k => do return (k, ← n.width s owner k)) =
      some (groups.map fun g => (g.1,g.2.length)) := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    have tail := ih (fun x hx => width x (by simp [hx]))
    simp only [List.map_cons, List.mapM_cons, width g (by simp), tail]
    rfl

theorem commitGroups_complete (n : Names) (s owner slots : String)
    (groups : List (String × List String))
    (suffix : slots.endsWith "," = true)
    (names : (slots.dropRight 1).splitOn "," = groups.map Prod.fst)
    (present : groups ≠ []) (distinct : (groups.map Prod.fst).Nodup)
    (digits : (groups.map Prod.fst).all (fun k => k.toNat?.isSome) = true)
    (width : ∀ g ∈ groups, n.width s owner g.1 = some g.2.length)
    (nonempty : ∀ g ∈ groups, g.2 ≠ []) :
    commitGroups n s owner slots (groups.foldl appendTrials []) = some groups := by
  have ne : (groups.map Prod.fst).isEmpty = false := by cases groups <;> simp_all
  simp only [commitGroups, suffix, names, ne, distinct, digits, decide_true,
    Bool.not_false, Bool.and_self, guard, if_true, pure_bind]
  rw [read_sizes n s owner groups width]
  exact publish_roundtrip groups nonempty

#print axioms commitGroups_complete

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
    let groups ← commitGroups n s owner slots targets
    let pairs := groups.flatMap fun (k,ds) => ds.map (k,·)
    let edges ← pairs.mapM fun (k,d) => do
      return (src, ← n.action s owner k, ← n.state d)
    return {c with rev := edges.reverse ++ c.rev}
  | ["FTTS_AUDIT","COMPLETE"] =>
    guard (!c.complete && c.pending.isNone)
    return {c with complete := true}
  | "POR_COMMIT" :: _ | "FTTS_AUDIT" :: "ATTEMPT" :: _
  | "FTTS_AUDIT" :: "QUIESCENT" :: _ | "FTTS_AUDIT" :: "COMPLETE" :: _ => none
  | _ => some c

-- A constructor exception terminates initialization before any scheduler row.
-- Require exactly the native envelope, with no committed or trial actions.
def initialLines (text : String) :=
  ((text.splitOn "\n").filter fun line =>
    line.startsWith "FTTS_AUDIT" || line.startsWith "POR_").map (·.splitOn " ")

def initialReport (reason : String) := [
  ["FTTS_AUDIT","ROW","1_0"],
  ["FTTS_AUDIT","INITIAL_FAULT","1_0",reason],
  ["FTTS_AUDIT","END_ROW","1_0"],
  ["FTTS_AUDIT","COMPLETE"]]

def initialTag (reason : String) :=
  ["assertion","numericOverflow","arrayBounds","zeroDivisor","invalidShift",
    "queueOverflow","clockOverflow"].contains reason

def decode (n : Names) (text : String) : Option (List Edge) := do
  let records := initialLines text
  if records.any (fun line => line[1]? == some "INITIAL_FAULT") then
    let some reason := records[1]?.bind (·[3]?) | none
    guard (records == initialReport reason && initialTag reason)
    let src ← n.state "1_0"
    guard (src == live 0)
    return [(src,0,← n.failure reason)]
  let c ← (text.splitOn "\n").foldlM (consume n) ({} : Cursor)
  guard c.complete
  return c.rev.reverse

theorem initial_decode {n : Names} (report : initialLines text = initialReport reason)
    (tag : initialTag reason = true) (root : n.state "1_0" = some (live 0))
    (mapped : n.failure reason = some dst) :
    decode n text = some [(live 0,0,dst)] := by
  simp [decode,report,initialReport,tag,root,mapped,guard,List.any_cons]

#print axioms initial_decode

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
