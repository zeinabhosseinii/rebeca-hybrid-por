import JournalTypeVM

namespace AriaLocalEvidence
open AriaFinitePor AriaFaultAuditCertificate AriaOnlineCommitCertificate
open AriaJournalFaultAwareAudit AriaFrame AriaNativeReplay AriaTimedJournalProof
open AriaScopes AriaJournalJavaArraySend AriaAutomaticFrames AriaProjection
open AriaCond AriaPorSafety AriaNativeAttempts

-- Match the scheduler at a single state. A commitment keeps all occurrences
-- of each selected action, including distinct attempts with the same target.
def decision (g : Graphs) (s : Nat) := g.rows.find? (fun r => r.source == s)

def selected (g : Graphs) (s : Nat) (a : Nat) : Bool :=
  match decision g s with
  | none => true
  | some r => r.chosen.contains a

def scheduled (g : Graphs) (s : Nat) :=
  (outgoing g.full s).filter (fun e => selected g s e.2.1)

def Local (c : Capture) (obs : Nat → Nat) : Prop :=
  let g := c.graphs
  (∀ s ∈ (c.emitted ++ g.full).map Prod.fst,
    (outgoing c.emitted s).Perm (outgoing g.full s)) ∧
  0 ∈ seenOf g.raw ∧
  (∀ s ∈ seenOf g.raw, (outgoing g.raw s).Perm (scheduled g s)) ∧
  ∀ r ∈ g.rows, r.source % 2 = 0 ∧ r.source ∈ seenOf g.raw ∧
    decision g r.source = some r ∧ Factors (synth g.full r) g.full r obs ∧
    ∀ b ∈ (synth g.full r).branches, g.rank (b.2 r.source) < g.rank r.source

set_option synthInstance.maxSize 4096 in
instance (c : Capture) (obs : Nat → Nat) : Decidable (Local c obs) := by
  unfold Local Factors
  infer_instance

private theorem mem_unique (n : Nat) (xs : List Nat) :
    n ∈ xs.eraseDups ↔ n ∈ xs := by
  have loop (ys acc : List Nat) : n ∈ List.eraseDups.loop ys acc ↔ n ∈ ys ∨ n ∈ acc := by
    induction ys generalizing acc with
    | nil => simp [List.eraseDups.loop]
    | cons y ys ih =>
      simp only [List.eraseDups.loop, List.elem_eq_mem]
      by_cases h : y ∈ acc
      · by_cases eq : n = y
        · subst y; simp [h,ih]
        · simp [h,ih,eq]
      · simp [h,ih,or_assoc,or_left_comm,or_comm]
  simpa [List.eraseDups] using loop xs []

private theorem source_seen {es : List Edge} {e : Edge} (h : e ∈ es) :
    e.1 ∈ seenOf es :=
  (mem_unique _ _).2 (List.mem_flatMap.mpr ⟨e,h,by simp⟩)

private theorem row_perm {xs ys : List Edge}
    (rows : ∀ s ∈ (xs ++ ys).map Prod.fst, (outgoing xs s).Perm (outgoing ys s)) :
    xs.Perm ys := by
  letI : BEq Edge := instBEqOfDecidableEq
  apply List.perm_iff_count.mpr
  intro e
  by_cases h : e ∈ xs ++ ys
  · have eq := List.perm_iff_count.mp (rows e.1 (List.mem_map_of_mem h)) e
    unfold outgoing at eq
    rw [List.count_filter (by simp),List.count_filter (by simp)] at eq
    exact eq
  · simp only [List.mem_append,not_or] at h
    rw [List.count_eq_zero.mpr h.1,List.count_eq_zero.mpr h.2]

private theorem select_exact (g : Graphs) (s : Nat) (hs : s ∈ seenOf g.raw) :
    outgoing (requiredAttempts g.full (seenOf g.raw) g.rows) s = scheduled g s := by
  unfold outgoing scheduled requiredAttempts
  simp only [outgoing,List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases eq : e.1 = s
  · simp [selected,decision,eq,hs]; rfl
  · simp [show (e.1 == s) = false from beq_eq_false_iff_ne.mpr eq]

private theorem attempts {g : Graphs}
    (rows : ∀ s ∈ seenOf g.raw, (outgoing g.raw s).Perm (scheduled g s)) :
    g.raw.Perm (requiredAttempts g.full (seenOf g.raw) g.rows) := by
  apply row_perm
  intro s h
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h
  have seen : e.1 ∈ seenOf g.raw := by
    rcases List.mem_append.mp mem with raw | kept
    · exact source_seen raw
    · exact List.contains_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp kept).2).1
  rw [select_exact g _ seen]
  exact rows _ seen

private theorem live_not_loop {g : Graphs} {s : Nat} (even : s % 2 = 0)
    (e : Edge) (h : e ∈ faultLoops g.full) : e.1 ≠ s := by
  obtain ⟨f,mem,loop⟩ := List.mem_flatMap.mp h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp loop
  simp [auditVertices] at mem
  obtain ⟨n,_,rfl⟩ := mem
  change 2*n+1 ≠ s
  omega

theorem obligations {c : Capture} {obs : Nat → Nat} (localOK : Local c obs) :
    Obligations c.graphs obs := by
  let g := c.graphs
  obtain ⟨_,root,rows,commits⟩ := localOK
  have keep (s : Nat) (hs : s ∈ seenOf g.raw) (a t : Nat)
      (edge : (s,a,t) ∈ g.full) (sel : selected g s a = true) : (s,a,t) ∈ g.raw := by
    apply outgoing_exact.mp
    exact (rows s hs).mem_iff.mpr (List.mem_filter.mpr ⟨outgoing_exact.mpr edge,sel⟩)
  have perm := attempts (g := g) rows
  refine ⟨perm,fun e h => (List.mem_filter.mp (perm.mem_iff.mp h)).1,?_,?_,?_⟩
  · rintro ⟨s,a,t⟩ edge reached missing
    have seen : s ∈ seenOf g.raw := by
      rcases List.mem_cons.mp reached with eq | dst
      · exact (show s = 0 from eq).symm ▸ root
      · obtain ⟨e,h,eq⟩ := List.mem_map.mp dst
        exact (mem_unique _ _).2 (List.mem_flatMap.mpr ⟨e,h,by simp [eq]⟩)
    cases h : decision g s with
    | none => exact (missing (keep s seen a t edge (by simp [selected,h]))).elim
    | some r =>
      unfold decision at h
      exact List.mem_map.mpr ⟨r,List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩
  · exact fun r mem => live_not_loop (g := g) (commits r mem).1
  · intro r mem
    obtain ⟨even,seen,pick,fac,rank⟩ := commits r mem
    refine ⟨fac,fun b hb => ⟨?_,rank b hb⟩⟩
    have chosen := fac.2.2.2.1 b hb
    have table := (fac.2.2.2.2.2 _ fac.1).2 b hb
    have valid : (r.source,b.1,b.2 r.source) ∈ g.full ++ faultLoops g.full := table.1
    have sel : selected g r.source b.1 = true := by
      change decision g r.source = some r at pick
      simp [selected,pick,chosen]
    rcases List.mem_append.mp valid with real | loop
    · exact keep _ seen _ _ real sel
    · exact (live_not_loop (g := g) even _ loop rfl).elim

private theorem binds {α β : Type} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ z, x = some z ∧ f z = some y := by
  cases x <;> simp

theorem built_graph {m : Methods} {ast full online : String} {c : Capture}
    (parsed : readProjected m ast full online = some c) :
    c.graphs.full = edgesOf c.states c.ref := by
  cases h : matchesMethods m with
  | false => simp [readProjected,h] at parsed
  | true =>
    rw [read_exact h] at parsed
    simp only [AriaAutomaticFrames.read,readWith,binds] at parsed
    obtain ⟨_,_,_,_,⟨states,ready,ref⟩,_,_,_,⟨_,_⟩,_,_,_,_,_,⟨_,_⟩,_,last⟩ := parsed
    simp at last
    subst c
    rfl

theorem evidence {m : Methods} {ast full online : String} {c : Capture} {obs : Nat → Nat}
    (parsed : readProjected m ast full online = some c) (localOK : Local c obs) :
    Evidence c obs := by
  refine ⟨row_perm localOK.1,?_,obligations localOK⟩
  rw [built_graph parsed]
  obtain ⟨_,_,_,_,built,_⟩ := native_rows parsed
  obtain ⟨start,closed⟩ := model_closed built
  have sources : ∀ e ∈ edgesOf c.states c.ref, e.1 ∈ auditVertices c.states := by
    intro e he
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp he
    obtain ⟨⟨a,result⟩,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _ (List.mem_map_of_mem hs)
  simp [checkAudit, AriaFinitePor.check, checkDecision, start, closed, sources, outgoing]
  exact ⟨fun a b d h => closed (a,b,d) h, fun a b d h => sources (a,b,d) h,
    fun _ _ _ _ _ h => .inr h⟩

#print axioms evidence
end AriaLocalEvidence

namespace AriaPublication
open AriaNativeAttempts AriaNativeReplay AriaAutomaticFrames AriaScopes
open AriaJournalJavaArraySend

-- publishJournalTrial logs a step for every published branch, before
-- doTimedModelChecking writes the compact POR_COMMIT summary. Fields are
-- tokenized as in the native trace. Each slot can have several outcomes.
abbrev Tokens := List String
abbrev Group := String × List String

def stepTokens (src actor k : String) : Tokens :=
  ["POR_COMMITTED_STEP","state=" ++ src.dropRight 2,"actor=" ++ actor,"slot=" ++ k]

def steps (src actor : String) (groups : List Group) : List Tokens :=
  groups.flatMap fun g => g.2.map (fun _ => stepTokens src actor g.1)

def readRecord (n : Names) (pending : List Tokens) (line : Tokens) : Option (List Tokens) :=
  match line with
  | "POR_COMMITTED_STEP" :: _ => some (line :: pending)
  | "POR_COMMIT" :: s :: actor :: slots :: targets => do
    guard (s.endsWith "_0")
    let owner ← n.actor actor
    let groups ← commitGroups n s owner slots targets
    guard (pending.reverse == steps s actor groups)
    return []
  | "POR_COMMIT" :: _ => none
  | "POR_STATE" :: _ | "FTTS_AUDIT" :: _ | "POR_TRIAL" :: _ =>
    if pending.isEmpty then some [] else none
  | _ => some pending

-- The inner loop appends in branch order even when all targets coincide.
private theorem step_fold (n : Names) (s actor k : String) (ds : List String)
    (acc : List Tokens) :
    (ds.map (fun _ => stepTokens s actor k)).foldlM (readRecord n) acc =
      some ((ds.map (fun _ => stepTokens s actor k)).reverse ++ acc) := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,List.foldlM_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    exact ih (stepTokens s actor k :: acc)

private theorem group_fold (n : Names) (s actor : String) (groups : List Group)
    (acc : List Tokens) :
    (steps s actor groups).foldlM (readRecord n) acc =
      some ((steps s actor groups).reverse ++ acc) := by
  induction groups generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    unfold steps
    rw [List.flatMap_cons,List.foldlM_append,step_fold,List.reverse_append,List.append_assoc]
    exact ih _

theorem publication_complete (n : Names) (s actor owner slots : String)
    (groups : List Group) (bundle : s.endsWith "_0" = true)
    (binding : n.actor actor = some owner)
    (suffix : slots.endsWith "," = true)
    (keys : (slots.dropRight 1).splitOn "," = groups.map Prod.fst)
    (present : groups ≠ []) (distinct : (groups.map Prod.fst).Nodup)
    (digits : (groups.map Prod.fst).all (fun k => k.toNat?.isSome) = true)
    (width : ∀ g ∈ groups, n.width s owner g.1 = some g.2.length)
    (nonempty : ∀ g ∈ groups, g.2 ≠ []) :
    (steps s actor groups ++
      ["POR_COMMIT" :: s :: actor :: slots :: groups.foldl appendTrials []]).foldlM
        (readRecord n) [] = some [] := by
  have ok := commitGroups_complete n s owner slots groups suffix keys present distinct digits width nonempty
  rw [List.foldlM_append, group_fold]
  simp [List.foldlM_cons,readRecord,bundle,binding,guard,ok]

def checkSteps (n : Names) (text : String) : Bool :=
  (((lines text).map (fun line => line.splitOn " ")).foldlM (readRecord n) []) == some []

-- The full-expansion envelope is distinct from a compact online commit.
-- No full row may span a POR decision or the end of the audit.
inductive Event where
  | start (src : String)
  | item (src : String)
  | finish (src : String)
  | complete
  | boundary
  | invalid

def record (line : String) : Option Event :=
  match line.splitOn " " with
  | ["FTTS_AUDIT","ROW",s] => some (.start s)
  | ["FTTS_AUDIT","END_ROW",s] => some (.finish s)
  | ["FTTS_AUDIT","COMPLETE"] => some .complete
  | "FTTS_AUDIT" :: tag :: s :: _ =>
    if ["ATTEMPT","SLOTS","PROMOTED","FRAME","QUIESCENT","INITIAL_FAULT"].contains tag
      then some (.item s) else some .invalid
  | "FTTS_AUDIT" :: _ => some .invalid
  | "POR_STATE" :: _ | "POR_COMMIT" :: _ | "POR_COMMITTED_STEP" :: _ => some .boundary
  | _ => none

def envelope : Option String → List Event → Bool
  | none, [.complete] => true
  | none, .boundary :: xs => envelope none xs
  | none, .start s :: xs => envelope (some s) xs
  | some s, .item t :: xs => s == t && envelope (some s) xs
  | some s, .finish t :: xs => s == t && envelope none xs
  | _, _ => false

inductive WellFormed : Option String → List Event → Prop where
  | stop : WellFormed none [.complete]
  | boundary : WellFormed none xs → WellFormed none (.boundary :: xs)
  | start : WellFormed (some s) xs → WellFormed none (.start s :: xs)
  | item : WellFormed (some s) xs → WellFormed (some s) (.item s :: xs)
  | finish : WellFormed none xs → WellFormed (some s) (.finish s :: xs)

theorem envelope_exact : envelope current es = true ↔ WellFormed current es := by
  constructor
  · intro h
    induction current, es using envelope.induct with
    | case1 => exact .stop
    | case2 _ ih => exact .boundary (ih h)
    | case3 _ _ ih => exact .start (ih h)
    | case4 s t xs ih =>
      simp only [envelope, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl,rest⟩ := h
      exact .item (ih rest)
    | case5 s t xs ih =>
      simp only [envelope, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl,rest⟩ := h
      exact .finish (ih rest)
    | case6 => simp_all [envelope]
  · intro h
    induction h <;> simp_all [envelope]

-- A row with any number of records preserves the suffix. This covers
-- initial faults and quiescence as well as arbitrary branch counts.
theorem row_accepts {α : Type} (src : String) (items : List α) (tail : List Event) :
    envelope none (.start src :: (items.map (fun _ => .item src) ++ .finish src :: tail)) =
      envelope none tail := by
  simp only [envelope]
  induction items <;> simp_all [envelope]

def completeRows (text : String) := envelope none ((lines text).filterMap record)
#print axioms envelope_exact

def check (ast full online : String) : Bool := Option.isSome do
  guard (completeRows full && completeRows online)
  let budget := rowBudget (trace full)
  let (states,ready,ref) ← model ast budget
  let widths ← branchWidths ast budget
  let (journal,_) ← reconstruct widths true ready (AriaFaultAuditCertificate.edgesOf states ref)
    (trace online)
  guard (checkSteps journal.names online)
  return ()

theorem checked_rows (ok : check ast full online = true) :
    WellFormed none ((lines full).filterMap record) ∧
    WellFormed none ((lines online).filterMap record) := by
  rw [← envelope_exact, ← envelope_exact]
  cases h : completeRows full && completeRows online with
  | false => unfold check at ok; rw [h] at ok; contradiction
  | true => exact Bool.and_eq_true_iff.mp h

#print axioms publication_complete
end AriaPublication

namespace AriaLocalEvidence
open AriaAutomaticFrames AriaProjection AriaFinitePor AriaFaultAuditCertificate
open AriaJournalFaultAwareAudit AriaTimedJournalProof AriaPathCoverage
open AriaCond AriaPorSafety

-- An executable certificate producer. No global Evidence decision, graph
-- completion or alternative exploration is used here. The proof is erased.
def certify (m : Methods) (ast full online : String) (obs : Nat → Nat) :
    Option {c : Capture // readProjected m ast full online = some c ∧
      AriaPublication.check ast full online = true ∧ Evidence c obs} :=
  if h : (readProjected m ast full online).isSome then
    let c := (readProjected m ast full online).get h
    have eq : readProjected m ast full online = some c := (Option.some_get h).symm
    if p : AriaPublication.check ast full online = true then
      if l : Local c obs then some ⟨c,eq,p,evidence eq l⟩ else none
    else none
  else none

theorem certify_exact (m : Methods) (ast full online : String) (obs : Nat → Nat) :
    (certify m ast full online obs).isSome = true ↔
    ∃ c, readProjected m ast full online = some c ∧
      AriaPublication.check ast full online = true ∧ Local c obs := by
  unfold certify
  split
  · rename_i h
    let c := (readProjected m ast full online).get h
    have eq : readProjected m ast full online = some c := (Option.some_get h).symm
    constructor
    · intro accepted
      refine ⟨c,eq,?_⟩
      dsimp only at accepted
      split at accepted
      · split at accepted
        · exact ⟨by assumption,by assumption⟩
        · contradiction
      · contradiction
    · rintro ⟨x,hx,p,l⟩
      cases Option.some.inj (hx.symm.trans eq)
      unfold c at l
      simp only [dif_pos p, dif_pos l]
      rfl
  · rename_i h
    cases e : readProjected m ast full online <;> simp_all

theorem certified_sound {m : Methods} {ast full online : String} {obs : Nat → Nat}
    (accepted : (certify m ast full online obs).isSome = true) :
    ∃ c, readProjected m ast full online = some c ∧
      AriaPublication.WellFormed none ((AriaScopes.lines full).filterMap AriaPublication.record) ∧
      AriaPublication.WellFormed none ((AriaScopes.lines online).filterMap AriaPublication.record) ∧
      AriaPublication.check ast full online = true ∧
      (∀ events, Run id (step c.emitted) 0 events ↔ Run encode (graph c.ref) (.live 0) events) ∧
      (∀ r ∈ c.graphs.rows, CommitValid c.graphs.full c.graphs.raw obs c.graphs.rank r) ∧
      ∀ bad : Nat → Prop,
        (∃ t, Path (Erase (graph c.ref)) (.live 0) t ∧ bad (view obs (encode t))) ↔
        (∃ t, Path (Erase (step c.graphs.raw)) 0 t ∧ bad (view obs t)) := by
  obtain ⟨⟨c,h,p,ev⟩,_⟩ := Option.isSome_iff_exists.mp accepted
  obtain ⟨base,journal⟩ := AriaPublication.checked_rows p
  exact ⟨c,h,base,journal,p,reference_sound c obs ev⟩

#print axioms certify_exact
#print axioms certified_sound
end AriaLocalEvidence

namespace AriaAuditCounter
open AriaNativeReplay

-- Least significant digit first, in the order visited by operator++.
-- Each leading 9 in this representation becomes a 0; reaching the end
-- inserts a new most significant 1. Allocation is assumed to succeed.
abbrev Digits := List (Fin 10)

def value : Digits → Nat
  | [] => 0
  | d::ds => d.val + 10 * value ds

def inc : Digits → Digits
  | [] => [1]
  | d::ds => if h : d.val < 9 then ⟨d.val+1,by omega⟩ :: ds else 0 :: inc ds

theorem inc_exact (ds : Digits) : value (inc ds) = value ds + 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [inc]
    split
    · simp [value]; omega
    · simp [value,ih]; omega

def after (start : Digits) : Nat → Digits
  | 0 => start
  | n+1 => inc (after start n)

theorem count_exact (start : Digits) (n : Nat) :
    value (after start n) = value start + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after,inc_exact,ih,Nat.add_assoc]

-- PROMOTED and ATTEMPT read the same index before the increment.
-- Repeated outcomes do not collapse two distinct attempt positions.
theorem emitted_index {α : Type} (blocks : List (List α)) {block : List α}
    (slot : blocks[ordinal]? = some block) (inRange : i < block.length) :
    ∃ idx, branchIndex (blocks.map List.length) ordinal (value (after [0] i))
        (decide (i + 1 < block.length)) = some idx ∧
      blocks.flatten[idx]? = some block[i] := by
  rw [count_exact,show value [0] = 0 from rfl,Nat.zero_add]
  exact branchIndex_complete blocks slot inRange

theorem attempt_unique {i j : Nat}
    (eq : value (after [0] i) = value (after [0] j)) : i = j := by
  simpa only [count_exact,Nat.add_left_cancel_iff] using eq

-- A 65-iteration binary choice needs more than a 64-bit attempt index.
example : value (after [0] (2^65)) > 2^64 - 1 := by
  rw [count_exact]
  decide

#print axioms emitted_index
#print axioms attempt_unique
end AriaAuditCounter

namespace AriaIdCapacity

-- Combinatorial part of JournalIdCapacity.rebeca.in. One binary choice
-- per cell, followed by the same pending check() and no later overwrites.
-- IDs below are positive, as in the generated state table.
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem words_exact (n : Nat) (xs : List Bool) : xs ∈ words n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons b xs => cases b <;> simp [words,ih]

theorem words_distinct (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.Nodup,List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (ih.imp ?_),List.pairwise_map.mpr (ih.imp ?_),?_⟩
    · intro x y neq eq; exact neq (List.cons.inj eq).2
    · intro x y neq eq; exact neq (List.cons.inj eq).2
    · intro x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp

private theorem capacity (ids pool : List Nat) (unique : ids.Nodup)
    (bounded : ∀ id ∈ ids, id ∈ pool) : ids.length ≤ pool.length := by
  induction ids generalizing pool with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have here := bounded x (by simp)
    have small := ih (pool.erase x) rest (by
      intro y hy
      have ne : y ≠ x := fun e => fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (bounded y (by simp [hy])))
    rw [List.length_erase_of_mem here] at small
    have := List.length_pos_of_mem here
    simp only [List.length_cons]
    omega

-- This theorem needs no list of 2^64 concrete states. It applies to any
-- allocation policy, independently of the order of traversal or hashing.
theorem bound (n limit : Nat) (ids : List Nat)
    (complete : ids.length = (words n).length) (unique : ids.Nodup)
    (fits : ∀ id ∈ ids, 0 < id ∧ id ≤ limit) : 2^n ≤ limit := by
  have h := capacity ids ((List.range limit).map Nat.succ) unique (by
    intro id mem
    obtain ⟨pos,le⟩ := fits id mem
    exact List.mem_map.mpr ⟨id-1,List.mem_range.mpr (by omega),by omega⟩)
  simpa [complete,words_length] using h

theorem no_complete_signed64 (ids : List Nat)
    (complete : ids.length = (words 64).length)
    (fits : ∀ id ∈ ids, 0 < id ∧ id ≤ 9223372036854775807) : ¬ids.Nodup := by
  intro unique
  have impossible := bound _ _ _ complete unique fits
  exact (by decide : ¬ (2:Nat)^64 ≤ 9223372036854775807) impossible

#print axioms words_exact
#print axioms words_distinct
#print axioms no_complete_signed64
end AriaIdCapacity

namespace AriaIdCapacity
open AriaNativeDynamicReplay AriaOrderedHandler AriaNativeRuntimeInvariants AriaUntimedReplay AriaUntimedNative
open AriaJournalJavaArraySend

-- A prefix is the part of the array already assigned. The next iteration
-- appends either value. The following send is identical in every leaf.
def choose : Step Empty (List Bool) := fun prefixBits =>
  [.ok (prefixBits ++ [false]), .ok (prefixBits ++ [true])]

theorem choice_replay (n : Nat) (xs : List Bool) :
    replay (plan (List.replicate n choose) (.ok xs)) =
      (words n).map (fun rest => Except.ok (xs ++ rest)) := by
  induction n generalizing xs with
  | zero => simp [plan,replay,words]
  | succ n ih =>
    rw [List.replicate_succ,plan,choices_ordered]
    simp [choose,ih,words,List.map_map,Function.comp_def]

theorem complete_leaves (n : Nat) (out : List (Except Empty (List Bool))) :
    Emits [⟨0,[plan (List.replicate n choose) (.ok [])]⟩] out ↔
      out = (words n).map Except.ok := by
  rw [root_replay_exact]
  simp [choice_replay]

theorem replay_exceeds_ids (out : List (Except Empty (List Bool))) (ids : List Nat)
    (run : Emits [⟨0,[plan (List.replicate 64 choose) (.ok [])]⟩] out)
    (assigned : ids.length = out.length)
    (fits : ∀ id ∈ ids, 0 < id ∧ id ≤ 9223372036854775807) : ¬ids.Nodup := by
  apply no_complete_signed64 ids _ fits
  rw [assigned,(complete_leaves _ _).mp run,List.length_map]

#print axioms replay_exceeds_ids
end AriaIdCapacity
