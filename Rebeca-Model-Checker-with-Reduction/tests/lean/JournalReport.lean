import JournalCommitRank

namespace AriaReport
open AriaFinitePor AriaJournalTranscriptProducer AriaAutomaticFrames AriaLocalEvidence
open AriaNativeReplay AriaJournalFaultAwareAudit AriaFrame AriaOnlineCommitCertificate
open AriaFaultAuditCertificate AriaTimedJournalProof AriaProjection AriaCommitRank

-- Prove the bound used by synth. Multiplicity of the transition list is
-- unrelated to the number of iterations needed to close the omitted region.
private abbrev region (es : List Edge) (r : Row) :=
  omittedClosure es r.chosen r.source

private theorem grow (es : List Edge) (r : Row) (n x : Nat) :
    x ∈ region es r (n+1) ↔ x ∈ region es r n ∨
      ∃ e ∈ es, e.1 ∈ region es r n ∧ e.2.1 ∉ r.chosen ∧ e.2.2 = x := by
  simp only [region,omittedClosure,Nat.rec,mem_unique,List.mem_append,List.mem_filterMap]
  apply or_congr Iff.rfl
  apply exists_congr
  rintro ⟨s,a,t⟩
  simp [ite_eq_right_iff,and_assoc]

private def Closed (es : List Edge) (r : Row) (n : Nat) :=
  ∀ e ∈ es, e.1 ∈ region es r n → e.2.1 ∉ r.chosen → e.2.2 ∈ region es r n

private theorem stays {es r n} (h : Closed es r n) : Closed es r (n+1) := by
  intro e he src skip
  apply (grow ..).mpr
  left
  apply h e he _ skip
  rcases (grow ..).mp src with same | ⟨d,hd,hs,ha,eq⟩
  · exact same
  · rw [← eq]; exact h d hd hs ha

private def unknowns (pool known : List Nat) :=
  (pool.filter fun s => s ∉ known).length

private theorem strict {xs ys : List Nat} (inc : ∀ x ∈ xs, x ∈ ys)
    (pool : List Nat) :
    unknowns pool ys ≤ unknowns pool xs ∧
    (∀ t ∈ pool, t ∉ xs → t ∈ ys → unknowns pool ys < unknowns pool xs) := by
  induction pool with
  | nil => simp [unknowns]
  | cons a rest ih =>
    have cases' (ls : List Nat) :
        unknowns (a::rest) ls = unknowns rest ls + if a ∈ ls then 0 else 1 := by
      by_cases mem : a ∈ ls <;> simp [unknowns,List.filter_cons,mem]
    rw [cases',cases']
    have le := ih.1
    have incA := inc a
    constructor
    · split <;> split <;> first | omega | contradiction | exact absurd (incA (by assumption)) (by assumption)
    intro t ht old new
    rcases List.mem_cons.mp ht with rfl | tail
    · simp [old,new]; omega
    · have := ih.2 t tail old new
      split <;> split <;> first | omega | exact absurd (incA (by assumption)) (by assumption)

private theorem spent {es r n} (h : ¬ Closed es r n) :
    unknowns (seenOf es) (region es r (n+1)) < unknowns (seenOf es) (region es r n) := by
  apply Classical.byContradiction
  intro no
  apply h
  intro e he src skip
  apply Classical.byContradiction
  intro miss
  have listed : e.2.2 ∈ seenOf es :=
    (mem_unique _ _).mpr (List.mem_flatMap.mpr ⟨e,he,by simp⟩)
  exact no ((strict (fun x hx => (grow es r n x).mpr (.inl hx)) (seenOf es)).2 _ listed miss
    ((grow ..).mpr (.inr ⟨e,he,src,skip,rfl⟩)))

private theorem closed (es : List Edge) (r : Row) : Closed es r (seenOf es).length := by
  have bound (n : Nat) (h : ¬ Closed es r n) :
      unknowns (seenOf es) (region es r n) + n ≤ (seenOf es).length := by
    induction n with
    | zero => exact List.length_filter_le _ _
    | succ n ih =>
      have prev : ¬ Closed es r n := fun ok => h (stays ok)
      have := spent prev
      specialize ih prev
      omega
  exact Classical.byContradiction fun h => by
    have := spent h
    have := bound _ h
    omega

open AriaPorActionSets
-- The generated environment contains exactly the states reachable before
-- any selected action. The reverse direction rules out spurious states.
theorem region_exact (full : List Edge) (r : Row) (x : Nat) :
    x ∈ (synth full r).env ↔
      AvoidsSet (step (padded full full)) (fun a => a ∈ r.chosen) r.source x := by
  let es := padded full full
  change x ∈ region es r (seenOf es).length ↔ _
  have start (n : Nat) : r.source ∈ region es r n := by
    induction n with
    | zero => exact List.mem_cons_self
    | succ n ih => exact (grow ..).mpr (.inl ih)
  constructor
  · have lift (n y : Nat) (hy : y ∈ region es r n) :
        AvoidsSet (step es) (fun a => a ∈ r.chosen) r.source y := by
      induction n generalizing y with
      | zero =>
        change y ∈ [r.source] at hy
        obtain rfl := List.mem_singleton.mp hy
        exact .refl _
      | succ n ih =>
        rcases (grow ..).mp hy with prev | ⟨⟨u,a,v⟩,he,hu,skip,rfl⟩
        · exact ih y prev
        · exact .snoc (ih u hu) skip he
    exact lift _ _
  · intro p
    induction p with
    | refl => exact start _
    | @snoc s a t _ skip e ih => exact closed es r _ e ih skip


-- Keep the outcome class of an unselected action when moving it past a
-- chosen branch. A fault carries its exact code. A success carries a new ID.
def move (es : List Edge) (b : Nat → Nat) (e : Edge) : Prop :=
  (b e.1,e.2.1,b e.2.2) ∈ es ∧
  (if e.2.2 % 2 = 0 then b e.2.2 % 2 = 0 else b e.2.2 = e.2.2)

def active (es : List Edge) (r : Row) (s : Nat) :=
  (outgoing es s).filter fun e => r.chosen.contains e.2.1

-- Compare finite tables. Padding at terminal states can merge many
-- identical branches into one stationary edge, so use support here and
-- check multiplicities separately on the two original traces.
def Tables (full : List Edge) (r : Row) : Prop :=
  let f := synth full r
  let es := padded full full
  r.source % 2 = 0 ∧ r.targets ≠ [] ∧
  (∀ t ∈ r.targets, t % 2 = 0) ∧
  (∀ b ∈ f.branches, b.2 r.source ∈ r.targets) ∧
  (∀ t ∈ r.targets, ∃ b ∈ f.branches, b.2 r.source = t) ∧
  (∀ s ∈ f.env,
    (∀ e ∈ active es r s, e ∈ f.localEdges s) ∧
    (∀ e ∈ f.localEdges s, e ∈ active es r s)) ∧
  ∀ e ∈ f.outside, ∀ b ∈ f.branches, move es b.2 e

set_option synthInstance.maxSize 4096 in
instance (full : List Edge) (r : Row) : Decidable (Tables full r) := by
  unfold Tables move
  infer_instance

variable {full : List Edge} {r : Row}

private theorem outside {s a t : Nat} (h : s ∈ (synth full r).env)
    (e : (s,a,t) ∈ padded full full) (skip : a ∉ r.chosen) :
    (s,a,t) ∈ (synth full r).outside := by
  exact List.mem_filter.mpr ⟨e, Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff.mpr h,by simp [skip]⟩⟩

private theorem chosen {b} (mem : b ∈ (synth full r).branches) : b.1 ∈ r.chosen := by
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
  exact ha

-- No visibility test on the chosen transitions is assumed. The only
-- initial fact is that the committed trial returned live states. Transport
-- along the last omitted step handles every later state, including faults.
theorem silent (h : Tables full r) {s : Nat} (hs : s ∈ (synth full r).env)
    {b} (hb : b ∈ (synth full r).branches) :
    view (fun _ => 0) s = view (fun _ => 0) (b.2 s) := by
  obtain ⟨even,_,success,roots,_,_,moves⟩ := h
  cases (region_exact ..).mp hs with
  | refl => simp [view,even,success _ (roots b hb)]
  | @snoc t _ a path skip edge =>
    have m := (moves _ (outside ((region_exact ..).mpr path) edge skip) b hb).2
    change (if s % 2 = 0 then b.2 s % 2 = 0 else b.2 s = s) at m
    split at m
    · simp [view,m, *]
    · rw [m]

theorem factors (h : Tables full r) : Factors (synth full r) full r (fun _ => 0) := by
  have inv := @silent full r h
  obtain ⟨_,ne,_,_,reached,localRows,moves⟩ := h
  have start := (region_exact full r r.source).mpr (.refl _)
  refine ⟨start,rfl,?_,fun _ hb => chosen hb,?_,?_⟩
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨b,hb,_⟩ := reached _ hx
    cases eq : (synth full r).branches with
    | nil => rw [eq] at hb; contradiction
    | cons => rfl
  · intro e he
    obtain ⟨mem,cond⟩ := List.mem_filter.mp he
    obtain ⟨src,skip⟩ := Bool.and_eq_true_iff.mp cond
    have no : e.2.1 ∉ r.chosen := by simpa using skip
    exact ⟨no,closed _ _ e mem (List.contains_iff.mp src) no⟩
  · intro s hs
    constructor
    · rintro ⟨u,a,t⟩ he
      change (u,a,t) ∈ outgoing (padded full full) s at he
      obtain ⟨mem,eq⟩ := List.mem_filter.mp he
      have same : u = s := beq_iff_eq.mp eq
      subst u
      by_cases pick : a ∈ r.chosen
      · exact .inl ((localRows s hs).1 _ (List.mem_filter.mpr
          ⟨he,List.contains_iff.mpr pick⟩))
      · exact .inr (List.mem_map.mpr ⟨(s,a,t),outgoing_exact.mpr (outside hs mem pick),rfl⟩)
    · intro b hb
      have real := (localRows s hs).2 _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
      refine ⟨(List.mem_filter.mp (List.mem_filter.mp real).1).1,inv hs hb,?_⟩
      intro e he
      obtain ⟨⟨x,a,y⟩,hx,rfl⟩ := List.mem_map.mp he
      obtain ⟨mem,eq⟩ := List.mem_filter.mp hx
      have same : x = s := beq_iff_eq.mp eq
      subst x
      exact (moves _ mem b hb).1

#print axioms region_exact
#print axioms silent
#print axioms factors

open AriaPathCoverage AriaWorklist AriaCond AriaPorSafety
open AriaJournalJavaArraySend AriaScopes

-- Use the native visit order, not a sorted list of reference vertices.
-- Check the trace has no unaccounted records between the processed rows.
def Data (c : Capture) (order : List Nat) : Prop :=
  order.Perm c.states ∧ order.flatMap (localEdges c.emitted) = c.emitted ∧
  0 ∈ seenOf c.graphs.raw ∧
  (∀ s ∈ seenOf c.graphs.raw,
    (outgoing c.graphs.raw s).Perm (scheduled c.graphs s)) ∧
  ∀ r ∈ c.graphs.rows, r.source ∈ seenOf c.graphs.raw ∧
    decision c.graphs r.source = some r ∧ Tables c.graphs.full r

instance (c : Capture) (order : List Nat) : Decidable (Data c order) := by
  unfold Data
  infer_instance

private theorem targets {g : Graphs} (ok : Tables g.full r) :
    r.source ∈ g.vertices ∧ ∀ t ∈ r.targets, t ∈ g.vertices := by
  have fac := factors ok
  obtain ⟨even,ne,_,_,hit,_,_⟩ := ok
  have pair (t : Nat) (ht : t ∈ r.targets) : r.source ∈ g.vertices ∧ t ∈ g.vertices := by
    obtain ⟨b,hb,rfl⟩ := hit _ ht
    have e : (r.source,b.1,b.2 r.source) ∈ padded g.full g.full :=
      ((fac.2.2.2.2.2 _ fac.1).2 _ hb).1
    rcases List.mem_append.mp e with real | loop
    · have listed (x : Nat) (h : x ∈ [r.source,b.2 r.source]) : x ∈ g.vertices :=
        (mem_unique ..).mpr (.tail _ ((mem_unique ..).mpr
          (List.mem_flatMap.mpr ⟨_,real,h⟩)))
      exact ⟨listed _ (by simp),listed _ (by simp)⟩
    · obtain ⟨f,mem,loop⟩ := List.mem_flatMap.mp loop
      obtain ⟨a,_,eq⟩ := List.mem_map.mp loop
      have src : f = r.source := congrArg Prod.fst eq
      simp [auditVertices] at mem
      obtain ⟨n,_,val⟩ := mem
      omega
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨(pair t ht).1,fun x hx => (pair x hx).2⟩

variable {m : Methods} {ast base online : String} {c : Capture} {order : List Nat}

theorem complete_rows (parsed : readProjected m ast base online = some c)
    (visited : checkOrder ast base = some order) (data : Data c order) :
    (∀ s, s ∈ order ↔ Path (Erase (graph c.ref)) (.live 0) (.live s)) ∧
    c.emitted.Perm c.graphs.full := by
  obtain ⟨_,_,traceData,_,built,widths,decoded,_⟩ := native_rows parsed
  have eq := built_graph parsed
  cases ord : visitOrder traceData with
  | none => simp [checkOrder,built,widths,← eq,decoded,ord] at visited
  | some xs =>
    simp [checkOrder,built,widths,← eq,decoded,ord,guard] at visited
    split at visited
    · rename_i h
      split at visited
      · rename_i localOK
        have same : xs = order := Option.some.inj visited
        subst xs
        refine ⟨visited_iff h, ?_⟩
        rw [eq,← data.2.1]
        exact rows_exact data.1 localOK
      · contradiction
    · contradiction

theorem table_matches (parsed : readProjected m ast base online = some c)
    (visited : checkOrder ast base = some order) (data : Data c order) :
    Matches c (fun _ => 0) := by
  have perm := (complete_rows parsed visited data).2
  obtain ⟨_,_,start,onlineRows,rows⟩ := data
  refine ⟨fun s _ => perm.filter _,start,onlineRows,?_⟩
  intro r hr
  obtain ⟨seen,choice,t⟩ := rows r hr
  obtain ⟨src,dests⟩ := targets (g := c.graphs) t
  exact ⟨t.1,seen,choice,factors t,src,dests,t.2.2.2.1⟩

private theorem identify {code : Nat} {reason : Failure} :
    view (fun _ => 0) code = fault reason ↔ code = fault reason := by
  by_cases even : code % 2 = 0
  · simp only [view, even, if_true, live, fault]; omega
  · simp [view,even]

-- Distinguish all fault categories, including the synthetic deadlock edge.
-- The graph on the right consists exclusively of the online report.
theorem report (parsed : readProjected m ast base online = some c)
    (visited : checkOrder ast base = some order)
    (published : AriaPublication.check ast base online = true)
    (acyclic : AriaCommitRank.replay [] c.graphs.rows = true)
    (data : Data c order) :
    (AriaLocalEvidence.certify m ast base online (fun _ => 0)).isSome = true ∧
    (∀ s, s ∈ order ↔ Path (Erase (graph c.ref)) (.live 0) (.live s)) ∧
    c.emitted.Perm (edgesOf c.states c.ref) ∧
    (∀ r ∈ c.graphs.rows,
      CommitValid c.graphs.full c.graphs.raw (fun _ => 0) c.graphs.rank r) ∧
    ∀ reason : Failure,
      Path (Erase (graph c.ref)) (.live 0) (.observed reason) ↔
      Path (Erase (step c.graphs.raw)) 0 (fault reason) := by
  obtain ⟨_,run⟩ := replay_scans acyclic
  have localOK := table_matches parsed visited data
  obtain ⟨valid,preserve⟩ := scans_preserve parsed published run localOK
  obtain ⟨visits,perm⟩ := complete_rows parsed visited data
  rw [built_graph parsed] at perm
  refine ⟨scans_certify parsed published run localOK,visits,perm,valid,?_⟩
  intro reason
  have same := preserve (fun code => code = fault reason)
  constructor
  · intro h
    obtain ⟨_,path,eq⟩ := same.mp ⟨.observed reason,h,view_fault _ _⟩
    exact (identify.mp eq) ▸ path
  · intro h
    obtain ⟨v,path,eq⟩ := same.mpr ⟨fault reason,h,view_fault _ _⟩
    have eqv : v = .observed reason := encode_injective (identify.mp eq)
    exact eqv ▸ path

#print axioms complete_rows
#print axioms report

-- An unpadded trace contains real dispatches only. Record both the
-- action label and the observation after each step.
abbrev Events := List (Nat × Nat)
abbrev observe := view (fun _ => 0)

inductive Omitted (es : List Edge) (pick : List Nat) (start : Nat) :
    Events → Nat → Prop where
  | nil : Omitted es pick start [] start
  | snoc {xs s a t} : Omitted es pick start xs s → a ∉ pick →
      (s,a,t) ∈ es → Omitted es pick start (xs ++ [(a,observe t)]) t

private theorem reaches {xs t} (path : Omitted full r.chosen r.source xs t) :
    t ∈ (synth full r).env := by
  apply (region_exact ..).mpr
  induction path with
  | nil => exact .refl _
  | snoc _ skip e ih => exact .snoc ih skip (List.mem_append_left _ e)

private theorem live_source (parsed : readProjected m ast base online = some c)
    {s a t} (e : (s,a,t) ∈ c.graphs.full) : s % 2 = 0 := by
  rw [built_graph parsed] at e
  obtain ⟨x,_,row⟩ := List.mem_flatMap.mp e
  obtain ⟨_,_,eq⟩ := List.mem_map.mp row
  have h : live x = s := congrArg Prod.fst eq
  unfold live at h
  omega

private theorem real_step {s a t} (even : s % 2 = 0) (e : (s,a,t) ∈ padded full full) :
    (s,a,t) ∈ full := by
  rcases List.mem_append.mp e with real | loop
  · exact real
  obtain ⟨f,mem,h⟩ := List.mem_flatMap.mp loop
  obtain ⟨_,_,eq⟩ := List.mem_map.mp h
  have src : f = s := congrArg Prod.fst eq
  simp [auditVertices] at mem
  obtain ⟨_,_,_⟩ := mem
  omega

-- The same branch moves across the whole prefix, preserving every action,
-- every intermediate observation and the exact final fault, if any.
theorem transport (parsed : readProjected m ast base online = some c)
    (ok : Tables c.graphs.full r) {b} (hb : b ∈ (synth c.graphs.full r).branches)
    {xs t} (path : Omitted c.graphs.full r.chosen r.source xs t) :
    Omitted c.graphs.full r.chosen (b.2 r.source) xs (b.2 t) := by
  induction path with
  | nil => exact .nil
  | @snoc xs s a t prev skip edge ih =>
    have hs := reaches (r := r) prev
    have out := outside hs (List.mem_append_left _ edge) skip
    have ht := reaches (r := r) (.snoc prev skip edge)
    have same : observe t = observe (b.2 t) := silent ok ht hb
    have even := live_source parsed edge
    have eq := silent ok hs hb
    have activeSource : b.2 s % 2 = 0 := by
      by_cases h : b.2 s % 2 = 0
      · exact h
      simp [view,even,h,live] at eq
      omega
    have lifted := (ok.2.2.2.2.2.2 _ out b hb).1
    rw [same]
    exact .snoc ih skip (real_step activeSource lifted)

-- Every late selected outcome has a retained first step and a replay
-- reaching that exact outcome. Neither path uses artificial fault loops.
theorem reorder (parsed : readProjected m ast base online = some c)
    (visited : checkOrder ast base = some order)
    (published : AriaPublication.check ast base online = true)
    (acyclic : AriaCommitRank.replay [] c.graphs.rows = true)
    (data : Data c order) (hr : r ∈ c.graphs.rows)
    {xs s a t} (path : Omitted c.graphs.full r.chosen r.source xs s)
    (pick : a ∈ r.chosen) (late : (s,a,t) ∈ c.graphs.full) :
    observe s = observe t ∧ ∃ u, (r.source,a,u) ∈ c.graphs.raw ∧
      observe r.source = observe u ∧ Omitted c.graphs.full r.chosen u xs t := by
  have ok := (data.2.2.2.2 r hr).2.2
  have valid := (report parsed visited published acyclic data).2.2.2.1 r hr
  have hs := reaches (r := r) path
  have mem : (s,a,t) ∈ active (padded c.graphs.full c.graphs.full) r s :=
    List.mem_filter.mpr ⟨outgoing_exact.mpr (List.mem_append_left _ late),
      List.contains_iff.mpr pick⟩
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp ((ok.2.2.2.2.2.1 s hs).1 _ mem)
  obtain ⟨ha,ht⟩ : b.1 = a ∧ b.2 s = t := by simpa [synth] using eq
  subst a t
  have root := (region_exact c.graphs.full r r.source).mpr (.refl _)
  have first := real_step ok.1 (((factors ok).2.2.2.2.2 _ root).2 _ hb).1
  exact ⟨silent ok hs hb,_,(valid.2.2 pick first).1,silent ok root hb,transport parsed ok hb path⟩

#print axioms transport
#print axioms reorder

-- The proof fields are erased. A failed parse or a failed comparison has no
-- witness. In particular, no completed graph or replacement trace is used.
structure Witness (m : Methods) (ast base online : String) where
  capture : Capture
  visits : List Nat
  parsed : readProjected m ast base online = some capture
  visited : checkOrder ast base = some visits
  published : AriaPublication.check ast base online = true
  acyclic : AriaCommitRank.replay [] capture.graphs.rows = true
  data : Data capture visits

def audit (m : Methods) (ast base online : String) : Option (Witness m ast base online) :=
  match p : readProjected m ast base online with
  | none => none
  | some capture =>
    match v : checkOrder ast base with
    | none => none
    | some visits =>
      if pub : AriaPublication.check ast base online = true then
        if dag : AriaCommitRank.replay [] capture.graphs.rows = true then
          if data : Data capture visits then some ⟨capture,visits,p,v,pub,dag,data⟩
          else none
        else none
      else none

theorem audit_exact :
    (audit m ast base online).isSome = true ↔ Nonempty (Witness m ast base online) := by
  constructor
  · intro ok
    exact ⟨(audit m ast base online).get ok⟩
  · rintro ⟨⟨c,xs,p,v,pub,dag,data⟩⟩
    unfold audit
    split
    · simp_all
    · rename_i c' hc
      obtain rfl := Option.some.inj (p.symm.trans hc)
      split
      · simp_all
      · rename_i xs' hx
        obtain rfl := Option.some.inj (v.symm.trans hx)
        simp [pub,dag,data]

noncomputable def Witness.guarantee (w : Witness m ast base online) :=
  report w.parsed w.visited w.published w.acyclic w.data

theorem Witness.reorder (w : Witness m ast base online) (hr : r ∈ w.capture.graphs.rows)
    {xs s a t} (path : Omitted w.capture.graphs.full r.chosen r.source xs s)
    (pick : a ∈ r.chosen) (late : (s,a,t) ∈ w.capture.graphs.full) :
    observe s = observe t ∧ ∃ u, (r.source,a,u) ∈ w.capture.graphs.raw ∧
      observe r.source = observe u ∧ Omitted w.capture.graphs.full r.chosen u xs t :=
  AriaReport.reorder w.parsed w.visited w.published w.acyclic w.data hr path pick late

-- The initializer pass uses the same ready messages, ordered expansion
-- and branch boundaries as both decoded traces. It reuses the checked
-- decision and observation evidence for that very expansion.
theorem Witness.staged (w : Witness m ast base online) {code : String}
    (pin : code = AriaInitializer.listing AriaInitializer.method) (render : Rendering) :
    ∃ ready widths,
      @stagedModel AriaJournalPrimitives.cpp code render ast (rowBudget (trace base)) =
        some (w.capture.states,ready,w.capture.ref) ∧
      @stagedWidths AriaJournalPrimitives.cpp code render ast (rowBudget (trace base)) =
        some widths ∧
      w.capture.emitted.Perm (edgesOf w.capture.states w.capture.ref) ∧
      (∀ row ∈ w.capture.graphs.rows,
        CommitValid w.capture.graphs.full w.capture.graphs.raw (fun _ => 0)
          w.capture.graphs.rank row) ∧
      ∀ reason : Failure,
        Path (Erase (graph w.capture.ref)) (.live 0) (.observed reason) ↔
        Path (Erase (step w.capture.graphs.raw)) 0 (fault reason) := by
  obtain ⟨modelEq,widthEq⟩ := staged_program_exact pin render
  rw [modelEq,widthEq]
  obtain ⟨ready,widths,_,_,built,branches,_⟩ := native_rows w.parsed
  exact ⟨ready,widths,built,branches,w.guarantee.2.2⟩

#print axioms Witness.staged
#print axioms audit_exact
#print axioms Witness.guarantee
#print axioms Witness.reorder
end AriaReport
