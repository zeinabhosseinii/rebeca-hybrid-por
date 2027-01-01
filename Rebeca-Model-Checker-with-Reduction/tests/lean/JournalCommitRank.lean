import JournalLocalEvidence
import JournalCycleProducer

namespace AriaCommitRank
open AriaCond AriaOnlineCommitCertificate AriaJournalTranscriptProducer
open AriaJournalCycleWitness AriaAutomaticFrames AriaCycleProducer

private def next (rs : List Row) (s : Nat) :=
  (rs.filter (fun r => r.source == s)).flatMap Row.targets

private theorem arc {rs : List Row} {s t : Nat} :
    t ∈ next rs s ↔ edge (recorded rs) s t := by
  simp [next,edge,recorded,List.mem_flatMap]
  simp only [and_assoc, and_comm, and_left_comm]

private def get (table : List (Nat × Nat)) (s : Nat) :=
  ((table.find? (fun entry => entry.1 == s)).map Prod.snd).getD 0

private def best (f : Nat → Nat) (ts : List Nat) (base : Nat) :=
  ts.foldl (fun acc t => max acc (f t + 1)) base

-- Expose the iteration count of the actual commitRank table.
private def rank (rs : List Row) (vs : List Nat) (n : Nat) : Nat → Nat :=
  get (Nat.rec [] (fun _ prev =>
    (vs.map fun s => (s,next rs s)).map fun (s,ts) => (s,best (get prev) ts 0)) n)

private theorem lookup (f : Nat → Nat) (vs : List Nat) (s : Nat) (h : s ∈ vs) :
    get (vs.map fun v => (v, f v)) s = f s := by
  induction vs with
  | nil => contradiction
  | cons a vs ih =>
    by_cases same : a = s
    · subst a; simp [get]
    · simp only [List.mem_cons, Ne.symm same, false_or] at h
      simpa [get,List.find?_cons,same] using ih h

private theorem unroll (rs : List Row) (vs : List Nat) (n s : Nat) (h : s ∈ vs) :
    rank rs vs (n+1) s = best (rank rs vs n) (next rs s) 0 := by
  unfold rank
  simp only [Nat.rec, List.map_map, Function.comp_def]
  simpa only [rank, List.map_map, Function.comp_def] using lookup (fun v => best (rank rs vs n) (next rs v) 0) vs s h

private theorem bounds (f : Nat → Nat) (ts : List Nat) (base k : Nat) :
    best f ts base ≤ k ↔ base ≤ k ∧ ∀ t ∈ ts, f t < k := by
  induction ts generalizing base with
  | nil => simp [best]
  | cons t ts ih =>
    change best f ts (max base (f t + 1)) ≤ k ↔ _
    rw [ih]
    simp [Nat.max_le, and_assoc]
    omega

private theorem congr_best {f g : Nat → Nat} {ts : List Nat}
    (h : ∀ t ∈ ts, f t = g t) : best f ts 0 = best g ts 0 := by
  have e : ts.map f = ts.map g := List.map_congr_left h
  simpa only [List.foldl_map,best] using
    congrArg (fun xs => List.foldl (fun acc t : Nat => max acc (t+1)) 0 xs) e

variable {rs : List Row} {vs : List Nat}
private def Listed (rs : List Row) (vs : List Nat) :=
  ∀ s t, edge (recorded rs) s t → s ∈ vs ∧ t ∈ vs

private theorem bounded (listed : Listed rs vs) (n : Nat) (s : Nat) (hs : s ∈ vs) :
    rank rs vs n s ≤ n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [unroll _ _ _ _ hs, bounds]
    exact ⟨Nat.zero_le _,fun t h => Nat.lt_succ_of_le (ih t (listed s t (arc.mp h)).2)⟩

-- A path below t cannot revisit s after a partial edge s → t. Removing
-- s leaves enough iterations to stabilize the table for every such t.
private theorem stable (listed : Listed rs vs) (acyclic : AriaCycle.Acyclic (edge (recorded rs)))
    (n s : Nat) (hs : s ∈ vs) (left : List Nat) (limit : left.length ≤ n)
    (reach : ∀ v, Path (edge (recorded rs)) s v → v ∈ left) :
    rank rs vs (n+1) s = rank rs vs n s := by
  have here := reach s (.refl _)
  induction n generalizing s left with
  | zero => have := List.length_pos_of_mem here; omega
  | succ n ih =>
    rw [unroll _ _ (n+1) _ hs, unroll _ _ n _ hs]
    apply congr_best
    intro t ht
    have e := arc.mp ht
    have keep : ∀ v, Path (edge (recorded rs)) t v → v ∈ left.erase s := by
      intro v p
      have ne : v ≠ s := by rintro rfl; exact acyclic _ _ e p
      exact (List.mem_erase_of_ne ne).mpr (reach v (.cons e p))
    exact ih t (listed s t e).2 (left.erase s)
      (by rw [List.length_erase_of_mem here]; omega) keep (keep t (.refl _))


private theorem decreases (listed : Listed rs vs) (acyclic : AriaCycle.Acyclic (edge (recorded rs)))
    {s t : Nat} (e : edge (recorded rs) s t) :
    min vs.length (commitRank rs vs t) < min vs.length (commitRank rs vs s) := by
  obtain ⟨hs,ht⟩ := listed s t e
  have reach : ∀ v, Path (edge (recorded rs)) s v → v ∈ vs := by
    intro v p
    clear e
    induction p with
    | refl => exact hs
    | cons a _ ih => exact ih (listed _ _ a).2
  have fixed := stable listed acyclic vs.length s hs vs (Nat.le_refl _) reach
  rw [unroll _ _ _ _ hs] at fixed
  have h := ((bounds (rank rs vs vs.length) (next rs s) 0 (rank rs vs vs.length s)).mp
    (Nat.le_of_eq fixed)).2 t (arc.mpr e)
  change min vs.length (rank rs vs vs.length t) < min vs.length (rank rs vs vs.length s)
  rw [Nat.min_eq_right (bounded listed _ t ht),Nat.min_eq_right (bounded listed _ s hs)]
  exact h

-- Trial scans of the old partial graph suffice. No rank is supplied by
-- the generator. Targets may be repeated and the processing order is arbitrary.
theorem scan_decreases (g : Graphs) {covers}
    (run : Commits [] g.rows covers)
    (vertices : ∀ r ∈ g.rows, r.source ∈ g.vertices ∧ ∀ t ∈ r.targets, t ∈ g.vertices)
    (r : Row) (hr : r ∈ g.rows) (t : Nat) (ht : t ∈ r.targets) :
    g.rank t < g.rank r.source := by
  apply decreases (vs := g.vertices) (rs := g.rows) _ (all_commits run)
  · exact arc.mp (List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp⟩,ht⟩)
  · intro a b h
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp (arc.mpr h)
    obtain ⟨row,eq⟩ := List.mem_filter.mp hx
    rw [← beq_iff_eq.mp eq]
    exact ⟨(vertices x row).1,(vertices x row).2 _ mem⟩

#print axioms scan_decreases

open AriaNativeReplay AriaLocalEvidence AriaFrame AriaProjection AriaFinitePor AriaFaultAuditCertificate
open AriaJournalFaultAwareAudit AriaTimedJournalProof AriaPorSafety

-- Match native target IDs with the branches synthesized from the reference.
-- These checks involve no rank and no reachability-preservation assumption.
def Matches (c : Capture) (obs : Nat → Nat) : Prop :=
  let g := c.graphs
  (∀ s ∈ (c.emitted ++ g.full).map Prod.fst,
    (AriaFinitePor.outgoing c.emitted s).Perm (AriaFinitePor.outgoing g.full s)) ∧
  0 ∈ seenOf g.raw ∧
  (∀ s ∈ seenOf g.raw, (AriaFinitePor.outgoing g.raw s).Perm (scheduled g s)) ∧
  ∀ r ∈ g.rows, r.source % 2 = 0 ∧ r.source ∈ seenOf g.raw ∧
    decision g r.source = some r ∧ Factors (synth g.full r) g.full r obs ∧
    r.source ∈ g.vertices ∧ (∀ t ∈ r.targets, t ∈ g.vertices) ∧
    ∀ b ∈ (synth g.full r).branches, b.2 r.source ∈ r.targets

set_option synthInstance.maxSize 4096 in
instance (c : Capture) (obs : Nat → Nat) : Decidable (Matches c obs) := by
  unfold Matches Factors
  infer_instance

theorem scans_local {c : Capture} {obs : Nat → Nat} {covers}
    (run : Commits [] c.graphs.rows covers) (matched : Matches c obs) :
    Local c obs := by
  obtain ⟨base,zero,online,rows⟩ := matched
  refine ⟨base,zero,online,?_⟩
  intro r hr
  obtain ⟨even,seen,chosen,factors,_,_,targets⟩ := rows r hr
  refine ⟨even,seen,chosen,factors,?_⟩
  intro b hb
  apply scan_decreases c.graphs run _ r hr _ (targets b hb)
  intro x hx
  obtain ⟨_,_,_,_,source,dest,_⟩ := rows x hx
  exact ⟨source,dest⟩

theorem scans_certify {m : Methods} {ast full online : String} {obs : Nat → Nat}
    {c : Capture} {covers} (parsed : readProjected m ast full online = some c)
    (published : AriaPublication.check ast full online = true)
    (run : Commits [] c.graphs.rows covers) (matched : Matches c obs) :
    (AriaLocalEvidence.certify m ast full online obs).isSome = true :=
  (certify_exact ..).mpr ⟨c,parsed,published,scans_local run matched⟩

theorem scans_preserve {m : Methods} {ast full online : String} {obs : Nat → Nat}
    {c : Capture} {covers} (parsed : readProjected m ast full online = some c)
    (published : AriaPublication.check ast full online = true)
    (run : Commits [] c.graphs.rows covers) (matched : Matches c obs) :
    (∀ r ∈ c.graphs.rows, CommitValid c.graphs.full c.graphs.raw obs c.graphs.rank r) ∧
    ∀ bad : Nat → Prop,
      (∃ t, Path (Erase (graph c.ref)) (.live 0) t ∧ bad (view obs (encode t))) ↔
      (∃ t, Path (Erase (step c.graphs.raw)) 0 t ∧ bad (view obs t)) := by
  obtain ⟨x,h,_,_,_,_,valid,errors⟩ := certified_sound
    (scans_certify parsed published run matched)
  have same := Option.some.inj (h.symm.trans parsed)
  subst x
  exact ⟨valid,errors⟩

#print axioms scans_certify
#print axioms scans_preserve

-- Replay closesPartialCycle from the previously committed targets only.
-- A vertex is expanded at most once. The initial pop plus one pop for
-- each old arc suffices, including duplicate arcs and visited targets.
def scan (arcs : List Arc) (src : Nat) : Nat → List Nat → List Nat → Option (List Nat)
  | _, [], visited => some visited
  | 0, _::_, _ => none
  | fuel+1, s::todo, visited =>
    if s = src then none
    else if s ∈ visited then scan arcs src fuel todo visited
    else scan arcs src fuel (AriaCycleProducer.outgoing arcs s ++ todo) (s::visited)

theorem scan_exact {arcs : List Arc} {src fuel : Nat} {todo visited final}
    (h : scan arcs src fuel todo visited = some final) :
    Scan arcs src todo visited final := by
  induction fuel generalizing todo visited with
  | zero =>
    cases todo with
    | nil => simp [scan] at h; subst final; exact .stop
    | cons => simp [scan] at h
  | succ fuel ih =>
    cases todo with
    | nil => simp [scan] at h; subst final; exact .stop
    | cons s todo =>
      rw [scan] at h
      split at h
      · contradiction
      · rename_i ne
        split at h
        · exact .skip ne (by assumption) (ih h)
        · exact .push ne (by assumption) (ih h)

def replay (arcs : List Arc) : List Row → Bool
  | [] => true
  | r::rs =>
    r.targets.all (fun t => (scan arcs r.source (arcs.length+1) [t] []).isSome) &&
      replay (arcs ++ recorded [r]) rs

theorem replay_scans {arcs : List Arc} {rs : List Row} (h : replay arcs rs = true) :
    ∃ covers, Commits arcs rs covers := by
  induction rs generalizing arcs with
  | nil => exact ⟨[],.stop⟩
  | cons r rs ih =>
    simp only [replay,Bool.and_eq_true,List.all_eq_true] at h
    obtain ⟨covers,tail⟩ := ih h.2
    let seen := fun t => (scan arcs r.source (arcs.length+1) [t] []).getD []
    refine ⟨_,.add seen ?_ tail⟩
    intro t ht
    obtain ⟨xs,e⟩ := Option.isSome_iff_exists.mp (h.1 t ht)
    unfold seen
    rw [e]
    exact .existing (scan_exact e)

#print axioms replay_scans

private def remaining (arcs : List Arc) (seen : List Nat) :=
  (arcs.filter fun e => e.1 ∉ seen).length

private theorem spend (arcs : List Arc) (seen : List Nat) (s : Nat) (fresh : s ∉ seen) :
    (AriaCycleProducer.outgoing arcs s).length + remaining arcs (s::seen) =
      remaining arcs seen := by
  unfold AriaCycleProducer.outgoing remaining
  rw [List.length_reverse,List.length_map]
  induction arcs with
  | nil => rfl
  | cons a arcs ih =>
    by_cases eq : a.1 = s
    · simp [List.filter_cons,eq,fresh] at ih ⊢
      omega
    · by_cases mem : a.1 ∈ seen <;> simp [List.filter_cons,eq,mem] at ih ⊢ <;> omega

private theorem scan_total (arcs : List Arc) (src fuel : Nat) (todo seen : List Nat)
    (enough : todo.length + remaining arcs seen ≤ fuel)
    (safe : ∀ s ∈ todo, ¬ Path (edge arcs) s src) :
    (scan arcs src fuel todo seen).isSome = true := by
  induction fuel generalizing todo seen with
  | zero =>
    cases todo with
    | nil => rfl
    | cons => simp only [List.length_cons] at enough; omega
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons s todo =>
      have no := safe s (by simp)
      have ne : s ≠ src := by rintro rfl; exact no (.refl _)
      have rest := fun v hv => safe v (List.mem_cons_of_mem s hv)
      simp only [List.length_cons] at enough
      rw [scan, if_neg ne]
      split
      · exact ih _ _ (by omega) rest
      · rename_i fresh
        apply ih
        · rw [List.length_append]
          have := spend arcs seen s fresh
          omega
        · intro t ht
          rcases List.mem_append.mp ht with head | tail
          · obtain ⟨⟨u,v⟩,mem,eq⟩ := List.mem_map.mp (List.mem_reverse.mp head)
            obtain ⟨e,srcEq⟩ := List.mem_filter.mp mem
            have start : u = s := beq_iff_eq.mp srcEq
            have stop : v = t := eq
            subst u v
            exact fun back => no (.cons e back)
          · exact rest t tail

private theorem complete (arcs : List Arc) (rs : List Row)
    (acyclic : AriaCycle.Acyclic (edge (arcs ++ recorded rs))) :
    replay arcs rs = true := by
  induction rs generalizing arcs with
  | nil => rfl
  | cons r rs ih =>
    simp only [replay,Bool.and_eq_true,List.all_eq_true]
    constructor
    · intro t ht
      apply scan_total
      · have b : remaining arcs [] ≤ arcs.length := List.length_filter_le _ _
        simp only [List.length_cons,List.length_nil]; omega
      intro s hs back
      obtain rfl := List.mem_singleton.mp hs
      have extend {a b} (p : Path (edge arcs) a b) :
          Path (edge (arcs ++ recorded (r::rs))) a b := by
        induction p with
        | refl => exact .refl _
        | cons e _ tail => exact .cons (List.mem_append_left _ e) tail
      apply acyclic _ _ _ (extend back)
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨r,by simp,List.mem_map.mpr ⟨_,ht,rfl⟩⟩)
    · apply ih
      simpa [recorded,List.append_assoc] using acyclic

theorem replay_exact (rs : List Row) :
    replay [] rs = true ↔ AriaCycle.Acyclic (edge (recorded rs)) := by
  constructor
  · intro ok
    exact all_commits (replay_scans ok).choose_spec
  · intro acyclic
    exact complete [] rs (by simpa)

#print axioms replay_exact
end AriaCommitRank
