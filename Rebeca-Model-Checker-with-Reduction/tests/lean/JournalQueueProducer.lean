import JournalReport

namespace AriaQueueProducer
open AriaTimedJournalProof AriaPathCoverage AriaFaultAuditCertificate AriaWorklist
open AriaNativeReplay AriaJournalJavaArraySend AriaFinitePor AriaProjection AriaScopes
open AriaAutomaticFrames AriaReport AriaLocalEvidence AriaOnlineCommitCertificate

-- Project only successful attempts into the queue. The audit stream itself
-- retains duplicate outcomes and faults. No order constraint on priority ties.
def discovered (es : List Edge) : List Nat :=
  es.filterMap fun e => if e.2.2 % 2 = 0 then some (e.2.2 / 2) else none

def push (done pending : List Nat) (s : Nat) (es : List Edge) :=
  ((pending ++ discovered es).filter (fun t => decide (t ∉ s::done))).eraseDups

-- A prefix of pops and publications. No final empty-queue premise.
inductive Pops (emit : Nat → List Edge) :
    List Nat → List Nat → List Nat → Prop where
  | stop : Pops emit done pending []
  | pop : s ∈ pending → Pops emit (s::done) (push done pending s (emit s)) rest →
      Pops emit done pending (s::rest)

def Rows (states : List Nat) (ref : Expansion Nat) (emit : Nat → List Edge) :=
  ∀ s ∈ states, (emit s).Perm (row ref s)

def Closed (states : List Nat) (ref : Expansion Nat) :=
  ∀ s ∈ states, ∀ a t, (a,.advance t) ∈ ref s → t ∈ states

variable {states done pending order : List Nat} {ref : Expansion Nat} {emit : Nat → List Edge}

private theorem successors_exact {s t : Nat} (same : (emit s).Perm (row ref s)) :
    t ∈ discovered (emit s) ↔ ∃ a, (a,.advance t) ∈ ref s := by
  simp only [discovered,List.mem_filterMap,same.mem_iff,row,List.mem_map]
  constructor
  · rintro ⟨e,⟨⟨a,o⟩,h,rfl⟩,dst⟩
    cases o with
    | fault f => simp [target,fault] at dst
    | advance u =>
      have eq : u = t := by
        simp [target,live] at dst
        omega
      exact ⟨a,eq ▸ h⟩
  · rintro ⟨a,h⟩
    exact ⟨_,⟨(a,.advance t),h,rfl⟩, by simp [target,live]⟩

private theorem push_exact {s t : Nat} (same : (emit s).Perm (row ref s)) :
    t ∈ push done pending s (emit s) ↔
    (t ∈ pending ∨ ∃ a, (a,.advance t) ∈ ref s) ∧ t ∉ s::done := by
  simp only [push,mem_unique,List.mem_filter,List.mem_append,successors_exact same,decide_eq_true_eq]

def Safe (states done pending : List Nat) :=
  ∀ s ∈ pending, s ∈ states ∧ s ∉ done

private theorem safe_push (closed : Closed states ref) (same : Rows states ref emit)
    (safe : Safe states done pending) (pick : s ∈ pending) :
    Safe states (s::done) (push done pending s (emit s)) := by
  intro t ht
  have hs := (safe s pick).1
  obtain ⟨h,fresh⟩ := (push_exact (same s hs)).mp ht
  refine ⟨?_,fresh⟩
  rcases h with prior | ⟨a,e⟩
  · exact (safe _ prior).1
  · exact closed s hs a t e

theorem unique_pops (closed : Closed states ref) (same : Rows states ref emit)
    (safe : Safe states done pending) (run : Pops emit done pending order) :
    order.Nodup ∧ ∀ s ∈ order, s ∈ states ∧ s ∉ done := by
  induction run with
  | stop => simp
  | @pop pending s done tail hs _ ih =>
    obtain ⟨nd,rest⟩ := ih (safe_push closed same safe hs)
    refine ⟨List.nodup_cons.mpr ⟨fun h => (rest s h).2 (by simp),nd⟩,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | mem
    · exact safe _ hs
    · exact ⟨(rest _ mem).1,fun h => (rest _ mem).2 (by simp [h])⟩

-- For a finite inventory, an injective inclusion of equal or greater
-- length is a permutation. Removing one hit at a time handles a target
-- list whose uniqueness is not known yet.
private theorem embed {xs ys : List Nat} (nd : xs.Nodup) (inc : xs ⊆ ys) :
    ∃ rest, ys.Perm (xs ++ rest) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,.refl _⟩
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hit : x ∈ ys := inc (by simp)
    obtain ⟨rest,h⟩ := ih (ys := ys.erase x) tail (by
      intro t ht
      have ne : t ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (inc (by simp [ht])))
    exact ⟨rest,(List.perm_cons_erase hit).trans (h.cons x)⟩

private theorem inventory (unique : order.Nodup) (inc : order ⊆ states)
    (enough : states.length ≤ order.length) : order.Perm states := by
  obtain ⟨rest,h⟩ := embed unique inc
  have len := h.length_eq
  rw [List.length_append] at len
  have e : rest = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [e] using h.symm

-- Even a prefix need not assume an empty final frontier. A complete
-- inventory and freshness force it. Replay moves the next native pop
-- to the head only when it has already been discovered.
private theorem replay (closed : Closed states ref) (same : Rows states ref emit)
    (safe : Safe states done pending) (run : Pops emit done pending order)
    (all : ∀ t ∈ states, t ∈ done ∨ t ∈ order)
    (q : List Nat) (members : ∀ t, t ∈ q ↔ t ∈ pending)
    (front : ∀ s rest, order = s::rest → ∃ qs, q = s::qs) :
    replayQueue ref order done q = true := by
  induction run generalizing q with
  | stop =>
    cases q with
    | nil => rfl
    | cons a l =>
      have h := safe a ((members a).mp (by simp))
      exact (h.2 ((all a h.1).resolve_right (by simp))).elim
  | @pop pending s done rest pick run ih =>
    obtain ⟨qs,rfl⟩ := front s rest rfl
    rw [replayQueue,Bool.and_eq_true]
    refine ⟨by simp,ih (safe_push closed same safe pick) ?_ _ ?_ ?_⟩
    · intro t ht
      have h := all t ht
      simp only [List.mem_cons] at h ⊢
      exact h.elim (fun a => .inl (.inr a)) (fun b => b.elim (fun e => .inl (.inl e)) .inr)
    · intro t
      rw [queued,push_exact (same s (safe s pick).1),← members]
      by_cases eq : t = s <;> simp [eq]
    · intro t tail he
      subst rest
      have hit : t ∈ push done pending s (emit s) := by cases run; assumption
      obtain ⟨old,ne⟩ := (push_exact (same s (safe s pick).1)).mp hit
      have present : t ∈ enqueue ref s done qs (t::tail) := by
        refine queued.mpr ⟨old.imp_left ?_,ne⟩
        intro h
        exact (List.mem_cons.mp ((members t).mpr h)).resolve_left (fun e => ne (by simp [e]))
      unfold enqueue at present ⊢
      rw [(reordered _ _).mem_iff] at present
      rw [AriaWorklist.reorder,if_pos present]
      exact ⟨_,rfl⟩

#print axioms unique_pops

private theorem local_row (same : Rows states ref emit) (sub : order ⊆ states)
    (nd : order.Nodup) (s : Nat) :
    localEdges (order.flatMap emit) s = if s ∈ order then emit s else [] := by
  induction order with
  | nil => simp [localEdges]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have rest := ih (fun _ h => sub (by simp [h])) tail
    have src : ∀ e ∈ emit x, e.1 = live x := by
      intro e h
      obtain ⟨⟨a,o⟩,_,rfl⟩ := List.mem_map.mp ((same x (sub (by simp))).mem_iff.mp h)
      rfl
    unfold localEdges at rest ⊢
    rw [List.flatMap_cons,List.filter_append,rest]
    by_cases eq : s = x
    · subst s
      rw [List.filter_eq_self.mpr (fun e he => beq_iff_eq.mpr (src e he))]
      simp [fresh]
    · have no : ∀ e ∈ emit x, ¬(e.1 == live s) = true := by
        intro e he h
        have := (src e he).symm.trans (beq_iff_eq.mp h)
        unfold live at this
        omega
      rw [List.filter_eq_nil_iff.mpr no]
      simp [eq]

private theorem map_size {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases a : f x with
    | none => simp [a] at h
    | some y =>
      cases b : xs.mapM f with
      | none => simp [a,b] at h
      | some zs =>
        simp [a,b] at h
        subst ys
        simp [ih _ b]

theorem finite {ast : String} {fuel : Nat}
    (built : model ast fuel = some (states,ready,ref)) : 0 ∈ states ∧ Closed states ref := by
  obtain ⟨zero,closed⟩ := model_closed built
  refine ⟨zero,?_⟩
  intro s hs a t h
  have hit := closed (live s,a,live t) (List.mem_flatMap.mpr
    ⟨s,hs,List.mem_map.mpr ⟨(a,.advance t),h,rfl⟩⟩)
  simp only [auditVertices,List.mem_append,List.mem_map,live] at hit
  rcases hit with ⟨v,hv,eq⟩ | ⟨v,_,eq⟩
  · exact (show v = t by omega) ▸ hv
  · omega

-- Use the registry of assigned IDs to count pops. No assumption about
-- visit order, edge order, or completion of the final frontier is needed.
theorem full_report {ast base : String} {widths native}
    (built : model ast (rowBudget (trace base)) = some (states,ready,ref))
    (branch : branchWidths ast (rowBudget (trace base)) = some widths)
    (decoded : reconstruct widths false ready (edgesOf states ref) (trace base) =
      some (native,order.flatMap emit))
    (registered : covers states native = true)
    (names : visitOrder native = some order)
    (same : Rows states ref emit) (run : Pops emit [] [0] order) :
    checkOrder ast base = some order ∧ order.Perm states ∧
      order.flatMap (localEdges (order.flatMap emit)) = order.flatMap emit ∧
      (order.flatMap emit).Perm (edgesOf states ref) := by
  obtain ⟨start,closed⟩ := finite built
  have safe : Safe states [] [0] := by
    intro s h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨start,by simp⟩
  obtain ⟨nd,used⟩ := unique_pops closed same safe run
  have inc : order ⊆ states := fun s h => (used s h).1
  have bound : states.length ≤ order.length := by
    have all : states ⊆ native.ids.map Prod.snd :=
      fun s hs => List.contains_iff.mp (List.all_eq_true.mp registered s hs)
    obtain ⟨rest,h⟩ := embed (model_ids_distinct built) all
    have n := h.length_eq
    rw [List.length_map,List.length_append,(reconstructed decoded).2.1] at n
    have k := map_size _ _ _ (show native.sources.reverse.mapM
      (fun src => native.ids.lookup src) = some order from names)
    rw [List.length_reverse] at k
    omega
  have perm := inventory nd inc bound
  have ok := replay closed same safe run (fun _ h => .inr (perm.mem_iff.mpr h)) [0]
    (fun _ => Iff.rfl) (by
      intro s rest eq
      subst order
      cases run with
      | pop h _ => exact ⟨[],by rw [List.mem_singleton.mp h]⟩)
  have rows : ∀ s ∈ order, localEdges (order.flatMap emit) s = emit s := by
    intro s hs
    rw [local_row same inc nd,if_pos hs]
  have good : (order.all fun s => decide
      ((localEdges (order.flatMap emit) s).Perm (row ref s))) = true :=
    List.all_eq_true.mpr fun s hs => decide_eq_true (by rw [rows s hs]; exact same s (inc hs))
  refine ⟨?_,perm,?_,rows_exact perm (fun s h => same s (inc h))⟩
  · simp only [checkOrder,built,branch,decoded,names,ok,good,guard,↓reduceIte,
      bind_pure_comp,Option.bind_some,Bind.bind,Option.bind,Pure.pure]
  · exact congrArg List.flatten (List.map_congr_left rows)

#print axioms full_report

-- Pick an arbitrary priority order over the currently pending IDs.
-- Expansion uses the producer's rows, not the reference expansion.
abbrev Schedule := List Nat → List Nat → List Nat

def drive (sched : Schedule) (emit : Nat → List Edge) :
    Nat → List Nat → List Nat → Option (List Nat)
  | _, _, [] => some []
  | 0, _, _::_ => none
  | fuel+1, done, s::q =>
    let next := push done (s::q) s (emit s)
    (drive sched emit fuel (s::done)
      (AriaWorklist.reorder (sched (s::done) next) next)).map (s :: ·)

private theorem pops_ext (pops : Pops emit done pending order)
    (mem : ∀ {s}, s ∈ pending ↔ s ∈ other) : Pops emit done other order := by
  induction pops generalizing other with
  | stop => exact .stop
  | pop pick _ ih =>
    refine .pop (mem.mp pick) (ih ?_)
    intro s
    simp only [push,mem_unique,List.mem_filter,List.mem_append,mem]

-- A new ID is spent once per expansion, regardless of parallel messages,
-- cycles, duplicate successors, faults or the priority ordering.
private theorem total (sched : Schedule) (closed : Closed states ref)
    (same : Rows states ref emit) (safe : Safe states done pending)
    (left : List Nat) (fresh : ∀ s ∈ states, s ∉ done → s ∈ left)
    (fuel : Nat) (enough : left.length ≤ fuel) :
    ∃ xs, drive sched emit fuel done pending = some xs ∧
      Pops emit done pending xs ∧ Drain ref done pending (xs.reverse ++ done) := by
  induction fuel generalizing left done pending with
  | zero =>
    cases pending with
    | nil => exact ⟨[],rfl,.stop,.stop⟩
    | cons s q =>
      have hs := safe s (by simp)
      have := List.length_pos_of_mem (fresh _ hs.1 hs.2)
      omega
  | succ fuel ih =>
    cases pending with
    | nil => exact ⟨[],rfl,.stop,.stop⟩
    | cons s q =>
      have hs := safe s (by simp)
      have hit := fresh s hs.1 hs.2
      let next := push done (s::q) s (emit s)
      let rest := AriaWorklist.reorder (sched (s::done) next) next
      have eq : rest.Perm next := reordered _ _
      have inv := safe_push closed same safe (show s ∈ s::q by simp)
      have later : Safe states (s::done) rest :=
        fun t h => inv t (eq.mem_iff.mp h)
      obtain ⟨xs,run,pops,drain⟩ := ih later (left.erase s) (by
        intro t ht notDone
        simp only [List.mem_cons,not_or] at notDone
        exact (List.mem_erase_of_ne notDone.1).mpr (fresh _ ht notDone.2))
        (by rw [List.length_erase_of_mem hit]; omega)
      refine ⟨s::xs,?_,.pop (by simp) ?_,?_⟩
      · rw [drive]
        change (drive sched emit fuel (s::done) rest).map _ = _
        rw [run]; rfl
      · change Pops emit (s::done) next xs
        exact pops_ext pops eq.mem_iff
      · rw [List.reverse_cons,List.append_assoc,List.singleton_append]
        refine .pop ?_ ?_ drain
        · intro t h
          by_cases old : t ∈ s::done
          · exact .inl old
          exact .inr (eq.mem_iff.mpr ((push_exact (same s hs.1)).mpr
            ⟨.inl (List.mem_cons_of_mem _ h),old⟩))
        · intro a t h
          by_cases old : t ∈ s::done
          · exact .inl old
          exact .inr (eq.mem_iff.mpr ((push_exact (same s hs.1)).mpr ⟨.inr ⟨a,h⟩,old⟩))


-- The path theorem makes no assumption that the registry is complete,
-- that replay succeeded, or that a certificate was issued.
theorem worklist_total {ast : String} {fuel : Nat}
    (built : model ast fuel = some (states,ready,ref))
    (same : Rows states ref emit) (sched : Schedule) :
    ∃ xs, drive sched emit states.length [] [0] = some xs ∧
      Pops emit [] [0] xs ∧ xs.Nodup ∧
      ∀ events, Run id (step (xs.flatMap emit)) (live 0) events ↔
        Run encode (graph ref) (.live 0) events := by
  obtain ⟨start,closed⟩ := finite built
  have safe : Safe states [] [0] := by simpa [Safe]
  obtain ⟨xs,ok,pops,drain⟩ :=
    total sched closed same safe states (fun _ h _ => h) states.length (Nat.le_refl _)
  obtain ⟨nd,inc⟩ := unique_pops closed same safe pops
  rw [List.append_nil] at drain
  have perm := List.Perm.flatMap_right emit (List.reverse_perm (l := xs))
  refine ⟨xs,ok,pops,nd,?_⟩
  intro events
  have sameStep : step (xs.flatMap emit) = step (xs.reverse.flatMap emit) := by
    funext x a y
    exact propext perm.mem_iff.symm
  rw [sameStep]
  exact drained_paths drain (fun s h => same _ (inc _ (List.mem_reverse.mp h)).1) events

#print axioms worklist_total

def recordedOrder (xs : List Nat) : Schedule := fun done _ => xs.drop done.length

-- The scanner supplies the visit list and the actual per-state rows.
-- Matching drive cannot synthesize a missing edge: every edge comes
-- from the recorded rows, and concatenating them must recover the log.
theorem order_produced {ast : String} {fuel : Nat}
    (built : model ast fuel = some (states,ready,ref))
    (same : Rows states ref emit)
    (picks : drive (recordedOrder order) emit states.length [] [0] = some order) :
    Pops emit [] [0] order := by
  obtain ⟨xs,h,pops,_⟩ := worklist_total built same (recordedOrder order)
  exact Option.some.inj (h.symm.trans picks) ▸ pops

-- Split the actual edge stream once, by the arity of each visited row.
-- Only a discovered, unexpanded ID may be popped. Edge order within a
-- row is immaterial, but multiplicities and terminal failures are exact.
def scanRows (ref : Expansion Nat) :
    List Nat → List Nat → List Nat → List Edge → Bool
  | [], _, _, es => es.isEmpty
  | s::rest, done, pending, es =>
    let n := (row ref s).length
    let block := es.take n
    pending.contains s && decide (block.Perm (row ref s)) &&
      scanRows ref rest (s::done) (push done pending s block) (es.drop n)

private theorem pops_congr {other : Nat → List Edge} (h : Pops emit done pending order)
    (eq : ∀ s ∈ order, emit s = other s) : Pops other done pending order := by
  induction h with
  | stop => exact .stop
  | @pop _ s _ _ pick _ ih =>
    apply Pops.pop pick
    rw [← eq s (by simp)]
    exact ih fun t ht => eq t (by simp [ht])

private theorem scanned {es : List Edge} (closed : Closed states ref)
    (safe : Safe states done pending)
    (ok : scanRows ref order done pending es = true) :
    order.Nodup ∧ (∀ s ∈ order, s ∈ states ∧ s ∉ done) ∧
    ∃ out, es = order.flatMap out ∧ Rows order ref out ∧ Pops out done pending order := by
  induction order generalizing done pending es with
  | nil =>
    simp [scanRows] at ok
    exact ⟨.nil,by simp,fun _ => [],by simp [ok],by simp [Rows],.stop⟩
  | cons s rest ih =>
    simp only [scanRows,Bool.and_eq_true,List.contains_iff,decide_eq_true_eq] at ok
    obtain ⟨⟨pick,same⟩,later⟩ := ok
    let block := es.take (row ref s).length
    have hs := safe s pick
    have next : Safe states (s::done) (push done pending s block) := by
      intro t ht
      obtain ⟨old,fresh⟩ := (push_exact (emit := fun _ => block) same).mp ht
      refine ⟨?_,fresh⟩
      rcases old with prior | ⟨a,h⟩
      · exact (safe t prior).1
      · exact closed s hs.1 a t h
    obtain ⟨nd,used,out,eq,rows,pops⟩ := ih next later
    let more := fun t => if t = s then block else out t
    have unchanged : ∀ t ∈ rest, out t = more t := by
      intro t ht
      have ne : t ≠ s := fun e => (used t ht).2 (by simp [e])
      simp [more,ne]
    refine ⟨List.nodup_cons.mpr ⟨fun h => (used s h).2 (by simp),nd⟩,?_,more,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | mem
      · exact hs
      · exact ⟨(used t mem).1,fun h => (used t mem).2 (by simp [h])⟩
    · have head : more s = block := if_pos rfl
      rw [List.flatMap_cons,head,← show rest.flatMap out = rest.flatMap more from
        congrArg List.flatten (List.map_congr_left unchanged),← eq]
      exact (List.take_append_drop _ _).symm
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | mem
      · simpa [more,block] using same
      · rw [← unchanged t mem]
        exact rows t mem
    · apply Pops.pop pick
      rw [show more s = block from if_pos rfl]
      exact pops_congr pops unchanged

-- Producer to checker, for every prefix. In particular a valid short
-- prefix passes this part, so stream_exact also needs its length bound.
theorem scan_complete (pops : Pops emit done pending order)
    (same : Rows order ref emit) :
    scanRows ref order done pending (order.flatMap emit) = true := by
  induction pops with
  | stop => rfl
  | @pop pending s done rest pick _ ih =>
    have eq := same s (by simp)
    have next := ih (fun t ht => same t (by simp [ht]))
    simp only [scanRows,List.flatMap_cons,← eq.length_eq,List.take_left,List.drop_left,
      List.contains_iff.mpr pick,decide_eq_true eq,Bool.true_and,next]

theorem scan_iff (closed : Closed states ref) (safe : Safe states done pending) :
    scanRows ref order done pending es = true ↔
      ∃ out, es = order.flatMap out ∧ Rows order ref out ∧ Pops out done pending order := by
  constructor
  · exact fun ok => (scanned closed safe ok).2.2
  · rintro ⟨out,rfl,rows,pops⟩
    exact scan_complete pops rows

-- No assumption of a successful scan or an accepted report. All
-- scheduler choices in drive are covered, including priority ties.
theorem produced_scan {ast : String} {fuel : Nat}
    (built : model ast fuel = some (states,ready,ref))
    (same : Rows states ref emit) (sched : Schedule) :
    ∃ xs, drive sched emit states.length [] [0] = some xs ∧
      scanRows ref xs [] [0] (xs.flatMap emit) = true ∧
      ∀ events, Run id (step (xs.flatMap emit)) (live 0) events ↔
        Run encode (graph ref) (.live 0) events := by
  obtain ⟨xs,h,pops,_,paths⟩ := worklist_total built same sched
  obtain ⟨start,closed⟩ := finite built
  have used := (unique_pops closed same (by simpa [Safe]) pops).2
  exact ⟨xs,h,scan_complete pops (fun s hs => same s (used s hs).1),paths⟩

#print axioms scan_iff
#print axioms produced_scan

private theorem drive_pops (whole : List Nat)
    (closed : Closed states ref) (same : Rows states ref emit)
    (safe : Safe states done pending) (pops : Pops emit done pending order)
    (all : ∀ s ∈ states, s ∈ done ∨ s ∈ order)
    (tail : whole.drop done.length = order) :
    drive (recordedOrder whole) emit order.length done (AriaWorklist.reorder order pending) =
      some order := by
  induction order generalizing done pending with
  | nil =>
    cases pending with
    | nil => rfl
    | cons s q =>
      have h := safe s (by simp)
      exact (h.2 ((all s h.1).resolve_right (by simp))).elim
  | cons s rest ih =>
    cases pops
    rename_i pick pops
    let front := s :: pending.erase s
    have perm : front.Perm pending := (List.perm_cons_erase pick).symm
    have safe' : Safe states done front := fun t ht => safe t (perm.mem_iff.mp ht)
    have later := safe_push closed same safe' (show s ∈ front by simp [front])
    have trail : Pops emit (s::done) (push done front s (emit s)) rest := by
      apply pops_ext pops
      intro t
      simp only [push,mem_unique,List.mem_filter,List.mem_append,perm.mem_iff]
    have suffix : whole.drop (s::done).length = rest := by
      rw [List.length_cons,← List.drop_drop,tail]
      rfl
    have next := ih later trail (by
      intro t ht
      have h := all t ht
      simp only [List.mem_cons] at h ⊢
      exact h.elim (fun a => .inl (.inr a)) (fun b => b.elim (fun e => .inl (.inl e)) .inr)) suffix
    rw [AriaWorklist.reorder,if_pos pick,List.length_cons,drive]
    simp only [recordedOrder,suffix]
    exact congrArg (Option.map (s :: ·)) next

private theorem registry {entries : List (String × Nat)} {keys : List String}
    (ok : keys.mapM (fun key => entries.lookup key) = some order) :
    order ⊆ entries.map Prod.snd := by
  induction keys generalizing order with
  | nil => simp at ok; simp [ok]
  | cons k ks ih =>
    rw [List.mapM_cons] at ok
    cases a : entries.lookup k with
    | none => simp [a] at ok
    | some n =>
      cases b : ks.mapM (fun key => entries.lookup key) with
      | none => simp [a,b] at ok
      | some rest =>
        simp [a,b] at ok
        subst order
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp a
          simp [eq]
        · exact ih b h

theorem stream_exact {ast : String} {fuel : Nat} {native : Trace} {es : List Edge}
    (built : model ast fuel = some (states,ready,ref))
    (names : visitOrder native = some order)
    (enough : states.length ≤ order.length)
    (ok : scanRows ref order [] [0] es = true) :
    covers states native = true ∧
    es = order.flatMap (localEdges es) ∧ Rows states ref (localEdges es) ∧
    drive (recordedOrder order) (localEdges es) states.length [] [0] = some order := by
  obtain ⟨start,closed⟩ := finite built
  have safe : Safe states [] [0] := by simpa [Safe]
  obtain ⟨nd,used,out,eq,rows,pops⟩ := scanned closed safe ok
  have inc : order ⊆ states := fun t h => (used t h).1
  have perm := inventory nd inc enough
  have same : Rows states ref out := fun t h => rows t (perm.mem_iff.mpr h)
  have get : ∀ t ∈ order, out t = localEdges es t := by
    intro t ht
    rw [eq,local_row same inc nd,if_pos ht]
  have real : Rows states ref (localEdges es) := by
    intro t h
    rw [← get t (perm.mem_iff.mpr h)]
    exact same t h
  refine ⟨?_,eq.trans (congrArg List.flatten (List.map_congr_left get)),real,?_⟩
  · apply List.all_eq_true.mpr
    intro t ht
    apply List.contains_iff.mpr
    exact registry (entries := native.ids) (keys := native.sources.reverse) names
      (perm.mem_iff.mpr ht)
  · have run := drive_pops order closed real safe (pops_congr pops get)
      (fun t ht => .inr (perm.mem_iff.mpr ht)) (by simp)
    rw [perm.length_eq] at run
    cases order with
    | nil => exact (List.not_mem_nil (perm.mem_iff.mpr start)).elim
    | cons s rest =>
      have root : s = 0 := by cases pops; exact List.mem_singleton.mp (by assumption)
      subst s
      exact run

#print axioms stream_exact

-- Native boundaries below are explicit. The parameters do not include
-- a successful call to audit, checkOrder, readProjected or certify.
structure Inputs (ast base online : String) where
  ids : List Nat
  ready : Nat → List AriaJournalReadyFrames.Frame
  expansion : Expansion Nat
  widths : Nat → Nat → List Nat
  baseline : Trace
  journal : Trace
  visits : List Nat
  emit : Nat → List Edge
  raw : List Edge

variable {ast base online : String} {m : Methods}

def Inputs.capture (x : Inputs ast base online) : Capture :=
  ⟨x.ids,x.expansion,x.visits.flatMap x.emit,
    ⟨edgesOf x.ids x.expansion,x.raw,x.journal.rows⟩⟩

structure LocalRun (m : Methods) (x : Inputs ast base online) : Prop where
  methods : matchesMethods m = true
  bodies : (AriaSyntaxCodec.auditBodies ast).toOption.isSome = true
  fullScope : ScopeEvidence false base
  onlineScope : ScopeEvidence true online
  built : model ast (rowBudget (trace base)) = some (x.ids,x.ready,x.expansion)
  branch : branchWidths ast (rowBudget (trace base)) = some x.widths
  fullDecode : reconstruct x.widths false x.ready x.capture.graphs.full (trace base) =
    some (x.baseline,x.visits.flatMap x.emit)
  onlineDecode : reconstruct x.widths true x.ready x.capture.graphs.full (trace online) =
    some (x.journal,x.raw)
  registered : covers x.ids x.baseline = true
  bindings : expectedActorBindings ast = some x.baseline.bindings
  names : visitOrder x.baseline = some x.visits
  rows : Rows x.ids x.expansion x.emit
  picks : drive (recordedOrder x.visits) x.emit x.ids.length [] [0] = some x.visits
  fullEnvelope : AriaPublication.WellFormed none ((lines base).filterMap AriaPublication.record)
  onlineEnvelope : AriaPublication.WellFormed none ((lines online).filterMap AriaPublication.record)
  steps : AriaPublication.checkSteps x.journal.names online = true
  start : 0 ∈ seenOf x.raw
  execution : ∀ s ∈ seenOf x.raw, (outgoing x.raw s).Perm (scheduled x.capture.graphs s)
  commits : ∀ r ∈ x.journal.rows, r.source ∈ seenOf x.raw ∧
    decision x.capture.graphs r.source = some r ∧ Tables x.capture.graphs.full r
  scans : ∃ cover, AriaCycleProducer.Commits [] x.journal.rows cover

variable {x : Inputs ast base online}

theorem projection (h : LocalRun m x) :
    readProjected m ast base online = some x.capture := by
  rw [read_exact h.methods]
  have full := h.fullDecode
  have reduced := h.onlineDecode
  unfold Inputs.capture at full reduced
  simp [AriaAutomaticFrames.read,readWith,h.bodies,scope_exact.mpr h.fullScope,
    scope_exact.mpr h.onlineScope,h.built,h.branch,full,h.registered,h.bindings,
    reduced,Inputs.capture,guard]

theorem publication (h : LocalRun m x) :
    AriaPublication.check ast base online = true := by
  have b := AriaPublication.envelope_exact.mpr h.fullEnvelope
  have o := AriaPublication.envelope_exact.mpr h.onlineEnvelope
  have dec := h.onlineDecode
  unfold Inputs.capture at dec
  simp [AriaPublication.check,AriaPublication.completeRows,b,o,h.built,h.branch,dec,h.steps,guard]

theorem accepted (h : LocalRun m x) :
    (AriaReport.audit m ast base online).isSome = true ∧
    ∀ reason : Failure,
      AriaCond.Path (AriaPorSafety.Erase (graph x.expansion)) (.live 0) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (step x.raw)) 0 (fault reason) := by
  have pops := order_produced h.built h.rows h.picks
  obtain ⟨order,perm,grouped,_⟩ := full_report h.built h.branch h.fullDecode
    h.registered h.names h.rows pops
  obtain ⟨_,scans⟩ := h.scans
  have rank := (AriaCommitRank.replay_exact _).mpr (AriaCycleProducer.all_commits scans)
  let w : Witness m ast base online :=
    ⟨x.capture,x.visits,projection h,order,publication h,rank,
      perm,grouped,h.start,h.execution,h.commits⟩
  exact ⟨audit_exact.mpr ⟨w⟩,w.guarantee.2.2.2.2⟩

#print axioms accepted
end AriaQueueProducer
