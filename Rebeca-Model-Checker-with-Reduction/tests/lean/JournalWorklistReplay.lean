import JournalPathCoverage
namespace AriaWorklist
open AriaPathCoverage AriaTimedJournalProof AriaFinitePor AriaNativeReplay
open AriaJournalJavaArraySend AriaScopes AriaFaultAuditCertificate

def successors (ref : Expansion Nat) (s : Nat) :=
  (ref s).filterMap fun p => match p.2 with
    | .advance t => some t
    | .fault _ => none

-- Place the next recorded dequeue first only if it is already pending.
def reorder (order xs : List Nat) : List Nat :=
  match order with
  | [] => xs
  | t::_ => if t ∈ xs then t :: xs.erase t else xs

theorem reordered (order xs : List Nat) : (reorder order xs).Perm xs := by
  cases order with
  | nil => exact .refl _
  | cons t rest =>
    simp only [reorder]
    split
    · exact (List.perm_cons_erase ‹t ∈ xs›).symm
    · exact .refl _

def dedup : List Nat → List Nat
  | [] => []
  | x::xs => (dedup xs).insert x

theorem mem_dedup (t : Nat) (xs : List Nat) : t ∈ dedup xs ↔ t ∈ xs := by
  induction xs <;> simp_all [dedup]

def enqueue (ref : Expansion Nat) (s : Nat) (done pending rest : List Nat) :=
  reorder rest (dedup ((pending ++ successors ref s).filter (fun t => decide (t ∉ s::done))))

theorem queued :
    t ∈ enqueue ref s done pending rest ↔
    (t ∈ pending ∨ ∃ a, (a,.advance t) ∈ ref s) ∧ t ∉ s :: done := by
  rw [enqueue, (reordered _ _).mem_iff]
  have suc : t ∈ successors ref s ↔ ∃ a, (a,.advance t) ∈ ref s := by
    simp only [successors,List.mem_filterMap]
    constructor
    · rintro ⟨⟨a,out⟩,h,e⟩
      cases out with
      | fault => contradiction
      | advance dst =>
        change some dst = some t at e
        cases e
        exact ⟨a,h⟩
    · rintro ⟨a,h⟩
      exact ⟨(a,.advance t),h,rfl⟩
  simp only [mem_dedup,List.mem_filter,List.mem_append,suc,decide_eq_true_eq]

def replayQueue (ref : Expansion Nat) : List Nat → List Nat → List Nat → Bool
  | [], _, queue => queue.isEmpty
  | _::_, _, [] => false
  | x::rest, done, s::pending =>
    x == s && replayQueue ref rest (s::done) (enqueue ref s done pending rest)

theorem drains (ok : replayQueue ref order done queue = true) :
    Drain ref done queue (order.reverse ++ done) := by
  induction order generalizing done queue with
  | nil =>
    cases queue with
    | nil => simpa using (Drain.stop (ref := ref) (done := done))
    | cons => simp [replayQueue] at ok
  | cons x rest ih =>
    cases queue with
    | nil => simp [replayQueue] at ok
    | cons s pending =>
      simp only [replayQueue,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,tail⟩ := ok
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      refine .pop ?_ ?_ (ih tail)
      · intro t h
        by_cases fresh : t ∈ x :: done
        · exact .inl fresh
        · exact .inr (queued.mpr ⟨.inl h,fresh⟩)
      · intro a t h
        by_cases fresh : t ∈ x :: done
        · exact .inl fresh
        · exact .inr (queued.mpr ⟨.inr ⟨a,h⟩,fresh⟩)

#print axioms drains

open AriaProducerContract AriaOnlineCommitCertificate AriaJournalReadyFrames AriaNativeAttempts

def visitOrder (base : Trace) := base.sources.reverse.mapM (fun src => base.ids.lookup src)
def localEdges (edges : List Edge) (s : Nat) := edges.filter (fun e => e.1 == live s)

def checkOrder (ast exhaustive : String) : Option (List Nat) := do
  let text := trace exhaustive
  let (states,ready,ref) ← model ast (rowBudget text)
  let widths ← branchWidths ast (rowBudget text)
  let (base,edges) ← reconstruct widths false ready (edgesOf states ref) text
  let order ← visitOrder base
  guard (replayQueue ref order [] [0])
  guard (order.all fun s => decide ((localEdges edges s).Perm (row ref s)))
  return order

open AriaCond AriaPorSafety

private theorem extend {a b c : Vertex Nat}
    (path : Path (Erase (graph ref)) a b) (last : Erase (graph ref) b c) :
    Path (Erase (graph ref)) a c := by
  induction path with
  | refl => exact .cons last (.refl _)
  | cons edge _ ih => exact .cons edge (ih last)

private theorem no_extra (ok : replayQueue ref order done queue = true)
    (known : ∀ s ∈ queue, Path (Erase (graph ref)) (.live 0) (.live s)) :
    ∀ s ∈ order, Path (Erase (graph ref)) (.live 0) (.live s) := by
  induction order generalizing done queue with
  | nil => simp
  | cons x rest ih =>
    cases queue with
    | nil => simp [replayQueue] at ok
    | cons s pending =>
      simp only [replayQueue,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,tail⟩ := ok
      have current := known x (by simp)
      intro t ht
      rcases List.mem_cons.mp ht with rfl | mem
      · exact current
      apply ih tail _ t mem
      intro y hy
      rcases (queued.mp hy).1 with old | ⟨a,edge⟩
      · exact known y (by simp [old])
      · exact extend current ⟨a,edge⟩

theorem visited_iff (ok : replayQueue ref order [] [0] = true) (s : Nat) :
    s ∈ order ↔ Path (Erase (graph ref)) (.live 0) (.live s) := by
  constructor
  · apply no_extra ok
    intro t ht
    simp at ht
    subst t
    exact .refl _
  · intro path
    obtain ⟨init,closed⟩ := drained (drains ok)
    have reach : ∀ {a b}, Path (Erase (graph ref)) a b →
        Listed (order.reverse ++ []) a → Listed (order.reverse ++ []) b := by
      intro a b run
      induction run with
      | refl => exact id
      | @cons x y z edge _ ih =>
        intro h
        apply ih
        obtain ⟨label,e⟩ := edge
        cases x with
        | observed _ => contradiction
        | live u =>
          cases y with
          | observed _ => trivial
          | live v => exact closed u h (by simp) label v e
    have mem : s ∈ order.reverse ++ [] := reach path (init 0 (by simp))
    simpa using mem

#print axioms visited_iff

theorem checked_run (ok : verifyScoped ast exhaustive online observe = some (raw,rows))
    (visited : checkOrder ast exhaustive = some order) :
    ∃ states ready ref widths base emitted,
      model ast (rowBudget (trace exhaustive)) = some (states,ready,ref) ∧
      branchWidths ast (rowBudget (trace exhaustive)) = some widths ∧
      reconstruct widths false ready (edgesOf states ref) (trace exhaustive) =
        some (base,emitted) ∧
      visitOrder base = some order ∧ Drain ref [] [0] order.reverse ∧
      (∀ s, s ∈ order ↔ Path (Erase (graph ref)) (.live 0) (.live s)) ∧
      (∀ events, Run id (step (order.reverse.flatMap (localEdges emitted))) (live 0) events ↔
        Run encode (graph ref) (.live 0) events) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph ref))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step raw)) (live 0) (fault reason)) ∧
      (∀ decision ∈ rows, AriaJournalFaultAwareAudit.CommitValid (edgesOf states ref)
        raw observe (AriaJournalTranscriptProducer.proposal states (edgesOf states ref)
          raw (seenOf raw) rows).rank decision) := by
  obtain ⟨states,ready,ref,widths,base,edges,m,w,b,_,errors,valid⟩ := scoped_paths ok
  cases ord : visitOrder base with
  | none => simp [checkOrder,m,w,b,ord] at visited
  | some xs =>
    simp [checkOrder,m,w,b,ord,guard] at visited
    split at visited
    · rename_i h
      split at visited
      · rename_i localOK
        have eq : xs = order := Option.some.inj visited
        subst xs
        have run : Drain ref [] [0] order.reverse := by simpa using drains h
        exact ⟨states,ready,ref,widths,base,edges,m,w,b,ord,run,visited_iff h,
          drained_paths run (by simpa using localOK),errors,valid⟩
      · contradiction
    · contradiction

#print axioms checked_run
end AriaWorklist
