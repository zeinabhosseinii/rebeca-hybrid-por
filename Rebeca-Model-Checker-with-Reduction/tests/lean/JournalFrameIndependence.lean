import JournalDecisionSemantics

namespace AriaFrame
open AriaFinitePor AriaFaultAuditCertificate AriaOnlineCommitCertificate
open AriaJournalFaultAwareAudit AriaPorActionSets

-- An outside state is indexed independently of the chosen local branch.
-- Distinct branches can have the same dispatch label and different effects.
structure Frame where
  env : List Nat
  before : Nat → Nat
  branches : List (Nat × (Nat → Nat))
  outside : List Edge
  root : Nat

def Frame.localEdges (f : Frame) (w : Nat) : List Edge :=
  f.branches.map fun b => (f.before w,b.1,b.2 w)

def Frame.external (f : Frame) (embed : Nat → Nat) (w : Nat) : List Edge :=
  (outgoing f.outside w).map fun e => (embed w,e.2.1,embed e.2.2)

-- Compare transition tables, including the stationary fault transitions.
-- There is no search for a commuting witness in this relation.
def Factors (f : Frame) (full : List Edge) (r : Row) (obs : Nat → Nat) : Prop :=
  f.root ∈ f.env ∧ f.before f.root = r.source ∧
  f.branches.isEmpty = false ∧
  (∀ b ∈ f.branches, b.1 ∈ r.chosen) ∧
  (∀ e ∈ f.outside, e.2.1 ∉ r.chosen ∧ e.2.2 ∈ f.env) ∧
  ∀ w ∈ f.env,
    (∀ e ∈ outgoing (padded full full) (f.before w),
      e ∈ f.localEdges w ∨ e ∈ f.external f.before w) ∧
    (∀ b ∈ f.branches,
      (f.before w,b.1,b.2 w) ∈ padded full full ∧
      view obs (f.before w) = view obs (b.2 w) ∧
      ∀ e ∈ f.external b.2 w, e ∈ padded full full)

variable {f : Frame} {full raw : List Edge} {r : Row} {obs rank : Nat → Nat}

private theorem split_edge (h : Factors f full r obs) {w a t} (hw : w ∈ f.env)
    (e : step (padded full full) (f.before w) a t) :
    (∃ b ∈ f.branches, b.1 = a ∧ b.2 w = t) ∨
    (∃ v ∈ f.env, a ∉ r.chosen ∧ (w,a,v) ∈ f.outside ∧ f.before v = t) := by
  obtain ⟨_,_,_,_,ext,table⟩ := h
  rcases (table w hw).1 _ (outgoing_exact.mpr e) with l | o
  · obtain ⟨b,hb,eq⟩ := List.mem_map.mp l
    exact .inl ⟨b,hb,by simpa using eq⟩
  · obtain ⟨⟨x,c,v⟩,hx,eq⟩ := List.mem_map.mp o
    obtain ⟨mem,hx⟩ := List.mem_filter.mp hx
    have same : x = w := beq_iff_eq.mp hx
    obtain ⟨ha,ht⟩ : c = a ∧ f.before v = t := by simpa using eq
    subst c x
    exact .inr ⟨v,(ext _ mem).2,(ext _ mem).1,mem,ht⟩

private theorem fixed (h : Factors f full r obs) {s}
    (path : AvoidsSet (step (padded full full)) (fun a => a ∈ r.chosen) r.source s) :
    ∃ w ∈ f.env, f.before w = s := by
  induction path with
  | refl => exact ⟨_,h.1,h.2.1⟩
  | snoc _ skip e ih =>
    obtain ⟨w,hw,rfl⟩ := ih
    rcases split_edge h hw e with ⟨b,hb,rfl,_⟩ | ⟨v,hv,_,_,eq⟩
    · exact (skip (h.2.2.2.1 b hb)).elim
    · exact ⟨v,hv,eq⟩

theorem independent (h : Factors f full r obs) (bad : Nat → Prop) :
    PersistentSet (step (padded full full)) (fun s => bad (view obs s))
      r.source (fun a => a ∈ r.chosen) := by
  have ⟨_,_,ne,selected,_,table⟩ := h
  constructor
  · intro s p
    obtain ⟨w,hw,rfl⟩ := fixed h p
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (by simpa using ne : f.branches ≠ [])
    exact ⟨_,_,selected b hb, (table w hw).2 b hb |>.1⟩
  · intro s t u a c p skip pick e k
    obtain ⟨w,hw,rfl⟩ := fixed h p
    rcases split_edge h hw e with ⟨b,hb,rfl,_⟩ | ⟨v,hv,_,ev,rfl⟩
    · exact (skip (selected b hb)).elim
    rcases split_edge h hv k with ⟨b,hb,rfl,rfl⟩ | ⟨_,_,no,_⟩
    · have act := (table w hw).2 b hb
      exact ⟨_,act.1,act.2.2 _ (List.mem_map.mpr ⟨(w,a,v),outgoing_exact.mpr ev,rfl⟩)⟩
    · exact (no pick).elim
  · intro s t a p pick e err
    obtain ⟨w,hw,rfl⟩ := fixed h p
    rcases split_edge h hw e with ⟨b,hb,_,rfl⟩ | ⟨_,_,no,_⟩
    · rwa [← ((table w hw).2 b hb).2.1]
    · exact (no pick).elim

#print axioms independent

theorem valid (h : Factors f full r obs)
    (keep : ∀ b ∈ f.branches, (r.source,b.1,b.2 f.root) ∈ raw ∧
      rank (b.2 f.root) < rank r.source) :
    CommitValid full raw obs rank r := by
  refine ⟨independent h, ?_, ?_⟩
  · intro s a t p pick e
    obtain ⟨w,hw,rfl⟩ := fixed h p
    have pe : step (padded full full) (f.before w) a t := List.mem_append_left _ e
    rcases split_edge h hw pe with ⟨b,hb,_,rfl⟩ | ⟨_,_,no,_⟩
    · exact ((h.2.2.2.2.2 w hw).2 b hb).2.1
    · exact (no pick).elim
  · intro a t pick e
    have pe : step (padded full full) (f.before f.root) a t := by
      rw [h.2.1]
      exact List.mem_append_left _ e
    rcases split_edge h h.1 pe with ⟨b,hb,rfl,rfl⟩ | ⟨_,_,no,_⟩
    · exact keep b hb
    · exact (no pick).elim

#print axioms valid

open AriaCond AriaPorSafety

-- No acceptance premise. On reached states every omission must be
-- accounted for by a local frame; unreachable states may expand fully.
theorem preserve {rows : List Row} {seen : List Nat} {initial ceiling : Nat}
    (init : initial ∈ seen)
    (legal : ∀ e ∈ raw, e ∈ full)
    (closed : ∀ e ∈ raw, e.2.2 ∈ seen)
    (account : ∀ e ∈ full, e.1 ∈ seen → e ∉ raw → ∃ r ∈ rows, r.source = e.1)
    (noLoop : ∀ r ∈ rows, ∀ e ∈ faultLoops full, e.1 ≠ r.source)
    (bound : ∀ s, rank s ≤ ceiling)
    (frames : ∀ r ∈ rows, ∃ f, Factors f full r obs ∧
      ∀ b ∈ f.branches, (r.source,b.1,b.2 f.root) ∈ raw ∧ rank (b.2 f.root) < rank r.source)
    (bad : Nat → Prop) :
    (∃ t, Path (Erase (step full)) initial t ∧ bad (view obs t)) ↔
    (∃ t, Path (Erase (step raw)) initial t ∧ bad (view obs t)) := by
  let extended := completeOutside full raw seen
  have policy : SetPolicy (step (padded full full)) (step (padded full extended))
      (fun t => bad (view obs t)) := by
    refine ⟨?_, rank, ceiling, bound, ?_⟩
    · intro s t a e
      rcases List.mem_append.mp e with real | loop
      · apply List.mem_append_left
        rcases List.mem_append.mp real with old | extra
        · exact legal _ old
        · exact (List.mem_filter.mp extra).1
      · exact List.mem_append_right _ loop
    · intro s
      by_cases source : ∃ r ∈ rows, r.source = s
      · obtain ⟨r,hr,rfl⟩ := source
        obtain ⟨g,hg,keep⟩ := frames r hr
        have v := valid hg keep
        refine .inr ⟨_,v.1 bad,?_⟩
        intro a t sel e
        rcases List.mem_append.mp e with real | loop
        · obtain ⟨kept,lt⟩ := v.2.2 sel real
          exact ⟨List.mem_append_left _ (List.mem_append_left _ kept),lt⟩
        · exact (noLoop r hr _ loop rfl).elim
      · left
        intro a t e
        rcases List.mem_append.mp e with real | loop
        · apply List.mem_append_left
          by_cases kept : (s,a,t) ∈ raw
          · exact List.mem_append_left _ kept
          · have outside : s ∉ seen := fun hs => source (account _ real hs kept)
            exact List.mem_append_right _ (List.mem_filter.mpr ⟨real,decide_eq_true outside⟩)
        · exact List.mem_append_right _ loop
  have eq := certified_action_set_preserves_errors policy initial
  refine (exists_congr fun t => and_congr_left' (padded_paths full full initial t).symm).trans
    (eq.trans (exists_congr fun t => and_congr_left' ?_))
  exact (padded_paths full extended initial t).trans
    (completion_keeps_paths full raw seen (fun _ _ _ e => closed _ e) init)

#print axioms preserve
end AriaFrame
