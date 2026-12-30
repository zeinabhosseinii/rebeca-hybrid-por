import JournalProducerContract

namespace AriaPathCoverage
open AriaNativeReplay AriaTimedJournalProof AriaJournalJavaArraySend AriaFinitePor
open AriaFaultAuditCertificate AriaOnlineCommitCertificate AriaJournalReadyFrames
open AriaProducerContract AriaScopes

-- Each event fixes both the action and its particular successor. Thus two
-- leaves of a nondeterministic action are not interchangeable in this proof.
inductive Run {S : Type} (number : S → Nat) (next : S → Nat → S → Prop) :
    S → List (Nat × Nat) → Prop where
  | done : Run number next s []
  | more : next s a t → Run number next t rest →
      Run number next s ((a, number t) :: rest)

def Listed (states : List Nat) : Vertex Nat → Prop
  | .live s => s ∈ states
  | .observed _ => True

theorem edge_iff (perm : List.Perm emitted (edgesOf states reference))
    (known : Listed states v) :
    step emitted (encode v) action dst ↔
      ∃ w, graph reference v action w ∧ encode w = dst := by
  change (_,_,_) ∈ emitted ↔ _
  rw [perm.mem_iff]
  constructor
  · intro h
    obtain ⟨s,_,row⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨label,out⟩,member,eq⟩ := List.mem_map.mp row
    have parts : live s = encode v ∧ label = action ∧ target out = dst := by
      simpa only [Prod.mk.injEq] using eq
    have src : Vertex.live s = v := encode_injective parts.1
    subst v
    obtain ⟨_,rfl,finish⟩ := parts
    cases out with
    | advance t => exact ⟨.live t,member,finish⟩
    | fault f => exact ⟨.observed f,member,finish⟩
  · rintro ⟨w,h,rfl⟩
    cases v with
    | observed _ => contradiction
    | live s =>
      refine List.mem_flatMap.mpr ⟨s,known,List.mem_map.mpr ?_⟩
      cases w with
      | live t => exact ⟨(action,.advance t),h,rfl⟩
      | observed f => exact ⟨(action,.fault f),h,rfl⟩

theorem paths_from_local_closure (perm : List.Perm emitted (edgesOf states reference))
    (next : ∀ {x a y}, Listed states x → graph reference x a y → Listed states y)
    (events : List (Nat × Nat)) (known : Listed states v) :
    Run id (step emitted) (encode v) events ↔ Run encode (graph reference) v events := by
  induction events generalizing v with
  | nil => exact ⟨fun _ => .done,fun _ => .done⟩
  | cons pair rest ih =>
    obtain ⟨a,dst⟩ := pair
    constructor
    · intro run
      cases run with
      | more edge tail =>
        obtain ⟨w,h,rfl⟩ := (edge_iff perm known).mp edge
        exact .more h ((ih (next known h)).mp tail)
    · intro run
      cases run with
      | @more _ _ w _ edge tail =>
        exact .more ((edge_iff perm known).mpr ⟨w,edge,rfl⟩) ((ih (next known edge)).mpr tail)

theorem path_iff (perm : List.Perm emitted (edgesOf states reference))
    (closed : ∀ e ∈ edgesOf states reference, e.2.2 ∈ auditVertices states)
    (events : List (Nat × Nat)) (known : Listed states v) :
    Run id (step emitted) (encode v) events ↔ Run encode (graph reference) v events := by
  have next : ∀ {x a y}, Listed states x → graph reference x a y → Listed states y := by
    intro x a y hx edge
    have mem := (edge_iff perm hx (action := a) (dst := encode y)).mpr ⟨y,edge,rfl⟩
    have listed := closed (encode x,a,encode y) (perm.mem_iff.mp mem)
    cases y with
    | observed _ => trivial
    | live s =>
      change live s ∈ auditVertices states at listed
      simp only [auditVertices,List.mem_append,List.mem_map,live] at listed
      rcases listed with ⟨t,h,eq⟩ | ⟨t,_,eq⟩
      · have same : t = s := by omega
        exact same ▸ h
      · omega
  exact paths_from_local_closure perm next events known

#print axioms path_iff

-- The order in which the full worklist visits states, and the order in which
-- the local scheduler enumerates outcomes, may both differ from the reference.
def row (ref : Expansion Nat) (s : Nat) : List Edge :=
  (ref s).map (fun p => (live s,p.1,target p.2))

theorem rows_exact {order states : List Nat} {emit : Nat → List Edge}
    (visits : order.Perm states)
    (localRows : ∀ s ∈ order, (emit s).Perm (row ref s)) :
    (order.flatMap emit).Perm (edgesOf states ref) := by
  refine List.Perm.trans ?_ (List.Perm.flatMap_right (row ref) visits)
  clear visits
  induction order with
  | nil => exact .refl _
  | cons s ss ih =>
    simp only [List.flatMap_cons]
    exact (localRows s (by simp)).append (ih (fun t ht => localRows t (by simp [ht])))

theorem worklist_paths {order : List Nat} {emit : Nat → List Edge}
    (built : model ast fuel = some (states,ready,ref))
    (visits : order.Perm states)
    (localRows : ∀ s ∈ order, (emit s).Perm (row ref s)) (events : List (Nat × Nat)) :
    Run id (step (order.flatMap emit)) (live 0) events ↔
      Run encode (graph ref) (.live 0) events := by
  obtain ⟨initial,closed⟩ := model_closed built
  exact path_iff (rows_exact visits localRows) closed events (v := .live 0) initial

theorem scoped_paths (ok : verifyScoped ast exhaustive online observe = some (raw,rows)) :
    ∃ states ready ref widths base emitted,
      model ast (rowBudget (trace exhaustive)) = some (states,ready,ref) ∧
      branchWidths ast (rowBudget (trace exhaustive)) = some widths ∧
      reconstruct widths false ready (edgesOf states ref) (trace exhaustive) =
        some (base,emitted) ∧
      (∀ events, Run id (step emitted) (live 0) events ↔
        Run encode (graph ref) (.live 0) events) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph ref))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step raw)) (live 0) (fault reason)) ∧
      (∀ decision ∈ rows, AriaJournalFaultAwareAudit.CommitValid (edgesOf states ref)
        raw observe (AriaJournalTranscriptProducer.proposal states (edgesOf states ref)
          raw (seenOf raw) rows).rank decision) := by
  obtain ⟨_,_,_,_,ss,rr,exp,built,errors,valid⟩ := scoped_sound ok
  obtain ⟨_,_,_,states,ready,ref,widths,base,emitted,_,m,w,b,perm,_⟩ := exact_contract.mp ok
  rw [(cpp_model_exact _ _).1, m] at built
  cases built
  obtain ⟨initial,closed⟩ := model_closed m
  exact ⟨ss,rr,exp,widths,base,emitted,m,w,b,
    fun events => path_iff perm closed events (v := .live 0) initial,errors,valid⟩

#print axioms worklist_paths
#print axioms scoped_paths

-- A dequeue may reorder the pending queue and coalesce duplicates. Every
-- ordinary successor is either already expanded or scheduled. Faults are
-- terminal. No global coverage assumption on the processed list is needed.
inductive Drain (ref : Expansion Nat) : List Nat → List Nat → List Nat → Prop where
  | stop : Drain ref done [] done
  | pop (keep : ∀ t ∈ pending, t ∈ s :: done ∨ t ∈ later)
      (add : ∀ a t, (a, .advance t) ∈ ref s → t ∈ s :: done ∨ t ∈ later)
      (tail : Drain ref (s :: done) later final) :
      Drain ref done (s :: pending) final

theorem drained (h : Drain ref done todo final) :
    (∀ x ∈ done ++ todo, x ∈ final) ∧
    (∀ s ∈ final, s ∉ done → ∀ a t, (a,.advance t) ∈ ref s → t ∈ final) := by
  induction h with
  | stop => simp; intro s h n; exact (n h).elim
  | @pop pending s done later final keep add _ ih =>
    constructor
    · intro x hx
      apply ih.1
      rcases List.mem_append.mp hx with hd | hp
      · exact List.mem_append.mpr (.inl (List.mem_cons_of_mem _ hd))
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      exact List.mem_append.mpr (keep x hp)
    · intro x hx fresh a t edge
      by_cases eq : x = s
      · subst x
        exact ih.1 _ (List.mem_append.mpr (add a t edge))
      exact ih.2 x hx (by simp [eq,fresh]) a t edge

theorem drained_paths {emit : Nat → List Edge}
    (run : Drain ref [] [0] final)
    (localRows : ∀ s ∈ final, (emit s).Perm (row ref s)) (events : List (Nat × Nat)) :
    Run id (step (final.flatMap emit)) (live 0) events ↔
      Run encode (graph ref) (.live 0) events := by
  obtain ⟨contains,closed⟩ := drained run
  apply paths_from_local_closure (rows_exact (List.Perm.refl final) localRows)
    (v := .live 0) _ events (contains 0 (by simp))
  intro x a y hx edge
  cases x with
  | observed _ => contradiction
  | live s =>
    cases y with
    | observed _ => trivial
    | live t => exact closed s hx (by simp) a t edge

#print axioms drained_paths
end AriaPathCoverage
