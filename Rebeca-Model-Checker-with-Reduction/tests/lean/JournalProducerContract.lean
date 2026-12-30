import JournalScopes

namespace AriaProducerContract
open AriaNativeReplay AriaTimedJournalProof AriaJournalJavaArraySend AriaFinitePor
open AriaFaultAuditCertificate AriaOnlineCommitCertificate AriaJournalReadyFrames
open AriaNativeAttempts AriaScopes

-- A relation on actual serialized outputs. No assumption of success of
-- verifyScoped, replay, auditLog or strictRun is part of the contract.
def Contract (ast exhaustive online : String) (observe : Nat → Nat)
    (raw : List Edge) (rows : List Row) : Prop :=
  (AriaSyntaxCodec.auditBodies ast).toOption.isSome = true ∧
  ScopeEvidence false exhaustive ∧ ScopeEvidence true online ∧
  ∃ states ready reference widths base emitted journal,
    model ast (rowBudget (trace exhaustive)) = some (states,ready,reference) ∧
    branchWidths ast (rowBudget (trace exhaustive)) = some widths ∧
    reconstruct widths false ready (edgesOf states reference) (trace exhaustive) =
      some (base,emitted) ∧
    emitted.Perm (edgesOf states reference) ∧
    reconstruct widths true ready (edgesOf states reference) (trace online) =
      some (journal,raw) ∧
    journal.rows = rows ∧
    expectedActorBindings ast = some base.bindings ∧
    covers states base = true ∧
    raw.Perm (requiredAttempts (edgesOf states reference) (seenOf raw) rows) ∧
    AriaJournalFaultAwareAudit.checkProposal 0 states reference (edgesOf states reference)
      observe (AriaJournalTranscriptProducer.proposal states (edgesOf states reference)
        raw (seenOf raw) rows) = true

private theorem binds {α β : Type} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ z, x = some z ∧ f z = some y := by
  cases x <;> simp

theorem exact_contract :
    verifyScoped ast exhaustive online observe = some (raw,rows) ↔
      Contract ast exhaustive online observe raw rows := by
  unfold verifyScoped replay Contract
  constructor
  · intro ok
    split at ok
    · rename_i guards
      simp only [Bool.and_eq_true] at guards
      simp only [verify, binds] at ok
      obtain ⟨⟨states,ready,ref⟩,m,widths,w,⟨base,edges⟩,b,rest⟩ := ok
      try dsimp only at rest
      split at rest
      · simp at rest
      rename_i perm
      simp at perm
      obtain ⟨perm,covered⟩ := perm
      simp only [pure_bind, binds] at rest
      obtain ⟨⟨journal,recorded⟩,o,result,a,last⟩ := rest
      try dsimp only at last
      split at last
      · rename_i eq
        have same := beq_iff_eq.mp eq
        subst recorded
        cases last
        obtain ⟨decoded,accepted⟩ := log_exact.mp a
        obtain ⟨counts,strict⟩ := branchAudit_exact.mp accepted
        obtain ⟨_,bound,expected,reference,built,frames,policy⟩ := strict_iff.mp strict
        rw [m] at built
        cases built
        exact ⟨guards.1.1,scope_exact.mp guards.1.2,scope_exact.mp guards.2,states,ready,ref,widths,base,edges,journal,
          m,w,b,perm,o,rfl,bound,covered,List.perm_iff_count.mpr counts,policy⟩
      · contradiction
    · contradiction
  · rintro ⟨syntaxOK,fc,oc,states,ready,ref,widths,base,edges,journal,m,w,b,perm,o,rfl,
        bound,covered,attempts,policy⟩
    have accepted := accept_replay (reconstructed o).1 bound m (covered_frames b covered) attempts policy
    simp [syntaxOK, scope_exact.mpr fc, scope_exact.mpr oc, verify, m, w, b, perm, covered, o, accepted]
#print axioms exact_contract

/-- If the producer establishes the contract, every captured full transition has
    exactly the reference multiplicity, including duplicate nondeterministic
    outcomes. Every checked slot retains its sender and payload. -/
theorem captured_exact (h : Contract ast exhaustive online observe raw rows) :
    ∃ states ready reference widths base emitted,
      model ast (rowBudget (trace exhaustive)) = some (states, ready, reference) ∧
      branchWidths ast (rowBudget (trace exhaustive)) = some widths ∧
      reconstruct widths false ready (edgesOf states reference) (trace exhaustive) =
        some (base,emitted) ∧
      (∀ e : Edge, @List.count Edge instBEqOfDecidableEq e emitted = @List.count Edge instBEqOfDecidableEq e (edgesOf states reference)) ∧
      (∀ s ∈ states, ∀ i : Nat, (base.emitted s)[i]? = (ready s)[i]?) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
          (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step raw)) (live 0) (fault reason)) := by
  obtain ⟨_,_,_,_,ss,rr,exp,built,errors,_⟩ := scoped_sound (exact_contract.mpr h)
  obtain ⟨_,_,_,states,ready,ref,widths,base,edges,_,m,w,b,perm,_,_,_,frames,_⟩ := h
  rw [(cpp_model_exact _ _).1, m] at built
  cases built
  exact ⟨ss,rr,exp,widths,base,edges,m,w,b,fun e => perm.count_eq e,
    fun _ hs i => checked_occurrence_exact (covered_frames b frames) hs i,errors⟩

#print axioms captured_exact
end AriaProducerContract

namespace AriaProducerContract
open AriaNativeReplay AriaTimedJournalProof AriaJournalJavaArraySend AriaFinitePor
open AriaFaultAuditCertificate AriaNativeAttempts AriaScopes

/-- Read the error category from the online constructor report. No hypothesis
    on the recorded graph being a singleton or on the actor ID lookup. -/
theorem initial_fault_exact
    (ok : verifyScoped ast exhaustive online observe = some (raw,rows))
    (report : initialLines (trace online) = initialReport reason)
    (mapped : AriaNativeReplay.failure reason = some (fault f)) :
    raw = [(live 0,0,fault f)] ∧
    ∃ states ready reference,
      @modelWith AriaJournalPrimitives.cpp ast (rowBudget (trace exhaustive)) =
        some (states,ready,reference) ∧
      ∀ other : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed other) ↔ other = f := by
  have singleton : raw = [(live 0,0,fault f)] := by
    obtain ⟨_,_,_,_,_,_,_,_,_,journal,_,_,_,_,o,_⟩ := exact_contract.mp ok
    have d := (reconstructed o).1
    have name : journal.names.failure reason = some (fault f) := mapped
    cases root : journal.names.state "1_0" with
    | none => simp [decode,report,initialReport,root,List.any_cons] at d
    | some src =>
      simp [decode,report,initialReport,root,name,List.any_cons,guard] at d
      split at d
      · split at d
        · simp_all
        · contradiction
      · contradiction
  subst raw
  obtain ⟨_,_,_,_,states,ready,reference,built,errors,_⟩ := scoped_sound ok
  exact ⟨rfl,states,ready,reference,built,fun other => (errors other).trans (singleton_failure _ _)⟩

#print axioms initial_fault_exact
end AriaProducerContract
