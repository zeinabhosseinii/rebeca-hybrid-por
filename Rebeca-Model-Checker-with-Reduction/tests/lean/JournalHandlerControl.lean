import VerifiedJournalResult

namespace AriaJournalHandlerControl

open AriaTimedJournalProof

abbrev Test (S : Type) := S → Except Failure Bool

inductive Body (lookup : String → Option AriaResolvedSend.Binding) (S : Type) where
  | primitive (make : S → Handler lookup S)
  | seq (first second : Body lookup S)
  | branch (test : Test S) (yes no : Body lookup S)
  | loop (test : Test S) (body : Body lookup S)

def afterSuccess (next : S → List (Outcome S)) : Outcome S → List (Outcome S)
  | .advance middle => next middle
  | .fault reason => [.fault reason]

/-- Every evaluated guard and every executed primitive can fault. The
    remainder runs only after a normal intermediate outcome. Fuel bounds
    derivation depth, not the number of nondeterministic alternatives. -/
def execute (primitive : Handler lookup S → List (Outcome S)) :
    Nat → Body lookup S → S → List (Outcome S)
  | 0, _, _ => []
  | _ + 1, .primitive make, source => primitive (make source)
  | fuel + 1, .seq first second, source =>
    (execute primitive fuel first source).flatMap (afterSuccess (execute primitive fuel second))
  | fuel + 1, .branch test yes no, source =>
    match test source with
    | .error reason => [.fault reason]
    | .ok active => execute primitive fuel (if active then yes else no) source
  | fuel + 1, .loop test body, source =>
    match test source with
    | .error reason => [.fault reason]
    | .ok false => [.advance source]
    | .ok true => (execute primitive fuel body source).flatMap
      (afterSuccess (execute primitive fuel (.loop test body)))

theorem native_control_exact (select : SelectLayouts) (budget : Nat) (body : Body lookup S)
    (source : S) :
    execute (nativeBody select) budget body source = execute referenceBody budget body source := by
  rw [show nativeBody select = (referenceBody : Handler lookup S → List (Outcome S)) from
    funext (body_exact select)]

/-- Independent finite derivations, with no bound or unexplored-outcome
    case in their semantics. A diverging attempt has no terminating derivation. -/
inductive Finite : Body lookup S → S → Outcome S → Prop where
  | primitive {make source result} :
      result ∈ referenceBody (make source) → Finite (.primitive make) source result
  | seqFault {first second source reason} :
      Finite first source (.fault reason) → Finite (.seq first second) source (.fault reason)
  | seqStep {first second source middle result} :
      Finite first source (.advance middle) → Finite second middle result →
      Finite (.seq first second) source result
  | branchFault {test yes no source reason} :
      test source = .error reason → Finite (.branch test yes no) source (.fault reason)
  | branchStep {test yes no source active result} :
      test source = .ok active → Finite (if active then yes else no) source result →
      Finite (.branch test yes no) source result
  | loopFault {test body source reason} :
      test source = .error reason → Finite (.loop test body) source (.fault reason)
  | loopDone {test body source} :
      test source = .ok false → Finite (.loop test body) source (.advance source)
  | loopBodyFault {test body source reason} :
      test source = .ok true → Finite body source (.fault reason) →
      Finite (.loop test body) source (.fault reason)
  | loopStep {test body source middle result} :
      test source = .ok true → Finite body source (.advance middle) →
      Finite (.loop test body) middle result → Finite (.loop test body) source result

theorem finite_sound (budget : Nat) {body : Body lookup S} {source : S} {result : Outcome S}
    (member : result ∈ execute referenceBody budget body source) : Finite body source result := by
  induction budget generalizing body source result with
  | zero => simp [execute] at member
  | succ budget ih =>
    cases body with
    | primitive => exact .primitive member
    | seq first second =>
      obtain ⟨mid, ran, next⟩ := List.mem_flatMap.mp member
      cases mid with
      | fault reason =>
        have same : result = .fault reason := by simpa [afterSuccess] using next
        exact same.symm ▸ Finite.seqFault (ih ran)
      | advance middle => exact .seqStep (ih ran) (ih next)
    | branch test yes no =>
      cases reads : test source with
      | error reason =>
        have same : result = .fault reason := by simpa [execute, reads] using member
        exact same.symm ▸ Finite.branchFault reads
      | ok active => exact .branchStep reads (ih (by simpa [execute, reads] using member))
    | loop test body =>
      cases reads : test source with
      | error reason =>
        have same : result = .fault reason := by simpa [execute, reads] using member
        exact same.symm ▸ Finite.loopFault reads
      | ok active =>
        cases active with
        | false =>
          have same : result = .advance source := by simpa [execute, reads] using member
          exact same.symm ▸ Finite.loopDone reads
        | true =>
          simp only [execute, reads] at member
          obtain ⟨mid, ran, next⟩ := List.mem_flatMap.mp member
          cases mid with
          | fault reason =>
            have same : result = .fault reason := by simpa [afterSuccess] using next
            exact same.symm ▸ Finite.loopBodyFault reads (ih ran)
          | advance middle => exact .loopStep reads (ih ran) (ih next)

theorem finite_complete {body : Body lookup S} {source : S} {result : Outcome S}
    (run : Finite body source result) :
    ∃ bound, ∀ budget ≥ bound, result ∈ execute referenceBody budget body source := by
  induction run with
  | primitive member =>
    exact ⟨1, fun budget enough => by cases budget <;> first | omega | exact member⟩
  | seqFault _ ih =>
    obtain ⟨n, ready⟩ := ih
    refine ⟨n + 1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ next => exact List.mem_flatMap.mpr ⟨_, ready next (by omega), by simp [afterSuccess]⟩
  | seqStep _ _ ihFirst ihSecond =>
    obtain ⟨n, readyFirst⟩ := ihFirst
    obtain ⟨m, readySecond⟩ := ihSecond
    refine ⟨max n m + 1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ next =>
      exact List.mem_flatMap.mpr
        ⟨_, readyFirst next (by omega), readySecond next (by omega)⟩
  | branchFault reads =>
    exact ⟨1, fun budget enough => by cases budget <;> first | omega | simp [execute, reads]⟩
  | branchStep reads _ ih =>
    obtain ⟨n, ready⟩ := ih
    refine ⟨n + 1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ next => simpa [execute, reads] using ready next (by omega)
  | loopFault reads =>
    exact ⟨1, fun budget enough => by cases budget <;> first | omega | simp [execute, reads]⟩
  | loopDone reads =>
    exact ⟨1, fun budget enough => by cases budget <;> first | omega | simp [execute, reads]⟩
  | loopBodyFault reads _ ih =>
    obtain ⟨n, ready⟩ := ih
    refine ⟨n + 1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ next =>
      simp only [execute, reads]
      exact List.mem_flatMap.mpr ⟨_, ready next (by omega), by simp [afterSuccess]⟩
  | loopStep reads _ _ ihBody ihRest =>
    obtain ⟨n, readyBody⟩ := ihBody
    obtain ⟨m, readyRest⟩ := ihRest
    refine ⟨max n m + 1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ next =>
      simp only [execute, reads]
      exact List.mem_flatMap.mpr ⟨_, readyBody next (by omega), readyRest next (by omega)⟩

theorem native_finite_outcomes_exact (select : SelectLayouts) (body : Body lookup S)
    (source : S) (result : Outcome S) :
    (∃ budget, result ∈ execute (nativeBody select) budget body source) ↔
      Finite body source result := by
  simp only [native_control_exact]
  constructor
  · rintro ⟨budget, member⟩
    exact finite_sound budget member
  · intro run
    obtain ⟨bound, ready⟩ := finite_complete run
    exact ⟨bound, ready bound (Nat.le_refl _)⟩

structure Scheduled (lookup : String → Option AriaResolvedSend.Binding) where
  label : Nat
  budget : Nat
  body : Body lookup Nat

def expand (primitive : Handler lookup Nat → List (Outcome Nat))
    (schedule : Nat → List (Scheduled lookup)) (drained : Nat → Bool) : Expansion Nat :=
  fun source => if drained source then [(0, .fault .deadlock)] else
    (schedule source).flatMap fun entry =>
      (execute primitive entry.budget entry.body source).map (entry.label, ·)

theorem publication_control_fault_exact
    (select : SelectLayouts) (schedule : Nat → List (Scheduled lookup)) (drained : Nat → Bool)
    (accepted : AriaVerifiedJournalResult.publishWithTranscript initial states
      (expand (nativeBody select) schedule drained) full observe proposal = some publication)
    (reason : Failure) :
    AriaCond.Path (AriaPorSafety.Erase (graph (expand referenceBody schedule drained)))
        (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason) := by
  rw [show nativeBody select = (referenceBody : Handler lookup Nat → List (Outcome Nat)) from
    funext (body_exact select)] at accepted
  exact (AriaVerifiedJournalResult.publication_faults_and_decisions accepted).1 reason

#print axioms native_finite_outcomes_exact
#print axioms publication_control_fault_exact

end AriaJournalHandlerControl
