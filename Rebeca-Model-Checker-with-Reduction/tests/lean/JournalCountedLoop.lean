import JournalScalarGuards

namespace AriaJournalCountedLoop

open AriaJournalHandlerControl AriaTimedJournalProof

def remaining (bound counter : Int) : Nat := (bound - counter).toNat

theorem increment_decreases (below : counter < bound) :
    remaining bound (counter + 1) < remaining bound counter := by
  unfold remaining
  omega

/-- There is no infinite sequence of normal iterations: every back-edge
    is guarded by the same upper bound and increases the counter by one. -/
theorem no_infinite_iterations (bound : Int) (counter : Nat → Int)
    (step : ∀ i, counter i < bound ∧ counter (i + 1) = counter i + 1) : False := by
  have count (i : Nat) : counter i = counter 0 + (i : Int) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [(step i).2, ih]
      omega
  have below := (step (remaining bound (counter 0))).1
  rw [count] at below
  unfold remaining at below
  omega

theorem increment_fits_int32 (below : counter < bound)
    (counterMin : -2147483648 ≤ counter) (boundMax : bound ≤ 2147483647) :
    -2147483648 ≤ counter + 1 ∧ counter + 1 ≤ 2147483647 := by
  omega

/-- Each iteration either reports a fault or performs one net increment.
    This establishes finite completion independently of the initial int
    value, including loops nested in the prefix of the iteration. -/
theorem counted_loop_has_finite_outcome
    (counter : S → Int) (bound : Int) (body : Body lookup S)
    (iteration : ∀ s, counter s < bound → ∃ out, Finite body s out ∧
      ∀ t, out = .advance t → counter t = counter s + 1) (source : S) :
    ∃ out, Finite (.loop (fun s => .ok (decide (counter s < bound))) body) source out := by
  let motive := fun rank => ∀ s, remaining bound (counter s) = rank →
    ∃ out, Finite (.loop (fun s => .ok (decide (counter s < bound))) body) s out
  have terminating (rank : Nat) : motive rank := by
    induction rank using Nat.strongRecOn with
    | ind rank ih =>
      intro s same
      by_cases below : counter s < bound
      · obtain ⟨out, step, advances⟩ := iteration s below
        cases out with
        | fault reason => exact ⟨_, .loopBodyFault (by simp [below]) step⟩
        | advance t =>
          have decreases : remaining bound (counter t) < rank := by
            rw [advances t rfl, ← same]
            exact increment_decreases below
          obtain ⟨out, rest⟩ := ih _ decreases t rfl
          exact ⟨out, .loopStep (by simp [below]) step rest⟩
      · exact ⟨_, .loopDone (by simp [below])⟩
  exact terminating _ source rfl

theorem counted_loop_has_native_budget
    (select : SelectLayouts) (counter : S → Int) (bound : Int) (body : Body lookup S)
    (iteration : ∀ s, counter s < bound → ∃ out, Finite body s out ∧
      ∀ t, out = .advance t → counter t = counter s + 1) (source : S) :
    ∃ budget out, out ∈ execute (nativeBody select) budget
      (.loop (fun s => .ok (decide (counter s < bound))) body) source := by
  obtain ⟨out, result⟩ := counted_loop_has_finite_outcome counter bound body iteration source
  obtain ⟨budget, member⟩ := (native_finite_outcomes_exact select _ _ _).mpr result
  exact ⟨budget, out, member⟩

/-- A common budget covers all outcomes, including faults in any
    iteration, when the body has a common budget and advances its counter
    on every successful branch. -/
theorem counted_loop_outcomes_exact
    (select : SelectLayouts) (counter : S → Int) (bound : Int) (body : Body lookup S)
    (bodyBudget : Nat)
    (covered : ∀ s out, counter s < bound → Finite body s out →
      ∀ fuel ≥ bodyBudget, out ∈ execute referenceBody fuel body s)
    (increments : ∀ s t, counter s < bound → Finite body s (.advance t) →
      counter t = counter s + 1)
    (source : S) (out : Outcome S) (fuel : Nat)
    (enough : bodyBudget + remaining bound (counter source) + 1 ≤ fuel) :
    out ∈ execute (nativeBody select) fuel
      (.loop (fun s => .ok (decide (counter s < bound))) body) source ↔
    Finite (.loop (fun s => .ok (decide (counter s < bound))) body) source out := by
  rw [native_control_exact]
  refine ⟨finite_sound fuel, ?_⟩
  induction fuel generalizing source out with
  | zero => omega
  | succ fuel ih =>
    intro outcome
    cases outcome with
    | loopFault guard => simp at guard
    | loopDone guard => simp [execute, guard]
    | loopBodyFault guard bodyRun =>
      have below : counter source < bound := by simpa using guard
      simp only [execute, guard]
      exact List.mem_flatMap.mpr ⟨_, covered _ _ below bodyRun fuel (by omega), by
        simp [afterSuccess]⟩
    | @loopStep _ _ _ middle _ guard bodyRun rest =>
      have below : counter source < bound := by simpa using guard
      have decreases : remaining bound (counter middle) < remaining bound (counter source) := by
        rw [increments source middle below bodyRun]
        exact increment_decreases below
      simp only [execute, guard]
      exact List.mem_flatMap.mpr ⟨_, covered _ _ below bodyRun fuel (by omega),
        ih middle out (by omega) rest⟩

#print axioms counted_loop_outcomes_exact

section FaultExample

open AriaJournalScalarGuards AriaFaultAuditCertificate AriaFinitePor

private def noBindings : String → Option AriaResolvedSend.Binding := fun _ => none
private def noLayout : SelectLayouts := fun _ _ => none
private def neverDrained : Nat → Bool := fun _ => false

private def code : Code noBindings Nat :=
  .seq (.loop (.compare (· < ·) (.read fun s => .ok (Int32.ofNat s))
      (.read fun _ => .ok 2)) (.primitive fun s => .terminal (.advance (s + 1))))
    (.primitive fun s => .terminal (if s = 2 then .fault .assertion else .advance s))

private def schedule : Nat → List (Entry noBindings)
  | 0 => [⟨1, 6, code⟩]
  | _ => []

def checkCountedAssertion (online : List Edge) : Bool :=
  AriaJournalTranscriptProducer.checkOnline 0 [0]
    (expand (nativeBody noLayout) (lowerSchedule native schedule) neverDrained)
    online online (fun _ => 0) [live 0, fault .assertion] []

theorem audited_counted_assertion {online : List Edge}
    (accepted : checkCountedAssertion online = true) (reason : Failure) :
    AriaCond.Path (AriaPorSafety.Erase (graph
      (expand referenceBody (lowerSchedule reference schedule) neverDrained)))
      (.live 0) (.observed reason) ↔
    AriaCond.Path (AriaPorSafety.Erase (step online)) (live 0) (fault reason) :=
  (checked_online_handler_faults_and_commits noLayout schedule neverDrained accepted).1 reason

end FaultExample

#print axioms counted_loop_has_native_budget

end AriaJournalCountedLoop
