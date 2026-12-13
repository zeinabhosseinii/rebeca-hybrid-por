import ScalarIntegerRanges
import ScalarAstReplayFixture

namespace AriaWorkerReachableRanges

open AriaScalarAst AriaScalarIntegerRanges AriaExpansionReference
open AriaScalarAstReplayFixture (workerResults worker_results_exact)

def start : State := ⟨[7, 9], 0, false⟩

def Step (body : Body) (s t : State) : Prop :=
  ∃ slot, some t ∈ AriaScalarAstReplayFixture.atSlot body s slot

/-- The constructor queues two messages and neither handler refills
    the Worker queue. A Spinner tick does not change either Worker field. -/
def Bounded (s : State) : Prop :=
  s.queue.length ≤ 2 ∧
    (∀ n ∈ s.queue, 7 ≤ n ∧ n ≤ 9) ∧
    s.value + 39 * s.queue.length ≤ 78

def fieldBounds (upper : Nat) : Bounds := fun _ => ⟨0, Int.ofNat upper⟩
def paramBounds : Bounds := fun _ => ⟨7, 9⟩

def Checked (body : Body) (before after : Nat) : Prop :=
  ∃ output, inferBody paramBounds body (fieldBounds before) = some output ∧
    0 ≤ (output 0).lower ∧ (output 0).upper ≤ Int.ofNat after

def check (body : Body) (before after : Nat) : Bool :=
  match inferBody paramBounds body (fieldBounds before) with
  | none => false
  | some output => decide (0 ≤ (output 0).lower ∧ (output 0).upper ≤ Int.ofNat after)

theorem checked_of_check {body : Body} {before after : Nat} (h : check body before after = true) :
    Checked body before after := by
  cases inferred : inferBody paramBounds body (fieldBounds before) with
  | none => simp [check, inferred] at h
  | some output =>
    exact ⟨output, inferred, by simpa [check, inferred] using h⟩

private theorem run_bounded {body : Body} {s : State} {payload before after : Nat}
    (checkStep : Checked body before after) (value : s.value ≤ before)
    (arg : 7 ≤ payload ∧ payload ≤ 9) {result : AriaScalarAst.Result}
    (seen : result ∈ workerResults body s payload) :
    match result with
    | .normal fields => 0 ≤ fields 0 ∧ fields 0 ≤ Int.ofNat after
    | .assertion => True
    | .rejected => False := by
  obtain ⟨output, inferred, lower, upper⟩ := checkStep
  have params : Covers paramBounds (fun _ => Int.ofNat payload) := by
    intro i
    change (7 : Int) ≤ Int.ofNat payload ∧ Int.ofNat payload ≤ 9
    exact ⟨Int.ofNat_le.mpr arg.1, Int.ofNat_le.mpr arg.2⟩
  have fields : Covers (fieldBounds before) (fun _ => Int.ofNat s.value) := by
    intro i
    change (0 : Int) ≤ Int.ofNat s.value ∧ Int.ofNat s.value ≤ Int.ofNat before
    exact ⟨Int.ofNat_zero_le _, Int.ofNat_le.mpr value⟩
  have sound := infer_body_sound params ((worker_results_exact _ _ _ _).mp seen) fields inferred
  cases result with
  | normal store =>
    have within := sound 0
    exact ⟨Int.le_trans lower within.1, Int.le_trans within.2 upper⟩
  | assertion | rejected => exact sound

theorem start_bounded : Bounded start := by
  simp [Bounded, start]

theorem step_preserves {body : Body} (first : Checked body 0 39) (second : Checked body 39 78)
    {s t : State} (source : Bounded s) (edge : Step body s t) : Bounded t := by
  obtain ⟨size, payloads, budget⟩ := source
  obtain ⟨slot, outcome⟩ := edge
  cases slot with
  | spinner =>
    simp [AriaScalarAstReplayFixture.atSlot] at outcome
    subst t
    exact ⟨size, payloads, budget⟩
  | worker i =>
    cases selected : s.queue[i]? with
    | none => simp [AriaScalarAstReplayFixture.atSlot, selected] at outcome
    | some payload =>
      have index := (List.getElem?_eq_some_iff.mp selected).1
      have arg := payloads payload (List.mem_of_getElem? selected)
      have shorter := List.length_eraseIdx_of_lt index
      simp only [AriaScalarAstReplayFixture.atSlot, selected, List.mem_map] at outcome
      obtain ⟨result, ran, mapped⟩ := outcome
      cases result with
      | assertion | rejected => simp at mapped
      | normal store =>
        have good {before after : Nat} (checked : Checked body before after) (input : s.value ≤ before) :
            0 ≤ store 0 ∧ store 0 ≤ Int.ofNat after := run_bounded checked input arg ran
        have lengthCases : s.queue.length = 2 ∨ s.queue.length = 1 := by omega
        have finish {upper : Nat} (exit : 0 ≤ store 0 ∧ store 0 ≤ Int.ofNat upper)
            (remaining : upper + 39 * (s.queue.eraseIdx i).length ≤ 78) : Bounded t := by
          simp [exit.1] at mapped
          subst t
          refine ⟨by change (s.queue.eraseIdx i).length ≤ 2; omega, ?_, ?_⟩
          · intro value member
            exact payloads value ((List.eraseIdx_sublist _ _).mem member)
          · have limit : (store 0).toNat ≤ upper := by
              exact Int.ofNat_le.mp (by simpa only [Int.toNat_of_nonneg exit.1] using exit.2)
            change (store 0).toNat + 39 * (s.queue.eraseIdx i).length ≤ 78
            omega
        rcases lengthCases with two | one
        · exact finish (good first (by omega)) (by omega)
        · exact finish (good second (by omega)) (by omega)

theorem reachable_bounded {body : Body} (first : Checked body 0 39) (second : Checked body 39 78)
    {t : State} (path : AriaCond.Path (Step body) start t) : Bounded t := by
  have preserved {s u : State} (travel : AriaCond.Path (Step body) s u) :
      Bounded s → Bounded u := by
    induction travel with
    | refl => exact id
    | cons step _ ih => exact fun h => ih (step_preserves first second h step)
  exact preserved path start_bounded

/-- Every enabled Worker slot in a reachable state is free of the
    arithmetic rejection outcome, including all nondeterministic branches. -/
theorem reachable_worker_no_rejection {body : Body}
    (first : Checked body 0 39) (second : Checked body 39 78)
    {s : State} (path : AriaCond.Path (Step body) start s)
    {i payload : Nat} (selected : s.queue[i]? = some payload) :
    AriaScalarAst.Result.rejected ∉ workerResults body s payload := by
  obtain ⟨_, payloads, budget⟩ := reachable_bounded first second path
  have index := (List.getElem?_eq_some_iff.mp selected).1
  exact fun seen => run_bounded second (by omega)
    (payloads payload (List.mem_of_getElem? selected)) seen

#print axioms reachable_bounded
#print axioms reachable_worker_no_rejection

end AriaWorkerReachableRanges
