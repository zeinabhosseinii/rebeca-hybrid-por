import TimedJournalProof

namespace AriaFaultAuditCertificate

open AriaCond AriaPorSafety AriaFinitePor AriaTimedJournalProof

/-- Live state IDs are even. Each terminal fault has its own odd ID. -/
def faultOffset : Failure → Nat
  | .assertion => 0
  | .queueOverflow => 1
  | .numericOverflow => 2
  | .zeroDivisor => 3
  | .invalidShift => 4
  | .clockOverflow => 5
  | .deadlineMissed => 6
  | .deadlock => 7
  | .arrayBounds => 8

def live (id : Nat) : Nat := 2 * id
def fault (reason : Failure) : Nat := 2 * faultOffset reason + 1

def target : Outcome Nat → Nat
  | .advance id => live id
  | .fault reason => fault reason

def edgesOf (states : List Nat) (expand : Expansion Nat) : List Edge :=
  states.flatMap fun s => (expand s).map fun (action, result) => (live s, action, target result)

/-- State observations and fault categories occupy disjoint sets. -/
def view (observe : Nat → Nat) (node : Nat) : Nat :=
  if node % 2 = 0 then live (observe (node / 2)) else node

@[simp] theorem view_live (observe : Nat → Nat) (s : Nat) :
    view observe (live s) = live (observe s) := by
  simp [view, live]

@[simp] theorem view_fault (observe : Nat → Nat) (reason : Failure) :
    view observe (fault reason) = fault reason := by
  simp [view, fault]

theorem fault_injective {a b : Failure} : fault a = fault b ↔ a = b := by
  cases a <;> cases b <;> decide

def checkAudit (states : List Nat) (reference : Expansion Nat) (full kept : List Edge)
    (rank observe : Nat → Nat) (decision : Nat → Decision) (ceiling : Nat) : Bool :=
  let vertices := states.map live ++ (List.range 9).map (fun code => 2 * code + 1)
  (decide (full = edgesOf states reference)) &&
    full.all (fun edge => decide (edge.2.2 ∈ vertices)) &&
    vertices.all (fun id => decide (rank id ≤ ceiling)) &&
    check vertices full kept rank (view observe) decision

/-- An accepted audit has exactly the supplied reference rows, and the
    finite decision certificate preserves each recorded observation. -/
theorem accepted_audit_preserves_observations
    (accepted : checkAudit states reference full kept rank observe decision ceiling = true)
    (initial : Nat) (bad : Nat → Prop) :
    full = edgesOf states reference ∧
      ((∃ t, Path (Erase (step (edgesOf states reference))) (live initial) t ∧ bad (view observe t)) ↔
       ∃ t, Path (Erase (step kept)) (live initial) t ∧ bad (view observe t)) := by
  simp only [checkAudit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨same, closed⟩, bounded⟩, passed⟩ := accepted
  refine ⟨same, ?_⟩
  rw [← same]
  exact checked_choices_preserve_observations passed ceiling bounded
    (fun s a t edge => closed (s, a, t) edge) bad (live initial)

/-- The same certificate can compare against an executable FTTS schedule
    with checked sends, arithmetic and the deadline guard. -/
theorem checked_dispatch_audit
    (schedule : Nat → List (Candidate lookup Nat)) (drained : Nat → Bool)
    (select : SelectLayouts)
    (accepted : checkAudit states (batch (nativeDispatch select) schedule drained)
      full kept rank observe decision ceiling = true)
    (initial : Nat) (bad : Nat → Prop) :
    full = edgesOf states (batch referenceDispatch schedule drained) ∧
      ((∃ t, Path (Erase (step (edgesOf states (batch referenceDispatch schedule drained))))
          (live initial) t ∧ bad (view observe t)) ↔
       ∃ t, Path (Erase (step kept)) (live initial) t ∧ bad (view observe t)) := by
  rw [batch_exact select schedule drained] at accepted
  exact accepted_audit_preserves_observations accepted initial bad

theorem absolute_time_bundle_exact (current saved : AriaNativeTimeBundles.Frame) :
    (current.clock = saved.clock ∧
      AriaNativeTimeBundles.CellsMatch 0 current.pending saved.pending) ↔ saved = current := by
  constructor
  · rintro ⟨clock, cells⟩
    exact (AriaNativeTimeBundles.zero_time_bundle_reuse current saved clock).mp cells
  · intro same
    subst saved
    exact ⟨rfl, (AriaNativeTimeBundles.zero_time_bundle_reuse current current rfl).mpr rfl⟩

/-- The unwind path uses the same carry as successful completion.
    The runtime obligation is that the throwing attempt has recorded
    exactly the prefix it executed. -/
theorem throwing_choice_carry_exact
    {tree : AriaUntimedReplay.Tree Failure}
    {path : List AriaNativeDynamicReplay.Cursor} {failure : Failure}
    {frames : List (AriaNativeRuntimeInvariants.ChoiceFrame Failure)}
    (visited : AriaNativeDynamicReplay.Visit tree path failure frames)
    (unused : List AriaNativeDynamicReplay.Cursor) :
    AriaNativeDynamicReplay.bump ((path ++ unused).take path.length).reverse =
      (AriaNativeRuntimeInvariants.advance frames).map fun (_, remaining) =>
        remaining.map AriaNativeDynamicReplay.ChoiceFrame.cursor :=
  AriaNativeDynamicReplay.finish_completed_attempt visited unused

#print axioms checked_dispatch_audit

end AriaFaultAuditCertificate
