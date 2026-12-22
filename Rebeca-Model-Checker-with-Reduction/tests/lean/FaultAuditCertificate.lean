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

def encode : Vertex Nat → Nat
  | .live id => live id
  | .observed reason => fault reason

theorem encode_injective {a b : Vertex Nat} (same : encode a = encode b) : a = b := by
  cases a <;> cases b
  · simp only [encode, live] at same
    congr 1
    omega
  · simp only [encode, live, fault] at same
    omega
  · simp only [encode, live, fault] at same
    omega
  · exact congrArg Vertex.observed (fault_injective.mp same)

def auditVertices (states : List Nat) : List Nat :=
  states.map live ++ (List.range 9).map (fun code => 2 * code + 1)

private theorem listed_live {states : List Nat} {s : Nat} :
    live s ∈ auditVertices states ↔ s ∈ states := by
  simp only [auditVertices, List.mem_append, List.mem_map, live]
  constructor
  · rintro (⟨t, member, same⟩ | ⟨code, _, same⟩)
    · have h : t = s := by omega
      exact h ▸ member
    · omega
  · intro member
    exact Or.inl ⟨s, member, rfl⟩

private def Covered (states : List Nat) : Vertex Nat → Prop
  | .live s => s ∈ states
  | .observed _ => True

private theorem include_edge (covered : Covered states a) (edge : graph reference a label b) :
    step (edgesOf states reference) (encode a) label (encode b) := by
  cases a with
  | observed _ => contradiction
  | live s =>
    change s ∈ states at covered
    cases b with
    | live t => exact List.mem_flatMap.mpr ⟨s, covered, List.mem_map.mpr ⟨(label, .advance t), edge, rfl⟩⟩
    | observed f => exact List.mem_flatMap.mpr ⟨s, covered, List.mem_map.mpr ⟨(label, .fault f), edge, rfl⟩⟩

private theorem reflect_edge
    (edge : step (edgesOf states reference) (encode a) label code) :
    ∃ b, graph reference a label b ∧ encode b = code := by
  obtain ⟨s, _, row⟩ := List.mem_flatMap.mp edge
  obtain ⟨⟨action, outcome⟩, member, equal⟩ := List.mem_map.mp row
  have components : live s = encode a ∧ action = label ∧ target outcome = code := by
    simpa only [Prod.mk.injEq] using equal
  have source : Vertex.live s = a := encode_injective components.1
  subst a
  obtain ⟨_, rfl, finish⟩ := components
  cases outcome with
  | advance t => exact ⟨.live t, member, finish⟩
  | fault f => exact ⟨.observed f, member, finish⟩

private theorem paths_encode
    (closed : ∀ s a t, step (edgesOf states reference) s a t → t ∈ auditVertices states) :
    ∀ {a b}, Path (Erase (graph reference)) a b → Covered states a →
      Path (Erase (step (edgesOf states reference))) (encode a) (encode b) := by
  intro a b run
  induction run with
  | refl => exact fun _ => .refl _
  | @cons s t u edge _ ih =>
    intro known
    obtain ⟨label, raw⟩ := edge
    have numbered := include_edge known raw
    have reachable := closed _ _ _ numbered
    have next : Covered states t := by
      cases t with
      | live id => exact listed_live.mp reachable
      | observed _ => trivial
    exact .cons ⟨label, numbered⟩ (ih next)

private theorem paths_decode
    (run : Path (Erase (step (edgesOf states reference))) code finish) :
    ∀ a, encode a = code →
      ∃ b, Path (Erase (graph reference)) a b ∧ encode b = finish := by
  induction run with
  | refl => exact fun a h => ⟨a, .refl _, h⟩
  | cons edge _ ih =>
    intro a same
    obtain ⟨label, recorded⟩ := edge
    obtain ⟨next, edge, identified⟩ := reflect_edge (same ▸ recorded)
    obtain ⟨b, rest, finish⟩ := ih next identified
    exact ⟨b, .cons ⟨label, edge⟩ rest, finish⟩

def checkAudit (initial : Nat) (states : List Nat) (reference : Expansion Nat) (full kept : List Edge)
    (rank observe : Nat → Nat) (decision : Nat → Decision) (ceiling : Nat) : Bool :=
  decide (initial ∈ states) &&
    decide (full = edgesOf states reference) &&
    full.all (fun edge => decide (edge.2.2 ∈ auditVertices states)) &&
    (auditVertices states).all (fun id => decide (rank id ≤ ceiling)) &&
    check (auditVertices states) full kept rank (view observe) decision

/-- Acceptance preserves observations of the reference transition system itself.
    No pre-enumerated list of reachable reference states is assumed adequate. -/
theorem accepted_audit_preserves_observations
    (accepted : checkAudit initial states reference full kept rank observe decision ceiling = true)
    (bad : Nat → Prop) :
    full = edgesOf states reference ∧
      ((∃ t, Path (Erase (graph reference)) (.live initial) t ∧ bad (view observe (encode t))) ↔
       ∃ t, Path (Erase (step kept)) (live initial) t ∧ bad (view observe t)) := by
  simp only [checkAudit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨⟨start, same⟩, closed⟩, bounded⟩, passed⟩ := accepted
  subst full
  refine ⟨rfl, Iff.trans ?_ (checked_choices_preserve_observations passed ceiling bounded
    (fun s a t edge => closed (s, a, t) edge) bad (live initial))⟩
  constructor
  · rintro ⟨t, run, observed⟩
    exact ⟨encode t, paths_encode (fun s a t edge => closed (s, a, t) edge) run start, observed⟩
  · rintro ⟨code, run, observed⟩
    obtain ⟨t, legal, equal⟩ := paths_decode run (.live initial) rfl
    exact ⟨t, legal, equal.symm ▸ observed⟩

/-- The executable audit uses modeled native dispatches. Its conclusion uses
    the unrestricted reference scheduler and reference handler semantics. -/
theorem checked_dispatch_audit
    (schedule : Nat → List (Candidate lookup Nat)) (drained : Nat → Bool)
    (select : SelectLayouts)
    (accepted : checkAudit initial states (batch (nativeDispatch select) schedule drained)
      full kept rank observe decision ceiling = true)
    (bad : Nat → Prop) :
    full = edgesOf states (batch referenceDispatch schedule drained) ∧
      ((∃ t, Path (Erase (graph (batch referenceDispatch schedule drained)))
          (.live initial) t ∧ bad (view observe (encode t))) ↔
       ∃ t, Path (Erase (step kept)) (live initial) t ∧ bad (view observe t)) := by
  rw [batch_exact select schedule drained] at accepted
  exact accepted_audit_preserves_observations accepted bad

/-- A completed reduced worklist can certify absence of an observation.
    Its visited set must cover the initial state and every retained successor. -/
def checkCompleted (initial : Nat) (kept : List Edge) (seen : List Nat)
    (observe : Nat → Nat) (reject : Nat → Bool) : Bool :=
  decide (live initial ∈ seen) &&
  kept.all (fun (s, _, t) => decide (s ∈ seen → t ∈ seen)) &&
  seen.all (fun s => !reject (view observe s))

theorem checked_audit_safe
    (accepted : checkAudit initial states reference full kept rank observe decision ceiling = true)
    (finished : checkCompleted initial kept seen observe reject = true) :
    ¬ ∃ t, Path (Erase (graph reference)) (.live initial) t ∧
      reject (view observe (encode t)) = true := by
  simp only [checkCompleted, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true] at finished
  obtain ⟨⟨initialSeen, closed⟩, clean⟩ := finished
  intro witnessed
  obtain ⟨t, run, error⟩ :=
    (accepted_audit_preserves_observations accepted (fun code => reject code = true)).2.mp witnessed
  have visit {a b} (path : Path (Erase (step kept)) a b) : a ∈ seen → b ∈ seen := by
    induction path with
    | refl => exact id
    | @cons s t u edge _ ih =>
      obtain ⟨label, valid⟩ := edge
      exact fun known => ih (closed (s, label, t) valid known)
  have noError := clean t (visit run initialSeen)
  rw [error] at noError
  contradiction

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
#print axioms checked_audit_safe

end AriaFaultAuditCertificate
