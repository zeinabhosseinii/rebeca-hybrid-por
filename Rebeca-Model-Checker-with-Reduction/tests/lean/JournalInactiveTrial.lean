import TimedJournalProof
import NativeMessageIds
import LocalSvi

namespace AriaJournalInactiveTrial

open AriaCond (Path)
open AriaLocalSvi AriaPorSafety AriaTimedJournalProof
open AriaLocalSviStorage AriaNativeRuntimeRefinement AriaNativeMessageIds

/-- Equality of native word buffers at an actor's fixed layout preserves
    its message, sender and argument columns as well as local fields. -/
theorem equal_actor_bytes (expected actual : Words) {slots width : Nat}
    (expectedShape : WellPacked expected slots width)
    (actualShape : WellPacked actual slots width)
    (expectedMessages : ∀ id ∈ expected.messages, id < 4294967296)
    (actualMessages : ∀ id ∈ actual.messages, id < 4294967296)
    (expectedSenders : ∀ id ∈ expected.senders, id < 4294967296)
    (actualSenders : ∀ id ∈ actual.senders, id < 4294967296)
    (bytesEqual : widePack expected = widePack actual) :
    expected = actual := by
  have decoded := congrArg (wideRestore slots width) bytesEqual
  simpa only [wide_snapshot_roundtrip expected expectedShape expectedMessages expectedSenders,
    wide_snapshot_roundtrip actual actualShape actualMessages actualSenders] using decoded

/-- Reject a normal result with changed words before committing its edge.
    A fault or a result with remaining alternatives is not an inert result. -/
def accepts (bytes : S → List (List Nat)) (expected : S) : List (Outcome S) → Bool
  | [.advance result] => decide (bytes expected = bytes result)
  | _ => false

theorem accepted_exact (bytes : S → List (List Nat))
    (injective : ∀ {a b}, bytes a = bytes b → a = b)
    {expected : S} {outcomes : List (Outcome S)}
    (checked : accepts bytes expected outcomes = true) :
    outcomes = [.advance expected] := by
  cases outcomes with
  | nil => simp [accepts] at checked
  | cons outcome rest =>
    cases rest with
    | nil =>
      cases outcome with
      | fault => simp [accepts] at checked
      | advance actual =>
        have same : bytes expected = bytes actual := by simpa [accepts] using checked
        rw [injective same]
    | cons => simp [accepts] at checked

def consumed (tag : Nat) (source : State Store) : State Store :=
  ⟨source.store, remove tag source.queue⟩

/-- Checking omitted prefixes supplies persistence for an isolated local
    queue. A check at just the source does not establish this premise. -/
theorem checked_local_choice
    {handler : Nat → Store → Store → Prop} {source : State Store} {tag : Nat}
    {bad : State Store → Prop}
    (bytes : State Store → List (List Nat))
    (injective : ∀ {a b}, bytes a = bytes b → a = b)
    (execute : State Store → List (Outcome (State Store)))
    (exactDispatch : ∀ {s t}, Step handler s tag t ↔ .advance t ∈ execute s)
    (checks : ∀ s, Avoids (Step handler) tag source s →
      accepts bytes (consumed tag s) (execute s) = true)
    (invisible : ∀ s, bad s → bad (consumed tag s)) :
    PersistentChoice (Step handler) bad source tag := by
  have atPrefix : ∀ {s t}, Avoids (Step handler) tag source s →
      (Step handler s tag t ↔ t = consumed tag s) := by
    intro s t path
    rw [exactDispatch, accepted_exact bytes injective (checks s path)]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro s path
    exact ⟨consumed tag s, (atPrefix path).mpr rfl⟩
  · intro s t finish skipped avoided different other chosen
    have output := (atPrefix (Avoids.snoc avoided different other)).mp chosen
    subst finish
    refine ⟨consumed tag s, (atPrefix avoided).mpr rfl, ?_⟩
    cases other with
    | @dispatch _ _ result queued effect =>
      have retained := mem_remove.mpr ⟨queued, different⟩
      have moved := Step.dispatch (source := consumed tag s) (tag := skipped) retained effect
      simpa only [consumed, remove_comm] using moved
  · intro s t path chosen observed
    exact (atPrefix path).mp chosen ▸ invisible s observed

/-- Full fallbacks cover all edges; partial rows use checked local choices
    and a strict decrease in queue length. This yields the common error
    reachability theorem for observations stable under an inert removal. -/
theorem checked_local_policy_preserves_errors
    (handler : Nat → Store → Store → Prop)
    (pick : State Store → Option Nat) (capacity : Nat) (bad : State Store → Prop)
    (bytes : State Store → List (List Nat))
    (injective : ∀ {a b}, bytes a = bytes b → a = b)
    (execute : Nat → State Store → List (Outcome (State Store)))
    (exactDispatch : ∀ {s t tag}, Step handler s tag t ↔ .advance t ∈ execute tag s)
    (picks : ∀ s tag, pick s = some tag →
      tag ∈ s.queue ∧ s.queue.length ≤ capacity ∧
        ∀ other, Avoids (Step handler) tag s other →
          accepts bytes (consumed tag other) (execute tag other) = true)
    (invisible : ∀ s tag, bad s → bad (consumed tag s)) (initial : State Store) :
    (∃ t, Path (Erase (Step handler)) initial t ∧ bad t) ↔
      ∃ t, Path (Erase (SelectedStep handler pick)) initial t ∧ bad t := by
  apply certified_por_preserves_errors ?_ initial
  refine ⟨fun chosen => chosen.1, fun s => min s.queue.length capacity, capacity,
    fun _ => Nat.min_le_right _ _, ?_⟩
  intro source
  cases chosen : pick source with
  | none => exact Or.inl (fun _ _ step => ⟨step, Or.inl chosen⟩)
  | some tag =>
    obtain ⟨present, within, checks⟩ := picks source tag chosen
    refine Or.inr ⟨tag, checked_local_choice bytes injective (execute tag)
      exactDispatch checks (fun s => invisible s tag), ?_⟩
    intro t step
    refine ⟨⟨step, Or.inr chosen⟩, ?_⟩
    cases step
    change min (remove tag source.queue).length capacity < min source.queue.length capacity
    rw [Nat.min_eq_left within]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (remove_shorter present)

#print axioms equal_actor_bytes
#print axioms accepted_exact
#print axioms checked_local_choice
#print axioms checked_local_policy_preserves_errors

end AriaJournalInactiveTrial
