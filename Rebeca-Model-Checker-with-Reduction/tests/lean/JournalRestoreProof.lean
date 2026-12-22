import VerifiedJournalResult
import JournalRuntimeBoundary

namespace AriaJournalRestoreProof

open AriaCond AriaCycle AriaLocalSviStorage AriaNativeRuntimeRefinement
open AriaTimedJournalProof

/-- The runtime compares the entire canonical byte extent, including
    padding. In the packed layout model equality detects any change to
    message IDs, sender IDs, payloads or the state-variable bytes. -/
def checkRestored (saved : List Nat) (restored : Words) (padding : Nat) : Bool :=
  decide (pack restored ++ List.replicate padding 0 = saved)

theorem checked_words_exact (original restored : Words) (padding : Nat)
    (originalShape : WellPacked original slots width)
    (restoredShape : WellPacked restored slots width)
    (accepted : checkRestored (pack original ++ List.replicate padding 0) restored padding = true) :
    restored = original := by
  have equal := of_decide_eq_true accepted
  have packed : pack restored = pack original := List.append_cancel_right equal
  exact (packed_eq_iff restoredShape originalShape).mp packed

/-- This applies to arbitrary bodies of the reference handler language
    once the generator has supplied their interpretation of snapshot data. -/
theorem restored_handler_exact (select : SelectLayouts) (body : Words → Handler lookup S)
    (original restored : Words) (padding : Nat)
    (originalShape : WellPacked original slots width)
    (restoredShape : WellPacked restored slots width)
    (accepted : checkRestored (pack original ++ List.replicate padding 0) restored padding = true) :
    nativeBody select (body restored) = referenceBody (body original) := by
  rw [checked_words_exact original restored padding originalShape restoredShape accepted]
  exact body_exact select (body original)

/-- A completed search from a target supplies a certificate that its
    reachable region excludes the source of the tentative commit. -/
def checkAvoids (edge : Nat → List Nat) (source target : Nat) (visited : List Nat) : Bool :=
  decide (target ∈ visited ∧ source ∉ visited) &&
    visited.all (fun vertex => (edge vertex).all (fun next => decide (next ∈ visited)))

theorem checked_no_path (edge : Nat → List Nat) (source target : Nat) (visited : List Nat)
    (passed : checkAvoids edge source target visited = true) :
    ¬ Path (fun s t => t ∈ edge s) target source := by
  simp only [checkAvoids, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at passed
  have visit {a b} (path : Path (fun s t => t ∈ edge s) a b) : a ∈ visited → b ∈ visited := by
    induction path with
    | refl => exact id
    | @cons a b finish step _ ih => exact fun visitedA => ih (passed.2 a visitedA b step)
  exact fun path => passed.1.2 (visit path passed.1.1)

theorem checked_commit_preserves_acyclicity (edge : Nat → List Nat) (source : Nat)
    (targets : List Nat) (closed : Nat → List Nat)
    (prior : Acyclic fun s t => t ∈ edge s)
    (accepted : targets.all (fun target => checkAvoids edge source target (closed target)) = true) :
    Acyclic (Added (fun s t => t ∈ edge s) source (· ∈ targets)) := by
  apply commit_batch_preserves_acyclicity prior
  intro target member
  exact checked_no_path edge source target (closed target) (List.all_eq_true.mp accepted _ member)

#print axioms restored_handler_exact
#print axioms checked_commit_preserves_acyclicity

end AriaJournalRestoreProof
