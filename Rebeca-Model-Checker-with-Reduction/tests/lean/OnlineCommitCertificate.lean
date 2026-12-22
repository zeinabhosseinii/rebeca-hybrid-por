import CycleProviso
import FinitePorPolicy

namespace AriaOnlineCommitCertificate

open AriaCond AriaCycle AriaFinitePor

structure Row where
  source : Nat
  chosen : List Nat
  targets : List Nat
  deriving DecidableEq

def recorded (rows : List Row) : List (Nat × Nat) :=
  rows.flatMap fun row => row.targets.map (row.source, ·)

def committed (online : List Edge) (sources : List Nat) : List (Nat × Nat) :=
  (online.filter fun edge => decide (edge.1 ∈ sources)).map fun (s, _, t) => (s, t)

/-- Check the native commit records against the independently decoded
    retained graph. Rejected trials and full rows contribute no entries. -/
def checkTranscript (rows : List Row) (online : List Edge) (choices : List (Nat × List Nat))
    (rank : Nat → Nat) : Bool :=
  let sources := choices.map Prod.fst
  let actual := recorded rows
  let expected := committed online sources
  decide (rows.map (fun row => (row.source, row.chosen)) = choices ∧ sources.Nodup) &&
    actual.all (fun edge => decide (edge ∈ expected ∧ rank edge.2 < rank edge.1)) &&
    expected.all (fun edge => decide (edge ∈ actual))

theorem checked_transcript_exact
    (accepted : checkTranscript rows online choices rank = true) :
    (∀ edge, edge ∈ recorded rows ↔ edge ∈ committed online (choices.map Prod.fst)) ∧
    (∀ s t, (s, t) ∈ committed online (choices.map Prod.fst) → rank t < rank s) := by
  simp only [checkTranscript, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  exact ⟨fun edge => ⟨fun member => (accepted.1.2 edge member).1, accepted.2 edge⟩,
    fun s t member => (accepted.1.2 (s, t) (accepted.2 (s, t) member)).2⟩

theorem checked_partial_acyclic
    (accepted : checkTranscript rows online choices rank = true) :
    Acyclic (fun s t => (s, t) ∈ committed online (choices.map Prod.fst)) := by
  have decreases := (checked_transcript_exact accepted).2
  have nonIncreasing {s t : Nat}
      (path : Path (fun a b => (a, b) ∈ committed online (choices.map Prod.fst)) s t) :
      rank t ≤ rank s := by
    induction path with
    | refl => exact Nat.le_refl _
    | cons edge _ ih => exact Nat.le_trans ih (Nat.le_of_lt (decreases _ _ edge))
  intro s t edge back
  exact Nat.not_le_of_gt (decreases s t edge) (nonIncreasing back)

def matchesDecision (vertices : List Nat) (decision : Nat → Decision) (row : Row) : Bool :=
  decide (row.source ∈ vertices) &&
    match decision row.source with
    | .full => false
    | .reduced chosen _ => chosen == row.chosen

/-- Connect the exact recorded choice to the checked row. Visibility and
    commutation quantify over all prefixes that avoid the recorded choice. -/
theorem checked_native_commit_obligations {vertices : List Nat} {full retained : List Edge}
    {rank observe : Nat → Nat} {decision : Nat → Decision} {rows : List Row}
    (passed : check vertices full retained rank observe decision = true)
    (aligned : rows.all (matchesDecision vertices decision) = true)
    {row : Row} (recordedRow : row ∈ rows) (bad : Nat → Prop) :
    AriaPorActionSets.PersistentSet (step full) (fun s => bad (observe s))
      row.source (fun a => a ∈ row.chosen) ∧
    (∀ {s a t}, AriaPorActionSets.AvoidsSet (step full) (fun c => c ∈ row.chosen) row.source s →
      a ∈ row.chosen → step full s a t → observe s = observe t) ∧
    (∀ {a t}, a ∈ row.chosen → step full row.source a t →
      step retained row.source a t ∧ rank t < rank row.source) := by
  have matched := List.all_eq_true.mp aligned row recordedRow
  simp only [matchesDecision, Bool.and_eq_true, decide_eq_true_eq] at matched
  cases mode : decision row.source with
  | full =>
    simp [mode] at matched
  | reduced chosen avoiding =>
    have same : chosen = row.chosen := by simpa [mode] using matched.2
    subst chosen
    exact checked_decision_obligations passed matched.1 mode bad

#print axioms checked_native_commit_obligations
#print axioms checked_partial_acyclic

end AriaOnlineCommitCertificate
