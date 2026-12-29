import JournalNativeReplay

namespace AriaCommitLoop

/-- Only the prefix from the for header through changeOrder is interpreted.
    The rest of an iteration may reject the candidate. -/
inductive Prefix where
  | visit
  | skipEquivalent
  deriving DecidableEq

def header := "for (size_t ai = 0; ai < candidate.alternatives.size() && tryMoreCandidates; ai++) {"

def extract (cpp : String) : Option Prefix := do
  let [_,body] := cpp.splitOn header | none
  let pre :: _ :: _ := body.splitOn "changeOrder(r, alternativesCounter);" | none
  let lines := (pre.splitOn "\n").map String.trim |>.filter (!·.isEmpty)
  match lines with
  | ["int alternativesCounter = candidate.alternatives[ai];", "do {"] => some .visit
  | ["int alternativesCounter = candidate.alternatives[ai];",
     "if (ai > 0 && candidate.alternatives[ai - 1] + 1 == alternativesCounter &&",
     "isEquivalentQueueAlternative(r, alternativesCounter)) continue;", "do {"] =>
       some .skipEquivalent
  | _ => none

/-- A failing body aborts publication. A successful body supplies the
    target for this occurrence, which may coincide with an earlier target. -/
def execute (mode : Prefix) (equivalent : Nat → Bool) (body : Nat → Option Nat)
    (prev : Option Nat) : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | k :: ks => do
    if mode == .skipEquivalent && prev.any (fun p => p+1 == k) && equivalent k then
      execute mode equivalent body (some k) ks
    else
      let dst ← body k
      let more ← execute mode equivalent body (some k) ks
      return (k,dst) :: more

theorem audit_prefix_exact (source : extract cpp = some .visit)
    (run : (extract cpp).bind (fun mode => execute mode equivalent body prev slots) = some pairs) :
    pairs.map Prod.fst = slots ∧ slots.mapM body = some (pairs.map Prod.snd) := by
  rw [source] at run
  change execute .visit equivalent body prev slots = some pairs at run
  induction slots generalizing prev pairs with
  | nil =>
    simp [execute] at run
    subst pairs
    simp
  | cons k ks ih =>
    cases h : body k with
    | none => simp [execute,h] at run
    | some dst =>
      cases t : execute .visit equivalent body (some k) ks with
      | none => simp [execute,h,t] at run
      | some rest =>
        simp [execute,h,t] at run
        subst pairs
        obtain ⟨fst,snd⟩ := ih t
        simp [List.mapM_cons,h,fst,snd]

#print axioms audit_prefix_exact
end AriaCommitLoop
