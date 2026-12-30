import JournalPathCoverage

namespace WorklistCoverage
open AriaPathCoverage AriaTimedJournalProof AriaFinitePor AriaFaultAuditCertificate

-- Same action, distinct leaves, a back edge, and a terminal assertion.
def ref : Expansion Nat
  | 0 => [(4,.advance 1),(4,.advance 2)]
  | 1 => [(5,.advance 0)]
  | _ => [(6,.fault .assertion)]

theorem finished : Drain ref [] [0] [1,2,0] := by
  apply Drain.pop (later := [2,1])
  · simp
  · simp [ref]; intro a t h; rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  apply Drain.pop (later := [1])
  · simp
  · simp [ref]
  apply Drain.pop (later := [])
  · simp
  · simp [ref]
  exact .stop

example : ¬ Drain ref [] [0] [1,0] := by
  intro h
  have miss := (drained h).2 0 (by simp) (by simp) 4 2 (by simp [ref])
  simp at miss

example (events : List (Nat × Nat)) :
    Run id (step ([1,2,0].flatMap fun s => (row ref s).reverse)) (live 0) events ↔
      Run encode (graph ref) (.live 0) events :=
  drained_paths (emit := fun s => (row ref s).reverse) finished
    (fun _ _ => List.reverse_perm _) events
end WorklistCoverage
