import JournalJavaArraySend
open AriaJournalJavaArraySend AriaFinitePor AriaFaultAuditCertificate
open AriaJournalTranscriptProducer (completeFrontier)
namespace FirstFault

def ast := include_str "First.json"
def ready : Nat → List AriaJournalReadyFrames.Frame
  | 0 => [⟨⟨1,0,1,0,2147483647⟩,0,[]⟩]
  | _ => []
def raw : List Edge := [(live 0,1,fault .assertion)]
def tailEdge : Edge := (live 1,0,fault .deadlock)
def full : List Edge := raw ++ [(live 0,1,live 1), tailEdge]
def seen := [live 0, fault .assertion]
def run (frontier : List Nat) :=
  strictRun ast [[0]] 4 [0,1] ready full raw (fun _ => 0) seen [] frontier

theorem fullAccepted : strictRun ast [[0]] 4 [0,1] ready full full (fun _ => 0)
    [live 0,live 1,fault .assertion,fault .deadlock] [] [] = some full := by native_decide
def fullPreserves := strict_sound fullAccepted

-- The audit trace is independently checked against the native attempts.
-- The second branch must exist before frontier completion is attempted.
def audited : List Edge := [(live 0,1,fault .assertion), (live 0,1,live 1),
  (live 1,0,fault .deadlock)]
theorem branchAccepted : strictRun ast [[0]] 4 [0,1] ready full audited (fun _ => 0)
    [live 0,live 1,fault .assertion,fault .deadlock] [] [] = some audited := by native_decide
def branchPreserves := strict_sound branchAccepted

-- Negative control: the ordinary first-error trace remains incomplete.
theorem noCompletion (frontier : List Nat) : run frontier = none := by
  have empty : run [] = none := by native_decide
  have last : run [live 1] = none := by native_decide
  by_cases h : live 0 ∈ frontier
  · have invalid : completeFrontier full raw [] frontier = none := by
      unfold completeFrontier
      split
      · rename_i all
        have bad := List.all_eq_true.mp all (live 0) h
        simp [raw] at bad
      · rfl
    simp [run, strictRun, invalid]
  · have ok : completeFrontier full raw [] frontier =
        if live 1 ∈ frontier then some (raw ++ [tailEdge]) else some raw := by
      have valid : ∀ s ∈ frontier, live 0 ≠ s := fun s hs eq => h (eq.symm ▸ hs)
      by_cases lastIn : live 1 ∈ frontier <;>
        simp [completeFrontier, full, raw, tailEdge, h, lastIn, valid]
    have first : completeFrontier full raw [] [] = some raw := by native_decide
    have second : completeFrontier full raw [] [live 1] = some (raw ++ [tailEdge]) := by native_decide
    unfold run strictRun at empty last ⊢
    rw [ok]
    split
    · rwa [second] at last
    · rwa [first] at empty
end FirstFault
