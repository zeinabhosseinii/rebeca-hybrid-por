import JournalQueueProducer

namespace QueueFaults
open AriaProjection AriaReport AriaFinitePor AriaFaultAuditCertificate AriaTimedJournalProof
open AriaQueueProducer AriaCond AriaPorSafety

def methods : Methods :=
  ⟨include_str "projectSyntax.jvm", include_str "projectType.jvm",
   include_str "syntaxList.jvm", include_str "node.jvm"⟩
def ast := include_str "Model.json"
def base := include_str "full.scoped"
def online := include_str "online.scoped"
def capture := (readProjected methods ast base online).get (by native_decide)

-- One real partial commitment. Two occurrences have the same target,
-- and another is a self-loop. Keep the full ordered list, including faults.
theorem branches :
    capture.graphs.rows.length = 1 ∧ capture.emitted.length = 13 ∧
    capture.graphs.raw = [(0,1,2), (2,2,6), (2,2,6), (2,2,2),
      (2,2,fault .assertion), (2,2,fault .queueOverflow), (6,0,fault .deadlock)] :=
  by native_decide

theorem errors (f : Failure) (hit : f ∈ [.assertion,.queueOverflow,.deadlock]) :
    Path (Erase (step capture.graphs.raw)) 0 (fault f) := by
  rw [branches.2.2]
  have first : step [(0,1,2), (2,2,6), (2,2,6), (2,2,2),
      (2,2,fault .assertion), (2,2,fault .queueOverflow), (6,0,fault .deadlock)] 0 1 2 :=
    by exact List.mem_cons_self
  refine .cons ⟨1,first⟩ ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact .cons ⟨2,by simp [step]⟩ (.refl _)
  · exact .cons ⟨2,by simp [step]⟩ (.refl _)
  · exact .cons (b := 6) ⟨2,by simp [step]⟩ (.cons ⟨0,by simp [step]⟩ (.refl _))

-- Remove an identical outcome, a loop, or one terminal failure at a time.
def reject (line : String) :=
  (audit methods ast base (online.replace (line ++ "\n") "")).isNone
example : reject "FTTS_AUDIT ATTEMPT 2_0 1 0 1 1 advance 3_0" = true := by native_decide
example : reject "FTTS_AUDIT ATTEMPT 2_0 1 0 2 1 advance 2_0" = true := by native_decide
example : reject "FTTS_AUDIT ATTEMPT 2_0 1 0 3 1 fault assertion" = true := by native_decide
example : reject "FTTS_AUDIT ATTEMPT 2_0 1 0 4 0 fault queueOverflow" = true := by native_decide
example : reject "FTTS_AUDIT QUIESCENT 3_0" = true := by native_decide

-- A late state cannot be dequeued before it is discovered.
example : drive (recordedOrder [0,3,1,2]) (AriaWorklist.localEdges capture.emitted)
    4 [] [0] ≠ some [0,3,1,2] := by native_decide
example : drive (recordedOrder [0,2,1,3]) (AriaWorklist.localEdges capture.emitted)
    4 [] [0] = some [0,2,1,3] := by native_decide
example : drive (recordedOrder [0,1,2,3]) (AriaWorklist.localEdges capture.emitted)
    3 [] [0] = none := by native_decide

-- Rearrange complete blocks, keeping each edge from the native run.
-- The second order is legal. The third pops state 3 before discovery.
def replayBlocks (ids : List Nat) :=
  scanRows capture.ref ids [] [0] (ids.flatMap (AriaWorklist.localEdges capture.emitted))

example : scanRows capture.ref [0,1,2,3] [] [0] capture.emitted = true := by native_decide
example : replayBlocks [0,2,1,3] = true := by native_decide
example : replayBlocks [0,3,1,2] = false := by native_decide
example : replayBlocks [0,1,1,2,3] = false := by native_decide
example : scanRows capture.ref [0,1,2,3] [] [0] (capture.emitted.eraseIdx 2) = false :=
  by native_decide
example : scanRows capture.ref [0,1,2,3] [] [0] (capture.emitted.dropLast) = false :=
  by native_decide
example : scanRows capture.ref [0,1,2,3] [] [0] (capture.emitted ++ [(6,0,15)]) = false :=
  by native_decide
end QueueFaults
