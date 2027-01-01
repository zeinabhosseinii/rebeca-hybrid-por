import JournalLocalEvidence
namespace AutomaticFramesNegative
open AriaAutomaticFrames
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def c := (AriaAutomaticFrames.read ast full online).get (by native_decide)
example : Evidence c (fun _ => 0) := by native_decide
example : ¬ Evidence c id := by native_decide

-- The two choices of the tick handler produce the same destination.
-- Losing one occurrence leaves the reachability set unchanged.
def duplicate := (c.graphs.raw.find? (fun e => c.graphs.raw.count e > 1)).get (by native_decide)
def fewer : Graphs := {c.graphs with raw := c.graphs.raw.erase duplicate}
example : (∀ e ∈ c.graphs.raw, e ∈ fewer.raw) := by native_decide
example : ¬ Obligations fewer (fun _ => 0) := by native_decide

example : ¬ AriaLocalEvidence.Local {c with graphs := fewer} (fun _ => 0) := by native_decide
example : ¬ AriaLocalEvidence.Local c id := by native_decide
example : AriaPublication.check ast full online = true := by native_decide

-- Remove one occurrence only, preserving the compact summary and all
-- destinations. The old reader did not use the individual step markers.
def stripOne : List String → List String
  | [] => []
  | x::xs => if x.startsWith "POR_COMMITTED_STEP " then xs else x :: stripOne xs

def missingStep := String.intercalate "\n" (stripOne (online.splitOn "\n"))
example : (AriaAutomaticFrames.read ast full missingStep).isSome = true := by native_decide
example : AriaPublication.check ast full missingStep = false := by native_decide
example : AriaPublication.check ast full
    (online.replace "POR_COMMITTED_STEP " "POR_COMMITTED_STEP state=0 actor=wrong slot=9\nPOR_COMMITTED_STEP ") =
      false := by native_decide

example : AriaPublication.check ast (full.replace "FTTS_AUDIT END_ROW" "DROPPED") online =
    false := by native_decide
example : AriaPublication.check ast full
    (online.replace "FTTS_AUDIT END_ROW " "FTTS_AUDIT END_ROW wrong_") = false := by native_decide
example : AriaPublication.check ast (full ++ "\nFTTS_AUDIT ROW 99_0") online =
    false := by native_decide
example : AriaPublication.check ast full
    (online.replace "POR_COMMITTED_STEP " "POR_COMMITTED_STEP_WRONG ") = false := by native_decide
end AutomaticFramesNegative
