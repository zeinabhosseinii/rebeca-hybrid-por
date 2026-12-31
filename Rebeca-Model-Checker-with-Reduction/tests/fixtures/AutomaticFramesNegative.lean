import JournalAutomaticFrames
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
end AutomaticFramesNegative
