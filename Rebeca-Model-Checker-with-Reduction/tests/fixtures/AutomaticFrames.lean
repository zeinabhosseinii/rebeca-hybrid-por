import JournalAutomaticFrames
namespace AutomaticFramesTest
open AriaAutomaticFrames
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def parsed := AriaAutomaticFrames.read ast full online
def c := parsed.get (by native_decide)
theorem evidence : Evidence c (fun _ => 0) := by native_decide
def guarantee := reference_sound c _ evidence
#eval (c.states.length,c.emitted.length,c.graphs.raw.length,c.graphs.rows.length)
example : (AriaAutomaticFrames.read ast (full.replace "FTTS_AUDIT COMPLETE" "") online).isNone = true :=
  by native_decide
end AutomaticFramesTest
