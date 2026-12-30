import JournalPayloadProbe
open AriaPayloadProbe AriaNativeReplay
namespace PayloadProbeTest
def fullLog := include_str "full.payload"
def onlineLog := include_str "online.payload"
theorem fullOK : check fullLog = true := by native_decide
theorem onlineOK : check onlineLog = true := by native_decide
example : check "PAYLOAD 0 3 8 0 1 1" = false := by native_decide
example : check "PAYLOAD 0 3 8 0 1 3" = false := by native_decide
example : check "PAYLOAD 0 3 8 0 1" = false := by native_decide
example : check "PAYLOAD 1 3 0" = true := by native_decide
def run := replay (include_str "Model.json") (include_str "full.probe.trace")
  (include_str "online.probe.trace") (fun _ => 0)
theorem accepted : run.isSome = true := by native_decide
def result := run.get accepted
def guarantee := replay_sound (show replay (include_str "Model.json")
    (include_str "full.probe.trace") (include_str "online.probe.trace") (fun _ => 0) =
    some (result.1, result.2) from (Option.some_get accepted).symm)
#eval ((rows fullLog).length, (rows onlineLog).length, result.1.length, result.2.length)
end PayloadProbeTest
