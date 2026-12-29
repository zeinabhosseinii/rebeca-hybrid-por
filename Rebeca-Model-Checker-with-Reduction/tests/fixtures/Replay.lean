import JournalNativeReplay
open AriaNativeReplay
namespace Replay
def ast := include_str "Model.json"
def full := include_str "full.trace"
def online := include_str "online.trace"
def run := replay ast full online (fun _ => 0)
theorem accepted : run.isSome = true := by native_decide
def result := run.get accepted
theorem exactRun : replay ast full online (fun _ => 0) = some (result.1,result.2) := by
  change run = some (run.get accepted)
  exact (Option.some_get accepted).symm
def guarantee := replay_sound exactRun
#eval (result.1.length, result.2.length)
example : (replay ast full (online.replace "FTTS_AUDIT COMPLETE" "") (fun _ => 0)).isSome =
    false := by native_decide
end Replay
