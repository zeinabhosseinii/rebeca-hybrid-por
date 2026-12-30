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
def checkedPrimitives := cpp_replay_sound exactRun
#eval (result.1.length, result.2.length)
example : (replay ast full (online.replace "FTTS_AUDIT COMPLETE" "") (fun _ => 0)).isSome =
    false := by native_decide
end Replay

-- Evaluate the alternate backend as well as proving extensional equality.
namespace Replay
open AriaJournalJavaArraySend AriaFaultAuditCertificate
def cppTrace : Bool := ((do
  let (states,ready,reference) ← @modelWith AriaJournalPrimitives.cpp ast (rowBudget full)
  let widths ← @widthsWith AriaJournalPrimitives.cpp ast (rowBudget full)
  let edges := edgesOf states reference
  let (_,observed) ← reconstruct widths false ready edges full
  let (t,retained) ← reconstruct widths true ready edges online
  return decide (observed.Perm edges) && decide (retained = result.1) &&
    decide (t.rows = result.2)) : Option Bool).getD false
example : cppTrace = true := by native_decide
end Replay
