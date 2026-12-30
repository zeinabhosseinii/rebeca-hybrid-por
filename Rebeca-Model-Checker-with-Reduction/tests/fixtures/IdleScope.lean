import JournalWorklistReplay
namespace IdleScope
open AriaScopes
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def run := verifyScoped ast full online (fun _ => 0)
theorem accepted : run.isSome = true := by native_decide
def result := run.get accepted
theorem replayed : verifyScoped ast full online (fun _ => 0) =
    some (result.1,result.2) := (Option.some_get accepted).symm
def guarantee := scoped_sound replayed
def coveredPaths := AriaPathCoverage.scoped_paths replayed
def visits := AriaWorklist.checkOrder ast full
theorem orderOK : visits.isSome = true := by native_decide
def worklist := AriaWorklist.checked_run replayed (show
    AriaWorklist.checkOrder ast full = some (visits.get orderOK) from (Option.some_get orderOK).symm)
#eval visits

def producer := AriaProducerContract.exact_contract.mp replayed
def captured := AriaProducerContract.captured_exact producer
example : (verifyScoped ast (full.replace "FTTS_AUDIT COMPLETE" "") online (fun _ => 0)).isSome =
    false := by native_decide

open AriaFaultAuditCertificate
theorem deadlock : result.1 = [(live 0,0,fault .deadlock)] := by native_decide
def onlyDeadlock := initial_deadlock_exact (show verifyScoped ast full online (fun _ => 0) =
    some ([(live 0,0,fault .deadlock)],result.2) by
  rw [← deadlock]
  exact (Option.some_get accepted).symm)
example : (verifyScoped ast (full.replace "FTTS_AUDIT QUIESCENT 1_0" "") online (fun _ => 0)).isSome = false := by native_decide
example : (verifyScoped ast full (online.replace "FTTS_AUDIT COMPLETE" "") (fun _ => 0)).isSome = false := by native_decide
-- Empty ready queues alone cannot certify that the native state was listed.
def absent : AriaNativeReplay.Trace := { widths := fun _ _ => [] }
example : AriaJournalReadyFrames.checkFrames [0] (fun _ => []) absent.emitted = true := by
  native_decide
example : AriaNativeReplay.covers [0] absent = false := by native_decide
example : AriaNativeReplay.covers [0,1] { absent with ids := [("1_0",0),("2_0",0)] } =
    false := by native_decide
example : AriaNativeReplay.covers [0,1] { absent with ids := [("2_0",1),("1_0",0)] } =
    true := by native_decide
end IdleScope
