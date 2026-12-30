import JournalProducerContract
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
end IdleScope
