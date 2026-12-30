import JournalWorklistReplay

namespace InitialQueueOverflow
open AriaScopes AriaFaultAuditCertificate AriaFinitePor
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def verify := fun f o => verifyScoped ast f o (fun _ => 0)
theorem recorded : verify full online = some ([(live 0,0,fault .queueOverflow)],[]) := by
  native_decide
def safety := scoped_sound recorded
def exactFailure := AriaProducerContract.initial_fault_exact recorded
  (reason := "queueOverflow") (f := .queueOverflow) (by native_decide) rfl
theorem order : AriaWorklist.checkOrder ast full = some [0] := by native_decide
def coverage := AriaWorklist.checked_run recorded order

example : verify (full.replace "INITIAL_FAULT 1_0 queueOverflow" "QUIESCENT 1_0") online = none := by
  native_decide
example : verify full (online.replace "queueOverflow" "assertion") = none := by native_decide
example : verify full (online.replace "FTTS_AUDIT END_ROW 1_0" "") = none := by native_decide
example : verify (full.replace "FTTS_ACTOR_BINDINGS 0 0" "") online = none := by native_decide
example : verify full (online ++ "FTTS_AUDIT QUIESCENT 1_0\n") = none := by native_decide
example : verify full (online.replace "queueOverflow" "unknown") = none := by native_decide
end InitialQueueOverflow
