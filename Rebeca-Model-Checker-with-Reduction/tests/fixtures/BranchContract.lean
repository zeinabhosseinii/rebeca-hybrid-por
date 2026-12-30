import JournalWorklistReplay

namespace BranchContract
open AriaScopes AriaProducerContract AriaFaultAuditCertificate
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def run := verifyScoped ast full online (fun _ => 0)
theorem accepted : run.isSome = true := by native_decide
def result := run.get accepted
theorem produced : Contract ast full online (fun _ => 0) result.1 result.2 :=
  exact_contract.mp (Option.some_get accepted).symm
def guarantee := captured_exact produced
def coveredPaths := AriaPathCoverage.scoped_paths (exact_contract.mpr produced)
def visits := AriaWorklist.checkOrder ast full
theorem orderOK : visits.isSome = true := by native_decide
def worklist := AriaWorklist.checked_run (exact_contract.mpr produced) (show
    AriaWorklist.checkOrder ast full = some (visits.get orderOK) from (Option.some_get orderOK).symm)
#eval visits

example : result.1.length = 7 := by native_decide
example : (result.1.any fun e => e.2.2 == fault .assertion) = true := by native_decide

-- Same number of attempts and identical scope boundaries, but a duplicated
-- successor replaces one branch, or the failing leaf is silently redirected.
def duplicate (log : String) := log.replace "1 1 advance 3_0" "1 1 advance 2_0"
def hidden (log : String) := log.replace "3 0 fault assertion" "3 0 advance 4_0"
example : check false (duplicate full) = true := by native_decide
example : check true (hidden online) = true := by native_decide
example : (verifyScoped ast (duplicate full) online (fun _ => 0)).isSome = false := by native_decide
example : (verifyScoped ast full (hidden online) (fun _ => 0)).isSome = false := by native_decide
end BranchContract
