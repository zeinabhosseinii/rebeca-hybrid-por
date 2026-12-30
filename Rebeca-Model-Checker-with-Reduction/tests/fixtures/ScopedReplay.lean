import JournalWorklistReplay
namespace ScopesTest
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

#eval (result.1.length,result.2.length)

end ScopesTest
