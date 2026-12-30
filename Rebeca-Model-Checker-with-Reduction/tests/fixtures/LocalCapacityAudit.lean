import JournalLocalCapacity
namespace LocalCapacityAudit
open AriaScopes
def ast := include_str "Model.json"
def full := include_str "full.complete"
def online := include_str "online.complete"
def run := verifyScoped ast full online (fun _ => 0)
theorem accepted : run.isSome = true := by native_decide
def result := run.get accepted
theorem replay : verifyScoped ast full online (fun _ => 0) =
    some (result.1, result.2) := (Option.some_get accepted).symm
def preservation := scoped_sound replay
def order := AriaWorklist.checkOrder ast full
theorem visited : order.isSome = true := by native_decide
def coverage := AriaWorklist.checked_run replay (show AriaWorklist.checkOrder ast full =
    some (order.get visited) from (Option.some_get visited).symm)
example : verifyScoped ast (include_str "full.partial") online (fun _ => 0) = none :=
  by native_decide
example : verifyScoped ast full (include_str "online.partial") (fun _ => 0) = none :=
  by native_decide
end LocalCapacityAudit
