import JournalTotalSearch

namespace TotalSearchTest
open AriaTotalSearch AriaScopes AriaTimedJournalProof
def next : Expansion Nat
  | 0 => [(1,.advance 1),(1,.advance 2),(1,.advance 2)]
  | 1 => [(2,.advance 0)]
  | _ => [(3,.fault .assertion)]
example : explore next (fun _ _ => [2]) 3 [] [0] = some [1,2,0] := by decide
example : explore next (fun _ _ => [1]) 3 [] [0] = some [2,1,0] := by decide
example : explore next (fun _ _ => [99]) 2 [] [0] = none := by decide

def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def run := verifyScoped ast full online (fun _ => 0)
def order := AriaWorklist.checkOrder ast full
theorem accepted : run.isSome = true := by native_decide
theorem visited : order.isSome = true := by native_decide
def result := run.get accepted
def certificate := audited_orders
  (show verifyScoped ast full online (fun _ => 0) = some (result.1,result.2)
    from (Option.some_get accepted).symm)
  (show AriaWorklist.checkOrder ast full = some (order.get visited)
    from (Option.some_get visited).symm)
#eval ((order.get visited).length,result.2.length)
end TotalSearchTest
