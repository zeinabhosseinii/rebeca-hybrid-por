import JournalScopes
namespace ScopesTest
open AriaScopes
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def run := verifyScoped ast full online (fun _ => 0)
theorem accepted : run.isSome = true := by native_decide
def result := run.get accepted
def guarantee := scoped_sound (show verifyScoped ast full online (fun _ => 0) =
    some (result.1,result.2) from (Option.some_get accepted).symm)
#eval (result.1.length,result.2.length)

end ScopesTest
