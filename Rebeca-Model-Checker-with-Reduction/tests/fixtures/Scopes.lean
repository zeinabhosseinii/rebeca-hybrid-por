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

def incomplete := full.replace "SCOPE enter 1\nPAYLOAD 0 3 4 0 1 2\n" "SCOPE enter 1\n"
example : AriaPayloadProbe.check (snapshots incomplete) = true := by native_decide
example : check false incomplete = false := by native_decide
example : check true (online.replace "SCOPE exit 1" "SCOPE exit 0") = false := by native_decide
example : check false (full.replace "SCOPE exit 0\n" "") = false := by native_decide
example : check false (full.replace "FTTS_AUDIT ATTEMPT 1_0 1 0" "FTTS_AUDIT ATTEMPT 1_0 1 9") =
    false := by native_decide
end ScopesTest
