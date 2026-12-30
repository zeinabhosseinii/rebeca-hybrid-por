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

open AriaFaultAuditCertificate AriaJournalJavaArraySend
example : (result.1.any fun e => e.2.2 == fault .assertion) = true := by native_decide
example : result.2.length = 1 := by native_decide
example : selectUnique (fun n : Nat => some n) [0,1] = none := by decide
example : selectUnique (fun n : Nat => some n) [1,1] = none := by decide
example : selectUnique (fun _ : Nat => (none : Option Nat)) [1] = none := by decide
end ScopesTest
