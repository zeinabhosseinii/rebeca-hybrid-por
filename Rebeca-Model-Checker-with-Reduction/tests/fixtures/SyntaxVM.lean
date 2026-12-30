import JournalSyntaxVM
open AriaSyntaxVM
namespace SyntaxVMTest
def code := include_str "syntaxList.jvm"
theorem matchesAudit : code.trim = expected.trim := by native_decide
theorem walker {A B : Type} (p : A → Option B) (xs : List A) :
    run code p xs = xs.mapM p := exact_walk matchesAudit p xs
example : run code (fun n : Nat => some (n+1)) [2,0,2] = some [3,1,3] := by native_decide
example : run code (fun n : Nat => if n = 0 then none else some n) [2,0,2] = none := by native_decide
example : run (code.replace "goto 15" "goto 45") (some : Nat → Option Nat) [1,2] = none := by native_decide
example : run (code.replace "JsonArray.add" "JsonArray.remove") (some : Nat → Option Nat) [1] = none := by native_decide
end SyntaxVMTest
