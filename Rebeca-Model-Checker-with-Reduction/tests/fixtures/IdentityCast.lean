import JournalNativeGuardText
import JournalNativeReplay
open AriaJournalNativeGuardText AriaNativeReplay

namespace IdentityCastTest
def ast := include_str "Model.json"
def cpp := include_str "AActor.cpp"
def full := include_str "full.trace"
def online := include_str "online.trace"

theorem translated : checkAssertionText ast cpp "A" "run" = true := by native_decide
def textEvidence := checked_assertion_text translated
example : checkAssertionText ast (cpp.replace "dynamic_cast<AActor*>" "dynamic_cast<BActor*>")
    "A" "run" = false := by native_decide
example : checkAssertionText ast (cpp.replace "(boolean)(_ref_b" "(int)(_ref_b")
    "A" "run" = false := by native_decide

def run := replay ast full online (fun _ => 0)
theorem accepted : run.isSome = true := by native_decide
def result := run.get accepted
theorem exactRun : replay ast full online (fun _ => 0) = some (result.1,result.2) :=
  (Option.some_get accepted).symm
def guarantee := replay_sound exactRun
#eval (result.1.length, result.2.length)
end IdentityCastTest
