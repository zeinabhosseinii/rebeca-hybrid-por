import JournalWideDispatch

namespace WideDispatchTest
open AriaWideDispatch AriaNativeReplay

def fullHeader := include_str "full.h"
def onlineHeader := include_str "online.h"
def ast := include_str "Model.json"
def full := include_str "full.trace"
def online := include_str "online.trace"

theorem fullOK : (checked fullHeader).isSome = true := by native_decide
theorem onlineOK : (checked onlineHeader).isSome = true := by native_decide
def run := replay ast full online (fun _ => 0)
theorem accepted : run.isSome = true := by native_decide
def result := run.get accepted
theorem exactRun : replay ast full online (fun _ => 0) = some (result.1,result.2) :=
  (Option.some_get accepted).symm
def fullEvidence := extracted_replay_sound (Option.some_get fullOK).symm exactRun
def onlineEvidence := extracted_replay_sound (Option.some_get onlineOK).symm exactRun

example : (checked (onlineHeader.replace "subtract ? left - right"
    "subtract ? left + right")).isNone = true := by native_decide
example : (checked (fullHeader.replace "divide ? ariaIntDivide(left, right, false)"
    "divide ? ariaIntDivide(left, right, true)")).isNone = true := by native_decide
example : (checked (onlineHeader.replace "multiply ? left * right"
    "multiply ? left ^ right")).isNone = true := by native_decide
end WideDispatchTest
