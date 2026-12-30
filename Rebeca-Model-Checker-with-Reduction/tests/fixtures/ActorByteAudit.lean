import JournalActorBytes
import JournalWorklistReplay

namespace ActorByteAudit
open AriaActorBytes AriaScopes

def fullCpp := include_str "full/ProbeActor.cpp"
def onlineCpp := include_str "online/ProbeActor.cpp"
def fullCode := checked_slices (source := fullCpp) (count := 1) (by native_decide)
def onlineCode := checked_slices (source := onlineCpp) (count := 1) (by native_decide)

example : matchesSource (fullCpp.replace "& 255;" "& 127;") 1 = false := by native_decide
example : matchesSource (onlineCpp.replace "8 * (4 - pos)" "8 * (3 - pos)") 1 = false :=
  by native_decide
example : matchesSource "" 0 = false := by native_decide

def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def replay := verifyScoped ast full online (fun _ => 0)
theorem accepted : replay.isSome = true := by native_decide
def result := replay.get accepted
theorem recorded : verifyScoped ast full online (fun _ => 0) =
    some (result.1,result.2) := (Option.some_get accepted).symm
def preservation := scoped_sound recorded
-- Reject a changed wire ID even when the state and action counts are unchanged.
example : (verifyScoped ast (full.replace "0100000000000000" "0100000001000000")
    online (fun _ => 0)).isSome = false := by native_decide
end ActorByteAudit
