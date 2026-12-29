import JournalNativeReplay
open AriaNativeReplay
namespace Corruption
def run (dir : String × String × String) (before after : String) : Bool :=
  let changed := dir.2.2.replace before after
  changed != dir.2.2 && (replay dir.1 dir.2.1 changed (fun _ => 0)).isNone

def equal := (include_str "EqualQueues/Model.json", include_str "EqualQueues/full.trace",
  include_str "EqualQueues/online.trace")
def multi := (include_str "MultiActorArraySend/Model.json", include_str "MultiActorArraySend/full.trace",
  include_str "MultiActorArraySend/online.trace")

example : run equal "advance 3_0" "advance 2_0" = true := by native_decide
example : run equal "fault assertion" "fault queueOverflow" = true := by native_decide
example : run multi "POR_COMMIT 2_0 source" "POR_COMMIT 2_0 unknown" = true := by native_decide
example : run multi "POR_COMMIT 2_0 source 0, 4_0" "POR_COMMIT 2_0 source 0, 1_0" =
    true := by native_decide
example : run multi "0700000000000000" "0900000000000000" = true := by native_decide
def pair := (include_str "Pair/Model.json", include_str "Pair/full.trace",
  include_str "Pair/online.trace")

example : run pair "0,1, 5_0 6_0" "0,1, 5_0" = true := by native_decide
example : run pair "0,1, 5_0 6_0" "0,1, 6_0 5_0" = true := by native_decide
example : run pair "0,1, 5_0 6_0" "0,0, 5_0 6_0" = true := by native_decide
example : run pair "0,1, 5_0 6_0" "0,1, 5_0 6_0 6_0" = true := by native_decide
def repeated := (include_str "RepeatedChoice/Model.json", include_str "RepeatedChoice/full.trace",
  include_str "RepeatedChoice/online.trace")

-- Same multiset of edges, but all four branches falsely attributed to slot zero.
example : run repeated "ATTEMPT 2_0 1 1 " "ATTEMPT 2_0 1 0 " = true := by native_decide
example : run repeated "ATTEMPT 2_0 1 1 0 1" "ATTEMPT 2_0 1 1 0 0" = true := by native_decide
def choices := (include_str "ChoiceCommit/Model.json", include_str "ChoiceCommit/full.trace",
  include_str "ChoiceCommit/online.trace")

example : run choices "0,1, 4_0 4_0 4_0 4_0" "0,1, 4_0 4_0 4_0" = true := by native_decide
example : run choices "0,1, 4_0 4_0 4_0 4_0" "0,1, 4_0 4_0 4_0 4_0 4_0" = true := by native_decide
example : run choices "0,1, 4_0 4_0 4_0 4_0" "0,1, 4_0 4_0 1_0 4_0" = true := by native_decide
end Corruption
