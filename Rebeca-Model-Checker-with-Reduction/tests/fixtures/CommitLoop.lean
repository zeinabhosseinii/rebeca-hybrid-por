import JournalCommitLoop
open AriaCommitLoop AriaNativeReplay

def auditCpp := include_str "audit.cpp.txt"
def ordinaryCpp := include_str "ordinary.cpp.txt"
theorem auditPrefix : extract auditCpp = some .visit := by native_decide
example : extract ordinaryCpp = some .skipEquivalent := by native_decide
theorem allSelections {equivalent : Nat → Bool} {body : Nat → Option Nat}
    {slots : List Nat} {pairs : List (Nat × Nat)}
    (run : (extract auditCpp).bind (fun mode => execute mode equivalent body none slots) = some pairs) :
    pairs.map Prod.fst = slots ∧ slots.mapM body = some (pairs.map Prod.snd) :=
  audit_prefix_exact auditPrefix run

def ast := include_str "Model.json"
def full := include_str "full.trace"
def logText := include_str "online.trace"
def checkLog (text : String) := replay ast full text (fun _ => 0)
example : (checkLog logText).isSome = true := by native_decide
example : (checkLog (logText.replace "0,1, 4_0 4_0" "0,1, 4_0")).isNone = true :=
  by native_decide
