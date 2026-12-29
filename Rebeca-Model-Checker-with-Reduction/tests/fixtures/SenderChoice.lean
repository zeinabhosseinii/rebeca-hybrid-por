import JournalNativeAttempts
open AriaJournalJavaArraySend AriaFinitePor AriaFaultAuditCertificate
namespace SenderChoice
def ast := include_str "Sender.json"
def ready : Nat → List AriaJournalReadyFrames.Frame
  | 0 => [⟨⟨1,1,1,0,2147483647⟩,1,[]⟩]
  | 1 => [⟨⟨2,0,1,0,2147483647⟩,1,[]⟩]
  | _ => []
def full : List Edge := [(live 0,1,live 1),(live 1,2,fault .assertion),
  (live 1,2,live 2),(live 1,2,live 2),(live 2,0,fault .deadlock)]
def run (raw : List Edge) :=
  strictRun ast [[0],[1,0]] 5 [0,1,2] ready full raw (fun _ => 0)
    [live 0,live 1,live 2,fault .deadlock,fault .assertion] [] []
theorem accepted : run full = some full := by native_decide
def preserved := strict_sound accepted
example : run (full.eraseIdx 1) = none := by native_decide
def check (raw : List Edge) :=
  branchAudit ast [[0],[1,0]] 5 [0,1,2] ready full raw (fun _ => 0)
    [live 0,live 1,live 2,fault .deadlock,fault .assertion] []
theorem complete : check full = true := by native_decide
def guarantee := branchAudit_sound complete
example : check (full.eraseIdx 2) = false := by native_decide
example : check (full.eraseIdx 1) = false := by native_decide
open AriaNativeAttempts
def names : Names where
  state := fun
    | "1_0" => some (live 0)
    | "2_0" => some (live 1)
    | "3_0" => some (live 2)
    | _ => none
  action := fun s a k => match s,a,k with
    | "1_0","1","0" => some 1
    | "2_0","0","0" => some 2
    | _,_,_ => none
  actor := fun _ => none
  failure := fun t => if t == "assertion" then some (fault .assertion) else none

def traceText := include_str "SenderChoice.trace"
def replay (text : String) := auditLog names text ast [[0],[1,0]] 5 [0,1,2] ready full
  (fun _ => 0) [live 0,live 1,live 2,fault .deadlock,fault .assertion] []
theorem rawAccepted : replay traceText = some full := by native_decide
def rawGuarantee := branchAudit_sound (log_exact.mp rawAccepted).2
example : replay (traceText.replace "FTTS_AUDIT COMPLETE" "") = none := by native_decide
example : replay (traceText.replace "1 1 advance" "2 1 advance") = none := by native_decide
example : replay (traceText.replace "0 1 fault" "0 0 fault") = none := by native_decide
end SenderChoice
