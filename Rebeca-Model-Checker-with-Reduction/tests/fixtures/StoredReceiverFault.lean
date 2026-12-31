import JournalAutomaticFrames
namespace StoredReceiverFault
open AriaAutomaticFrames AriaFaultAuditCertificate
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def result := AriaAutomaticFrames.read ast full online
-- Both runs must actually reach the assertion, including when a later argument
-- would have raised division by zero.
example : result.any (fun c =>
    c.emitted.any (fun e => e.2.2 == fault .assertion) &&
    c.graphs.raw.any (fun e => e.2.2 == fault .assertion)) = true := by native_decide
example : (AriaAutomaticFrames.read ast full
    (online.replace "fault assertion" "fault zeroDivisor")).any
    (fun c => decide (Evidence c (fun _ => 0))) = false := by native_decide
end StoredReceiverFault
