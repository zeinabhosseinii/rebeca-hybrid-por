import JournalWorklistReplay
namespace GeneratedAudit
open AriaScopes
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def baseline := include_str "full.trace"

theorem baselineMissing : snapshots baseline = "" := by native_decide
theorem baselineRejected : verifyScoped ast baseline online (fun _ => 0) = none :=
  missing_payload_rejected _ _ _ _ baselineMissing
def stable (log : String) := (lines log).filter (fun line => !line.startsWith "FTTS_TYPED_ADDRESS ")
example : stable (trace full) = stable baseline := by native_decide
example : trace online = (include_str "online.trace") := by native_decide

theorem scopes : ScopeEvidence false full ∧ ScopeEvidence true online :=
  ⟨scope_exact.mp (by native_decide),scope_exact.mp (by native_decide)⟩
end GeneratedAudit
