import JournalAutomaticFrames

namespace ExpressionFault
open AriaAutomaticFrames AriaFaultAuditCertificate

def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def capture := (AriaAutomaticFrames.read ast full online).get (by native_decide)

-- The discarded expression is the only fault. Both casts must finish first.
theorem overflow_present :
    capture.emitted.map (·.2.2) = [fault .numericOverflow] ∧
    capture.graphs.raw.map (·.2.2) = [fault .numericOverflow] := by native_decide

theorem retained : Evidence capture (fun _ => 0) := by native_decide
theorem cannot_drop : ¬ Obligations {capture.graphs with raw := []} (fun _ => 0) :=
  by native_decide

noncomputable def preservation := reference_sound capture _ retained
end ExpressionFault
