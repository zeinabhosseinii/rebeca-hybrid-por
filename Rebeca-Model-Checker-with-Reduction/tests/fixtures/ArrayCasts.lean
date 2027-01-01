import JournalQueueProducer
import ScalarCppText

namespace ArrayCasts
open AriaScalarCppText
def send := "auto __aria_send_arg_0 = ariaJournalArrayCast<int, 3>(_ref_small); " ++
  "auto __aria_send_arg_1 = _ref_middle; " ++
  "auto __aria_send_arg_2 = ariaJournalArrayCast<int, 3>(ariaJournalArrayCast<byte, 3>(_ref_values)); " ++
  "auto __aria_send_arg_3 = _ref_flags;"
def tokens := (lex send).get (by native_decide)
def fullCpp := include_str "full/SourceActor.cpp"
def onlineCpp := include_str "online/SourceActor.cpp"

theorem emitted : matchesTokens fullCpp tokens tokens = true ∧
    matchesTokens onlineCpp tokens tokens = true := by native_decide

theorem segments (src : String) (mode : src = fullCpp ∨ src = onlineCpp) :
    ∃ items before after, lex src = some items ∧ items = before ++ tokens ++ after := by
  apply checked_tokens_segment (sig := tokens)
  rcases mode with rfl | rfl
  · exact emitted.1
  · exact emitted.2

example : matchesTokens (fullCpp.replace "ArrayCast<byte, 3>" "ArrayCast<short, 3>")
    tokens tokens = false := by native_decide

-- Check the helper separately: actor code alone does not specify the loop.
def helper := "template <typename Target, std::size_t N, typename Source>
inline std::array<Target, N> ariaJournalArrayCast(const std::array<Source, N>& input) {
    static_assert(std::is_same<Target, bool>::value == std::is_same<Source, bool>::value,
                  \"Rebeca arrays cannot mix boolean and numeric elements\");
    std::array<Target, N> result{};
    for (std::size_t i = 0; i < N; ++i) {
        result[i] = std::is_same<Target, int>::value || std::is_same<Target, bool>::value
            ? static_cast<Target>(input[i]) : ariaJournalNarrow<Target>(input[i]);
    }
    return result;
}"
def hasCopy (src : String) :=
  ((src.replace "\r\n" "\n").splitOn helper).length == 2
def header := include_str "full.h"
example : hasCopy header && hasCopy (include_str "online.h") := by native_decide
example : hasCopy (header.replace "input[i]" "input[0]") = false := by native_decide

open AriaProjection AriaReport AriaTimedJournalProof AriaFaultAuditCertificate
def methods : Methods :=
  ⟨include_str "projectSyntax.jvm", include_str "projectType.jvm",
   include_str "syntaxList.jvm", include_str "node.jvm"⟩
def ast := include_str "Model.json"
def base := include_str "full.scoped"
def online := include_str "online.scoped"
def capture := (readProjected methods ast base online).get (by native_decide)

theorem branches :
    capture.graphs.rows.length = 1 ∧ capture.emitted.length = 13 ∧
    capture.graphs.raw.length = 6 ∧
    (capture.graphs.raw.map fun e => e.2.2).contains (fault .assertion) = true ∧
    (capture.graphs.raw.map fun e => e.2.2).contains (fault .deadlock) = true := by native_decide

def reject (line : String) :=
  (audit methods ast base (online.replace (line ++ "\n") "")).isNone
example : reject "FTTS_AUDIT ATTEMPT 4_0 1 0 0 0 fault assertion" = true := by native_decide
example : reject "FTTS_AUDIT QUIESCENT 5_0" = true := by native_decide
end ArrayCasts
