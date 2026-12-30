import JournalSyntaxCodec
open AriaSyntaxCodec Lean
namespace SyntaxCodecTest
def ast := include_str "Model.json"
#eval auditBodies ast
example : (auditBodies ast).toOption.isSome = true := by native_decide
example : audit 4 (.arr #[.str "if",encode .absent,encode .absent]) = false := by native_decide
example : audit 4 (.arr #[.str "block", .arr #[.arr #[.str "unknown"]]]) = false := by native_decide
example : encode (.term "f" "" .null [] none) ≠ encode (.term "f" "" .null [] (some [])) := by
  intro h
  cases unique h
end SyntaxCodecTest
