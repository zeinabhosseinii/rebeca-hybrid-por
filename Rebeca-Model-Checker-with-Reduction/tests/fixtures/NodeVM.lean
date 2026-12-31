import JournalNodeVM
namespace NodeVMTest
open AriaNodeVM AriaSyntaxCodec Lean
def code := include_str "node.jvm"
theorem pinned : code.trim = expected.trim := by native_decide
theorem exported {tag : String} {args : List Json} {x : Layer}
    (layout : fields x = .str tag :: args)
    (sub : ∀ j ∈ children x, Covered n j) :
    run code tag args = some (encode x) ∧ audit (n+1) (encode x) = true :=
  node_audited pinned layout sub

example : (run (code.replace "iinc 5, 1" "iinc 5, 2") "block" [.arr #[]]).isNone = true :=
  by native_decide
example : (run (code.replace "aaload" "iaload") "absent" []).isNone = true := by native_decide
example : audit 4 (.arr #[.str "block", .arr #[.arr #[.str "absent", .null]]]) = false :=
  by native_decide
example : audit 4 (.arr #[.str "term", .str "x", .str "", .null, .arr #[],
    .arr #[.str "args"]]) = false := by native_decide
def walker := include_str "syntaxList.jvm"
theorem joined {A : Type} (project : A → Option Json) (items : List A) (choice : Bool) :
    listNode walker code choice project items =
      (items.mapM project).map (fun xs => encode (if choice then .choice xs else .block xs)) :=
  listNode_exact (by native_decide) pinned choice project items
end NodeVMTest
