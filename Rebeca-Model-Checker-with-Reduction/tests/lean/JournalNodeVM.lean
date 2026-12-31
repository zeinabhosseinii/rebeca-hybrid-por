import JournalSyntaxVM
import JournalSyntaxCodec

namespace AriaNodeVM
open Lean AriaSyntaxCodec

-- Normalized javap -p -c for HandlerAstAudit.node. The constant pool
-- references are resolved by javap. A changed method must be reviewed.
def expected := r#"
0: new # // class com/google/gson/JsonArray
3: dup
4: invokespecial # // Method com/google/gson/JsonArray."<init>":()V
7: astore_2
8: aload_2
9: aload_0
10: invokevirtual # // Method com/google/gson/JsonArray.add:(Ljava/lang/String;)V
13: aload_1
14: astore_3
15: aload_3
16: arraylength
17: istore 4
19: iconst_0
20: istore 5
22: iload 5
24: iload 4
26: if_icmpge 47
29: aload_3
30: iload 5
32: aaload
33: astore 6
35: aload_2
36: aload 6
38: invokevirtual # // Method com/google/gson/JsonArray.add:(Lcom/google/gson/JsonElement;)V
41: iinc 5, 1
44: goto 22
47: aload_2
48: areturn
"#

-- Basic-block semantics on typed, stable, non-null Gson inputs. Slot 2
-- is a fresh array modeled by its contents. Slot 3 aliases the input.
-- At PC 22 the operand stack is empty, slot 4 is the array length and
-- slot 5 is i. A legal Java array length fits a signed int.
def vm (args : List Json) : Nat → Nat → Nat → List Json → Option Json
  | 0, _, _, _ => none
  | fuel+1, 22, i, out =>
    if i ≥ args.length then vm args fuel 47 i out
    else vm args fuel 29 i out
  | fuel+1, 29, i, out => do
    let element ← args[i]?
    guard (i < 2147483647)
    vm args fuel 22 (i+1) (out ++ [element])
  | _+1, 47, _, out => some (.arr out.toArray)
  | _, _, _, _ => none

def run (code tag : String) (args : List Json) : Option Json :=
  if code.trim = expected.trim then
    -- PC 0..20 allocates slot 2, appends the tag and initializes the cursor.
    vm args (2 * args.length + 2) 22 0 [.str tag]
  else none

theorem loop (prefixArgs todo out : List Json)
    (bound : (prefixArgs ++ todo).length ≤ 2147483647) :
    vm (prefixArgs ++ todo) (2 * todo.length + 2) 22 prefixArgs.length out =
      some (.arr (out ++ todo).toArray) := by
  induction todo generalizing prefixArgs out with
  | nil => simp [vm]
  | cons x xs ih =>
    have inc : prefixArgs.length < 2147483647 := by simp at bound; omega
    have more : ¬ prefixArgs.length ≥ (prefixArgs ++ x :: xs).length := by simp
    rw [List.length_cons, show 2 * (xs.length + 1) + 2 = 2 * xs.length + 2 + 1 + 1 by omega,
        vm, if_neg more, vm]
    have atCursor : (prefixArgs ++ x :: xs)[prefixArgs.length]? = some x := by simp
    rw [atCursor]
    have next := ih (prefixArgs ++ [x]) (out ++ [x]) (by simpa using bound)
    simp [inc, guard] at next ⊢
    exact next

theorem exact_node {code : String} (pin : code.trim = expected.trim)
    (tag : String) (args : List Json) (bound : args.length ≤ 2147483647) :
    run code tag args = some (.arr (.str tag :: args).toArray) := by
  rw [run, if_pos pin]
  simpa using loop [] args [.str tag] (by simpa using bound)

theorem node_audited {code tag : String} {args : List Json} {x : Layer}
    (pin : code.trim = expected.trim) (layout : fields x = .str tag :: args)
    (sub : ∀ j ∈ children x, Covered n j) :
    run code tag args = some (encode x) ∧ audit (n+1) (encode x) = true := by
  have bound : args.length ≤ 2147483647 := by
    have small : (fields x).length ≤ 6 := by cases x <;> simp [fields]
    rw [layout,List.length_cons] at small
    omega
  exact ⟨by rw [exact_node pin tag args bound, encode, layout],
    (audit_iff _ _).mpr (.node x sub)⟩

#print axioms node_audited

-- Both Java helpers together. Lists may be empty or contain duplicate
-- statements. The supplied projection is the remaining projectSyntax call.
def listNode {A : Type} (walker builder : String) (choice : Bool)
    (project : A → Option Json) (items : List A) : Option Json := do
  let body ← AriaSyntaxVM.run walker project items
  run builder (if choice then "choice" else "block") [.arr body.toArray]

theorem listNode_exact {A : Type} {walker builder : String}
    (walk : walker.trim = AriaSyntaxVM.expected.trim)
    (build : builder.trim = expected.trim) (choice : Bool)
    (project : A → Option Json) (items : List A) :
    listNode walker builder choice project items =
      (items.mapM project).map (fun xs => encode (if choice then .choice xs else .block xs)) := by
  unfold listNode
  rw [AriaSyntaxVM.exact_walk walk]
  cases items.mapM project with
  | none => rfl
  | some xs =>
    change run builder _ _ = some _
    rw [exact_node build _ _ (by simp)]
    cases choice <;> rfl

#print axioms listNode_exact
end AriaNodeVM
