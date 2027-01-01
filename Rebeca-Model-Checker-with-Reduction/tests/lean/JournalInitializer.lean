namespace AriaInitializer

-- String.contains for well-formed strings. The searched text is always
-- nonempty (generated local names begin with "_ref_").
def contains (word : List Char) : List Char → Bool
  | [] => word.isEmpty
  | c :: cs => (c :: cs).take word.length == word || contains word cs

theorem found (before word after : List Char) :
    contains word (before ++ word ++ after) = true := by
  induction before with
  | nil =>
    cases word with
    | nil => cases after <;> simp [contains]
    | cons c cs =>
      simp only [List.nil_append, List.cons_append, contains, Bool.or_eq_true]
      left
      rw [beq_iff_eq]
      change ((c :: cs) ++ after).take (c::cs).length = c::cs
      simp
  | cons c cs ih =>
    simp only [List.cons_append, contains, Bool.or_eq_true]
    exact Or.inr ih

def ref (name : String) := "_ref_" ++ name
def saved (name : String) := "ariaInit_" ++ name
def collision (name rhs : String) := contains (ref name).data rhs.data

theorem capture_detected (name before after : String) :
    collision name (before ++ ref name ++ after) = true := by
  simp only [collision,String.data_append]
  exact found _ _ _

theorem distinct (a b : String) : saved a ≠ ref b := by
  intro h
  have e := congrArg (fun s : String => s.data.head?) h
  change some 'a' = some '_' at e
  contradiction

-- One argument goes between each pair of literal chunks of a concat recipe.
inductive Op where
  | load (n : Nat)
  | store (n : Nat)
  | concat (chunks : List String)
  | search
  | jump (pc : Nat)
  | ret

def Op.render : Op → String
  | .load n => "aload " ++ toString n
  | .store n => "astore " ++ toString n
  | .concat chunks => "concat " ++ String.intercalate "\\u0001"
      (chunks.map fun s => s.replace "\r\n" "\\r\\n")
  | .search => "contains"
  | .jump pc => "ifne " ++ toString pc
  | .ret => "areturn"

abbrev Code := List (Nat × Op)
def listing (code : Code) := String.join (code.map fun (pc,op) =>
  toString pc ++ " " ++ op.render ++ "\n")

def method : Code := [
  (0,.load 1), (1,.concat ["_ref_",""]), (6,.store 4),
  (8,.load 2), (9,.load 4), (11,.search), (14,.jump 27),
  (17,.load 0), (18,.load 4), (20,.load 2),
  (21,.concat [""," "," = ",""]), (26,.ret),
  (27,.load 1), (28,.concat ["ariaInit_",""]), (33,.store 5),
  (35,.load 0), (36,.load 5), (38,.load 2), (39,.load 3),
  (40,.load 0), (41,.load 4), (43,.load 5),
  (45,.concat [""," "," = ",";\r\n",""," "," = ",""]), (50,.ret)]

private def joinArgs : List String → List String → Option String
  | [s], [] => some s
  | s::ss, x::xs => (joinArgs ss xs).map fun rest => s ++ x ++ rest
  | _, _ => none

-- PC order is the fall-through order. This method uses only forward
-- branches and non-null strings. The operand stack grows at the head.
def exec : Nat → Code → List String → List String → Option String
  | 0, _, _, _ | _, [], _, _ => none
  | fuel+1, (_,op)::rest, slots, stack => do
    match op with
    | .load n => exec fuel rest slots ((← slots[n]?) :: stack)
    | .store n =>
      let x::tail := stack | none
      guard (n < slots.length)
      exec fuel rest (slots.set n x) tail
    | .concat chunks =>
      let arity := chunks.length - 1
      let out ← joinArgs chunks (stack.take arity).reverse
      exec fuel rest slots (out :: stack.drop arity)
    | .search =>
      let word::text::tail := stack | none
      exec fuel rest slots ((if contains word.data text.data then "1" else "0") :: tail)
    | .jump pc =>
      let flag::tail := stack | none
      if flag = "0" then exec fuel rest slots tail else
        exec fuel (rest.dropWhile (fun entry => entry.1 != pc)) slots tail
    | .ret =>
      let [result] := stack | none
      some result

def run (code ty name rhs indent : String) :=
  if code = listing method then
    exec method.length method [ty,name,rhs,indent,"",""] []
  else none

def decl (ty name rhs : String) := ty ++ " " ++ name ++ " = " ++ rhs
def emit (ty name rhs indent : String) : String :=
  if collision name rhs then
    decl ty (saved name) rhs ++ ";\r\n" ++ indent ++ decl ty (ref name) (saved name)
  else decl ty (ref name) rhs

theorem translation {code : String} (pin : code = listing method) (ty name rhs indent : String) :
    run code ty name rhs indent = some (emit ty name rhs indent) := by
  rw [run,if_pos pin]
  change exec 18 (method.drop 6) [ty,name,rhs,indent,ref name ++ "",""]
    [if contains (ref name ++ "").data rhs.data then "1" else "0"] = _
  simp only [String.append_empty]
  change exec 18 (method.drop 6) [ty,name,rhs,indent,ref name,""]
    [if collision name rhs then "1" else "0"] = _
  by_cases h : collision name rhs = true
  · rw [if_pos h,emit,if_pos h]
    change some ("" ++ ty ++ (" " ++ (saved name ++ "") ++ (" = " ++ rhs ++
      (";\r\n" ++ indent ++ ("" ++ ty ++ (" " ++ ref name ++
        (" = " ++ (saved name ++ "") ++ ""))))))) = _
    simp [decl,String.append_assoc]
  · rw [if_neg h,emit,if_neg h]
    change some ("" ++ ty ++ (" " ++ ref name ++ (" = " ++ rhs ++ ""))) = _
    simp [decl,String.append_assoc]

#print axioms translation

-- Occurrence at an arbitrary position, including in a subscript, under a
-- short-circuit operator or in a nested cast. No parsing of the RHS is needed.
theorem staged_text {code : String} (pin : code = listing method)
    (ty name before after indent : String) :
    run code ty name (before ++ ref name ++ after) indent =
      some (decl ty (saved name) (before ++ ref name ++ after) ++ ";\r\n" ++
            indent ++ decl ty (ref name) (saved name)) := by
  rw [translation pin,emit,if_pos (capture_detected name before after)]

#print axioms staged_text
#print axioms distinct
end AriaInitializer
