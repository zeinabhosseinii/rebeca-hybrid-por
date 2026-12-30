namespace AriaSyntaxVM
-- Pinned javap -p -c output. Constant pool indices are normalized, resolved
-- descriptors retained. Only this method is interpreted, on typed, stable lists.
def expected : String := r#"
0: new # // class com/google/gson/JsonArray
3: dup
4: invokespecial # // Method com/google/gson/JsonArray."<init>":()V
7: astore_1
8: aload_0
9: invokeinterface #, 1 // InterfaceMethod java/util/List.iterator:()Ljava/util/Iterator;
14: astore_2
15: aload_2
16: invokeinterface #, 1 // InterfaceMethod java/util/Iterator.hasNext:()Z
21: ifeq 45
24: aload_2
25: invokeinterface #, 1 // InterfaceMethod java/util/Iterator.next:()Ljava/lang/Object;
30: checkcast # // class org/rebecalang/compiler/modelcompiler/corerebeca/objectmodel/Statement
33: astore_3
34: aload_1
35: aload_3
36: invokestatic # // Method projectSyntax:(Lorg/rebecalang/compiler/modelcompiler/corerebeca/objectmodel/Statement;)Lcom/google/gson/JsonArray;
39: invokevirtual # // Method com/google/gson/JsonArray.add:(Lcom/google/gson/JsonElement;)V
42: goto 15
45: aload_1
46: areturn
"#

-- Abstract references for the unique fresh array and iterator. Local slots
-- 0..2 are fixed by the prologue. Local 3 is dead at the loop back edge.
inductive Value (A B : Type) where
  | array | iter | input | flag (b : Bool) | stmt (x : A) | json (y : B)

open Value
variable {A B : Type}

def vm (project : A → Option B) :
    Nat → Nat → List A → List B → Option A → List (Value A B) → Option (List B)
  | 0, _, _, _, _, _ => none
  | f+1, pc, xs, ys, local3, stack =>
    let go := vm project f
    match pc, stack with
    | 0, [] => go 3 xs [] none [array]
    | 3, [array] => go 4 xs ys none [array,array]
    | 4, [array,array] => go 7 xs ys none [array]
    | 7, [array] => go 8 xs ys none []
    | 8, [] => go 9 xs ys none [input]
    | 9, [input] => go 14 xs ys none [iter]
    | 14, [iter] => go 15 xs ys none []
    | 15, [] => go 16 xs ys none [iter]
    | 16, [iter] => go 21 xs ys none [flag (!xs.isEmpty)]
    | 21, [flag b] => go (if b then 24 else 45) xs ys none []
    | 24, [] => go 25 xs ys none [iter]
    | 25, [iter] => match xs with
      | [] => none
      | x::rest => go 30 rest ys none [stmt x]
    | 30, [stmt x] => go 33 xs ys none [stmt x]
    | 33, [stmt x] => go 34 xs ys (some x) []
    | 34, [] => go 35 xs ys local3 [array]
    | 35, [array] => local3.bind fun x => go 36 xs ys local3 [stmt x,array]
    | 36, [stmt x,array] => (project x).bind fun y => go 39 xs ys local3 [json y,array]
    | 39, [json y,array] => go 42 xs (ys ++ [y]) none []
    | 42, [] => go 15 xs ys none []
    | 45, [] => go 46 xs ys none [array]
    | 46, [array] => some ys
    | _, _ => none

def budget : List A → Nat
  | [] => 5
  | _::xs => budget xs + 12

def run (code : String) (p : A → Option B) (xs : List A) :=
  if code.trim = expected.trim then vm p (budget xs + 7) 0 xs [] none [] else none

theorem loop (p : A → Option B) (xs : List A) (ys : List B) :
    vm p (budget xs) 15 xs ys none [] = (xs.mapM p).map (ys ++ ·) := by
  induction xs generalizing ys with
  | nil => change some ys = some (ys ++ []); simp
  | cons x xs ih =>
    change ((p x).bind fun y => vm p (budget xs) 15 xs (ys ++ [y]) none []) = _
    cases h : p x with
    | none => simp [List.mapM_cons,h]
    | some y =>
      change vm p (budget xs) 15 xs (ys ++ [y]) none [] = _
      rw [ih]
      cases e : xs.mapM p <;> simp [List.mapM_cons,h,e]

theorem exact_walk {code : String} (ok : code.trim = expected.trim) (p : A → Option B) (xs : List A) :
    run code p xs = xs.mapM p := by
  rw [run, if_pos ok]
  change vm p (budget xs) 15 xs [] none [] = _
  rw [loop]
  cases xs.mapM p <;> rfl

#print axioms exact_walk
end AriaSyntaxVM
