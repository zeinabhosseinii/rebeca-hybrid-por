import NativeDynamicReplay

namespace AriaJournalJavaArraySend

-- A failed branch terminates only itself. Each successful branch supplies its
-- own immutable machine to the continuation, including its private queue copy.
def branchBind {E A B : Type} (xs : List (Except E A))
    (k : A → List (Except E B)) : List (Except E B) :=
  xs.flatMap fun x => match x with
    | .error e => [.error e]
    | .ok a => k a

end AriaJournalJavaArraySend

namespace AriaOrderedHandler
open AriaJournalJavaArraySend AriaUntimedNative AriaUntimedReplay
open AriaNativeRuntimeInvariants AriaNativeDynamicReplay

variable {E S : Type}

private theorem indexed (xs : List S) (f : S → List E) :
    (List.range xs.length).flatMap (fun i => if h : i < xs.length then f xs[i] else []) =
    xs.flatMap f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp [Function.comp_def, ih]

theorem choices_ordered (branches : List (Tree S)) :
    replay (.choices branches) = branches.flatMap replay := by
  rw [replay, cursor_positions_exact _ _ _ (by simp)]
  simp only [Nat.zero_add]
  rw [show (fun x : Nat => x) = id from rfl, List.map_id]
  exact indexed branches replay

abbrev Step (E S : Type) := S → List (Except E S)

/-- Follow each branch to completion before advancing the enclosing cursor.
    A fault ends just the current branch. -/
def plan : List (Step E S) → Except E S → Tree (Except E S)
  | [], x => .leaf x
  | _ :: _, .error e => .leaf (.error e)
  | cmd :: rest, .ok s => .choices ((cmd s).map (plan rest))

theorem ordered_block (code : List (Step E S)) (initial : List (Except E S)) :
    initial.flatMap (fun x => replay (plan code x)) = code.foldl branchBind initial := by
  induction code generalizing initial with
  | nil => simp [plan,replay]
  | cons cmd rest ih =>
    rw [List.foldl_cons, ← ih]
    unfold branchBind
    rw [List.flatMap_assoc]
    apply congrArg (fun f => initial.flatMap f)
    funext x
    cases x with
    | error e => cases rest <;> simp [plan, replay]
    | ok s => simp [plan, choices_ordered, List.flatMap_map, Function.comp_def]

theorem emitted_block (code : List (Step E S)) (s : S) (results : List (Except E S)) :
    Emits [⟨0,[plan code (.ok s)]⟩] results ↔ results = code.foldl branchBind [.ok s] := by
  rw [root_replay_exact, ← ordered_block]
  simp

#print axioms emitted_block
end AriaOrderedHandler
