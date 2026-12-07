import ScalarHandlerAst
import UntimedHandlerReplay

namespace AriaScalarNative

open AriaUntimedReplay AriaScalarAst

def compileExpr (fields : Store) (args : Arguments) : Expr → Tree (Option Int)
  | .literal v => .leaf (checkedInt v)
  | .field i => .leaf (checkedInt (fields i))
  | .parameter i => .leaf (checkedInt (args i))
  | .choice vs => .choices (vs.map fun v => .leaf (checkedInt v))
  | .add l r => binaryTree (fun a b => checkedInt (a + b))
      (compileExpr fields args l) (compileExpr fields args r)
  | .equal l r => binaryTree (fun a b => some (if a = b then 1 else 0))
      (compileExpr fields args l) (compileExpr fields args r)
  | .less l r => binaryTree (fun a b => some (if a < b then 1 else 0))
      (compileExpr fields args l) (compileExpr fields args r)
where
  binaryTree (op : Int → Int → Option Int) (l r : Tree (Option Int)) : Tree (Option Int) :=
    l.bind fun a => r.bind fun b => .leaf (a.bind fun x => b.bind (op x))

theorem leaf_exact (a b : α) : Reaches (.leaf a) b ↔ a = b := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .leaf

theorem choice_exact (alternatives : List (Tree α)) (out : α) :
    Reaches (.choices alternatives) out ↔ ∃ alternative ∈ alternatives, Reaches alternative out := by
  constructor
  · intro h
    cases h with
    | choose member reached => exact ⟨_, member, reached⟩
  · rintro ⟨_, member, reached⟩
    exact .choose member reached

theorem compiled_expr_exact (fields : Store) (args : Arguments) (expr : Expr) (out : Option Int) :
    Reaches (compileExpr fields args expr) out ↔ out ∈ expr.evaluate fields args := by
  induction expr generalizing out with
  | literal | field | parameter => simp [compileExpr, leaf_exact, Expr.evaluate, eq_comm]
  | choice choices =>
    simp only [compileExpr, choice_exact, Expr.evaluate, List.mem_map]
    constructor
    · rintro ⟨_, ⟨v, member, rfl⟩, reached⟩
      exact ⟨v, member, (leaf_exact _ _).mp reached⟩
    · rintro ⟨v, member, rfl⟩
      exact ⟨_, ⟨v, member, rfl⟩, .leaf⟩
  | add l r ihL ihR | equal l r ihL ihR | less l r ihL ihR =>
    simp only [compileExpr, compileExpr.binaryTree, reaches_bind, leaf_exact,
      Expr.evaluate, binary_outcomes_exact, ihL, ihR]

def continueWith (out : AriaScalarAst.Result) (next : Store → Tree AriaScalarAst.Result) :
    Tree AriaScalarAst.Result :=
  match out with
  | .normal store => next store
  | .assertion => .leaf .assertion
  | .rejected => .leaf .rejected

def compileBody (args : Arguments) : Body → Store → Tree AriaScalarAst.Result
  | .skip, fields => .leaf (.normal fields)
  | .assign i e, fields => (compileExpr fields args e).bind fun v => .leaf (assignTo fields i v)
  | .seq first next, fields =>
    (compileBody args first fields).bind fun out => continueWith out (compileBody args next)
  | .branch test yes no, fields => (compileExpr fields args test).bind fun
    | none => .leaf .rejected
    | some v => if v = 0 then compileBody args no fields else compileBody args yes fields
  | .assert test, fields => (compileExpr fields args test).bind fun v => .leaf (assertValue v fields)

theorem compiled_body_exact (args : Arguments) (body : Body) (fields : Store)
    (out : AriaScalarAst.Result) :
    Reaches (compileBody args body fields) out ↔ out ∈ AriaScalarAst.run args body fields := by
  induction body generalizing fields out with
  | skip => simp [compileBody, leaf_exact, AriaScalarAst.run, eq_comm]
  | assign i e | «assert» i =>
    simp only [compileBody, reaches_bind, compiled_expr_exact, leaf_exact,
      AriaScalarAst.run, List.mem_map]
  | seq first next ihFirst ihNext =>
    simp only [compileBody, reaches_bind, ihFirst, AriaScalarAst.run, List.mem_flatMap]
    apply exists_congr
    intro intermediate
    cases intermediate <;> simp [continueWith, AriaScalarAst.resume, leaf_exact, ihNext, eq_comm]
  | branch test yes no ihYes ihNo =>
    simp only [compileBody, reaches_bind, compiled_expr_exact, AriaScalarAst.run, List.mem_flatMap]
    apply exists_congr
    intro condition
    cases condition with
    | none => simp [leaf_exact, eq_comm]
    | some n => by_cases zero : n = 0 <;> simp [zero, ihYes, ihNo]

theorem scalar_replay_exact (args : Arguments) (body : Body) (fields : Store)
    (out : AriaScalarAst.Result) :
    out ∈ replay (compileBody args body fields) ↔ Executes args body fields out :=
  (replay_exact _ _).trans ((compiled_body_exact _ _ _ _).trans (scalar_body_exact _ _ _ _))

/-- The scan order is the emitted carry order, from the deepest or
    latest site back to the earliest site. -/
def firstAdvance : List Position → Option Nat
  | [] => none
  | p :: rest =>
    if p.used && decide (p.index + 1 < p.width) then some 0
    else (firstAdvance rest).map Nat.succ

def resetUsed (p : Position) : Position :=
  if p.used then {p with index := 0} else p

theorem carry_exhausted (counters : List Position) (noneLeft : firstAdvance counters = none) :
    carry counters = (counters.map resetUsed, false) := by
  induction counters with
  | nil => rfl
  | cons p rest ih =>
    cases active : p.used <;>
      by_cases advance : p.index + 1 < p.width <;>
        simp_all [firstAdvance, carry, resetUsed]

theorem carry_advances_first (counters : List Position) (index : Nat)
    (next : firstAdvance counters = some index) :
    carry counters =
      (counters.take index |>.map resetUsed |>.append
        ((counters.drop index).modify 0 fun p => {p with index := p.index + 1}), true) := by
  induction counters generalizing index with
  | nil => simp [firstAdvance] at next
  | cons p rest ih =>
    by_cases active : (p.used && decide (p.index + 1 < p.width)) = true
    · simp [firstAdvance, active] at next
      subst index
      simp [carry, active, List.modify]
    · cases later : firstAdvance rest with
      | none => simp [firstAdvance, active, later] at next
      | some k =>
        have same : k + 1 = index := by simpa [firstAdvance, active, later] using next
        subst index
        simp [carry, active, ih k later, resetUsed]

/-- Result coverage for every scalar body under the fixed-width snapshot
    layout. Parameters and fields are decoded anew from the saved source. -/
theorem restored_scalar_replay_exact
    (body : Body) (w : AriaLocalSviStorage.Words) (slots width : Nat)
    (messages : w.messages.length = slots) (senders : w.senders.length = slots)
    (payloads : w.payloads.length = slots)
    (fixed : ∀ row ∈ w.payloads, row.length = width)
    (params : AriaLocalSviStorage.Words → Arguments) (fields : AriaLocalSviStorage.Words → Store)
    (out : AriaScalarAst.Result) :
    let source := AriaLocalSviStorage.restore slots width (AriaLocalSviStorage.pack w)
    out ∈ replay (compileBody (params source) body (fields source)) ↔
      Executes (params w) body (fields w) out := by
  dsimp only
  rw [AriaLocalSviStorage.stored_words_roundtrip w slots width messages senders payloads fixed]
  exact scalar_replay_exact _ _ _ _

/-- The native checker reports the first assertion and abandons the
    remaining dispatches. Rejection denotes a failure of the validation
    domain (for example signed overflow), so it also ends the audit. -/
def untilStop : List AriaScalarAst.Result → List AriaScalarAst.Result
  | [] => []
  | .normal store :: rest => .normal store :: untilStop rest
  | .assertion :: _ => [.assertion]
  | .rejected :: _ => [.rejected]

theorem until_stop_sound (outcomes : List AriaScalarAst.Result) (out : AriaScalarAst.Result)
    (seen : out ∈ untilStop outcomes) : out ∈ outcomes := by
  induction outcomes with
  | nil => simp [untilStop] at seen
  | cons first rest ih =>
    cases first with
    | normal store =>
      rcases List.mem_cons.mp seen with equal | later
      · exact List.mem_cons.mpr (.inl equal)
      · exact List.mem_cons.mpr (.inr (ih later))
    | assertion | rejected => exact List.mem_cons.mpr (.inl (List.mem_singleton.mp seen))

theorem assertion_preserved (outcomes : List AriaScalarAst.Result)
    (defined : AriaScalarAst.Result.rejected ∉ outcomes) :
    AriaScalarAst.Result.assertion ∈ untilStop outcomes ↔
      AriaScalarAst.Result.assertion ∈ outcomes := by
  refine ⟨until_stop_sound _ _, ?_⟩
  induction outcomes with
  | nil => simp
  | cons first rest ih =>
    cases first with
    | normal store =>
      intro h
      rcases List.mem_cons.mp h with impossible | later
      · cases impossible
      · exact List.mem_cons_of_mem _ (ih (fun bad => defined (List.mem_cons_of_mem _ bad)) later)
    | assertion => simp [untilStop]
    | rejected => exact False.elim (defined (by simp))

theorem no_assertion_or_rejection_complete (outcomes : List AriaScalarAst.Result)
    (noAssert : AriaScalarAst.Result.assertion ∉ outcomes)
    (defined : AriaScalarAst.Result.rejected ∉ outcomes) :
    untilStop outcomes = outcomes := by
  induction outcomes with
  | nil => rfl
  | cons first rest ih =>
    cases first with
    | normal store =>
      have noAssertRest : AriaScalarAst.Result.assertion ∉ rest :=
        fun h => noAssert (List.mem_cons_of_mem _ h)
      have definedRest : AriaScalarAst.Result.rejected ∉ rest :=
        fun h => defined (List.mem_cons_of_mem _ h)
      simp [untilStop, ih noAssertRest definedRest]
    | assertion => exact False.elim (noAssert (by simp))
    | rejected => exact False.elim (defined (by simp))

theorem checked_replay_reports_assertion (args : Arguments) (body : Body) (fields : Store)
    (defined : ¬ Executes args body fields .rejected) :
    AriaScalarAst.Result.assertion ∈ untilStop (replay (compileBody args body fields)) ↔
      Executes args body fields .assertion := by
  exact (assertion_preserved _ (fun h => defined ((scalar_replay_exact _ _ _ _).mp h))).trans
    (scalar_replay_exact _ _ _ _)

theorem checked_replay_complete (args : Arguments) (body : Body) (fields : Store)
    (noAssert : ¬ Executes args body fields .assertion)
    (defined : ¬ Executes args body fields .rejected) (out : AriaScalarAst.Result) :
    out ∈ untilStop (replay (compileBody args body fields)) ↔ Executes args body fields out := by
  rw [no_assertion_or_rejection_complete _
    (fun h => noAssert ((scalar_replay_exact _ _ _ _).mp h))
    (fun h => defined ((scalar_replay_exact _ _ _ _).mp h))]
  exact scalar_replay_exact _ _ _ _

#print axioms compiled_expr_exact
#print axioms carry_advances_first
#print axioms restored_scalar_replay_exact
#print axioms checked_replay_reports_assertion
#print axioms checked_replay_complete

end AriaScalarNative
