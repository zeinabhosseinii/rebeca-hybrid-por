import ExpansionCoverage

namespace AriaScalarAst

abbrev Store := Nat → Int
abbrev Arguments := Nat → Int

inductive Expr where
  | literal (value : Int)
  | field (index : Nat)
  | parameter (index : Nat)
  | choice (values : List Int)
  | add (left right : Expr)
  | equal (left right : Expr)
  | less (left right : Expr)
  deriving DecidableEq

def checkedInt (value : Int) : Option Int :=
  if -2147483648 ≤ value ∧ value < 2147483648 then some value else none

def binary (operation : Int → Int → Option Int) (left right : List (Option Int)) :
    List (Option Int) :=
  left.flatMap fun a => right.map fun b => do
    operation (← a) (← b)

/-- A none is a validation failure. In particular signed overflow is
    surfaced instead of quietly wrapping or dropping an alternative. -/
def Expr.evaluate (store : Store) (args : Arguments) : Expr → List (Option Int)
  | .literal v => [checkedInt v]
  | .field i => [checkedInt (store i)]
  | .parameter i => [checkedInt (args i)]
  | .choice values => values.map checkedInt
  | .add l r => binary (fun a b => checkedInt (a + b)) (l.evaluate store args) (r.evaluate store args)
  | .equal l r => binary (fun a b => some (if a = b then 1 else 0))
      (l.evaluate store args) (r.evaluate store args)
  | .less l r => binary (fun a b => some (if a < b then 1 else 0))
      (l.evaluate store args) (r.evaluate store args)

theorem binary_outcomes_exact (operation : Int → Int → Option Int)
    (left right : List (Option Int)) (value : Option Int) :
    value ∈ binary operation left right ↔
      ∃ a ∈ left, ∃ b ∈ right, (a.bind (fun x => b.bind (operation x))) = value := by
  simp [binary, List.mem_flatMap, List.mem_map]

inductive Evaluates (store : Store) (args : Arguments) : Expr → Option Int → Prop where
  | literal : Evaluates store args (.literal value) (checkedInt value)
  | field : Evaluates store args (.field index) (checkedInt (store index))
  | parameter : Evaluates store args (.parameter index) (checkedInt (args index))
  | choice : value ∈ values → Evaluates store args (.choice values) (checkedInt value)
  | add : Evaluates store args l a → Evaluates store args r b →
      Evaluates store args (.add l r) (a.bind fun x => b.bind fun y => checkedInt (x + y))
  | equal : Evaluates store args l a → Evaluates store args r b →
      Evaluates store args (.equal l r)
        (a.bind fun x => b.bind fun y => some (if x = y then 1 else 0))
  | less : Evaluates store args l a → Evaluates store args r b →
      Evaluates store args (.less l r)
        (a.bind fun x => b.bind fun y => some (if x < y then 1 else 0))

theorem eval_sound {store : Store} {args : Arguments} {expr : Expr} {value : Option Int}
    (seen : value ∈ expr.evaluate store args) : Evaluates store args expr value := by
  induction expr generalizing value with
  | literal n =>
    simp [Expr.evaluate] at seen
    subst value
    exact .literal
  | field i =>
    simp [Expr.evaluate] at seen
    subst value
    exact .field
  | parameter i =>
    simp [Expr.evaluate] at seen
    subst value
    exact .parameter
  | choice choices =>
    obtain ⟨_, picked, rfl⟩ := List.mem_map.mp seen
    exact .choice picked
  | add l r ihL ihR =>
    obtain ⟨_, seenL, _, seenR, rfl⟩ := (binary_outcomes_exact _ _ _ _).mp seen
    exact .add (ihL seenL) (ihR seenR)
  | equal l r ihL ihR =>
    obtain ⟨_, seenL, _, seenR, rfl⟩ := (binary_outcomes_exact _ _ _ _).mp seen
    exact .equal (ihL seenL) (ihR seenR)
  | less l r ihL ihR =>
    obtain ⟨_, seenL, _, seenR, rfl⟩ := (binary_outcomes_exact _ _ _ _).mp seen
    exact .less (ihL seenL) (ihR seenR)

theorem eval_complete {store : Store} {args : Arguments} {expr : Expr} {value : Option Int}
    (legal : Evaluates store args expr value) : value ∈ expr.evaluate store args := by
  induction legal with
  | literal => simp [Expr.evaluate]
  | field => simp [Expr.evaluate]
  | parameter => simp [Expr.evaluate]
  | choice picked => exact List.mem_map.mpr ⟨_, picked, rfl⟩
  | add _ _ left right => exact (binary_outcomes_exact _ _ _ _).mpr ⟨_, left, _, right, rfl⟩
  | equal _ _ left right => exact (binary_outcomes_exact _ _ _ _).mpr ⟨_, left, _, right, rfl⟩
  | less _ _ left right => exact (binary_outcomes_exact _ _ _ _).mpr ⟨_, left, _, right, rfl⟩

theorem scalar_expr_exact (store : Store) (args : Arguments) (expr : Expr) (value : Option Int) :
    value ∈ expr.evaluate store args ↔ Evaluates store args expr value :=
  ⟨eval_sound, eval_complete⟩

inductive Body where
  | skip
  | assign (index : Nat) (expr : Expr)
  | seq (first second : Body)
  | branch (test : Expr) (yes no : Body)
  | assert (test : Expr)
  deriving DecidableEq

inductive Result where
  | normal (store : Store)
  | assertion
  | rejected

def assignTo (store : Store) (index : Nat) (value : Option Int) : Result :=
  match value with
  | none => .rejected
  | some v => .normal (fun key => if key = index then v else store key)

def assertValue : Option Int → Store → Result
  | none, _ => .rejected
  | some value, store => if value = 0 then .assertion else .normal store

def resume (out : Result) (next : Store → List Result) : List Result :=
  match out with
  | .normal store => next store
  | .assertion => [.assertion]
  | .rejected => [.rejected]

def run (args : Arguments) : Body → Store → List Result
  | .skip, store => [.normal store]
  | .assign i e, store => (e.evaluate store args).map (assignTo store i)
  | .seq first next, store => (run args first store).flatMap (fun x => resume x (run args next))
  | .branch test yes no, store => (test.evaluate store args).flatMap fun
    | none => [.rejected]
    | some value => if value = 0 then run args no store else run args yes store
  | .assert test, store => (test.evaluate store args).map (fun value => assertValue value store)

inductive Executes (args : Arguments) : Body → Store → Result → Prop where
  | skip : Executes args .skip store (.normal store)
  | assign : Evaluates store args expr value →
      Executes args (.assign i expr) store (assignTo store i value)
  | thenNormal : Executes args first store (.normal mid) → Executes args next mid out →
      Executes args (.seq first next) store out
  | thenAssert : Executes args first store .assertion → Executes args (.seq first next) store .assertion
  | thenRejected : Executes args first store .rejected → Executes args (.seq first next) store .rejected
  | ifRejected : Evaluates store args test none → Executes args (.branch test yes no) store .rejected
  | ifTrue : Evaluates store args test (some value) → value ≠ 0 → Executes args yes store out →
      Executes args (.branch test yes no) store out
  | ifFalse : Evaluates store args test (some 0) → Executes args no store out →
      Executes args (.branch test yes no) store out
  | assertion : Evaluates store args test value →
      Executes args (.assert test) store (assertValue value store)

theorem run_sound {args : Arguments} {body : Body} {store : Store} {out : Result}
    (seen : out ∈ run args body store) : Executes args body store out := by
  induction body generalizing store out with
  | skip =>
    simp [run] at seen
    subst out
    exact .skip
  | assign i expr =>
    obtain ⟨value, observed, rfl⟩ := List.mem_map.mp seen
    exact .assign (eval_sound observed)
  | «assert» test =>
    obtain ⟨value, observed, rfl⟩ := List.mem_map.mp seen
    exact .assertion (eval_sound observed)
  | seq first next ihFirst ihNext =>
    obtain ⟨intermediate, before, after⟩ := List.mem_flatMap.mp seen
    cases intermediate with
    | normal mid => exact .thenNormal (ihFirst before) (ihNext after)
    | assertion =>
      simp [resume] at after
      subst out
      exact .thenAssert (ihFirst before)
    | rejected =>
      simp [resume] at after
      subst out
      exact .thenRejected (ihFirst before)
  | branch test yes no ihYes ihNo =>
    obtain ⟨value, selected, executed⟩ := List.mem_flatMap.mp seen
    cases value with
    | none =>
      simp at executed
      subst out
      exact .ifRejected (eval_sound selected)
    | some n =>
      by_cases zero : n = 0
      · subst n
        exact .ifFalse (eval_sound selected) (ihNo (by simpa using executed))
      · exact .ifTrue (eval_sound selected) zero (ihYes (by simpa [zero] using executed))

theorem run_complete {args : Arguments} {body : Body} {store : Store} {out : Result}
    (legal : Executes args body store out) : out ∈ run args body store := by
  induction legal with
  | skip => simp [run]
  | assign h => exact List.mem_map.mpr ⟨_, eval_complete h, rfl⟩
  | assertion h => exact List.mem_map.mpr ⟨_, eval_complete h, rfl⟩
  | thenNormal _ _ first second => exact List.mem_flatMap.mpr ⟨_, first, second⟩
  | thenAssert _ before => exact List.mem_flatMap.mpr ⟨_, before, by simp [resume]⟩
  | thenRejected _ before => exact List.mem_flatMap.mpr ⟨_, before, by simp [resume]⟩
  | ifRejected selected => exact List.mem_flatMap.mpr ⟨none, eval_complete selected, by simp⟩
  | ifTrue selected nonzero _ ih =>
    exact List.mem_flatMap.mpr ⟨_, eval_complete selected, by simpa [nonzero] using ih⟩
  | ifFalse selected _ ih => exact List.mem_flatMap.mpr ⟨some 0, eval_complete selected, by simpa using ih⟩

theorem scalar_body_exact (args : Arguments) (body : Body) (store : Store) (out : Result) :
    out ∈ run args body store ↔ Executes args body store out :=
  ⟨run_sound, run_complete⟩

#print axioms scalar_expr_exact
#print axioms scalar_body_exact

end AriaScalarAst
