import ScalarRebecaSource

namespace AriaScalarIntegerRanges

open AriaScalarAst

structure Interval where
  lower : Int
  upper : Int

def Interval.Contains (interval : Interval) (v : Int) : Prop :=
  interval.lower ≤ v ∧ v ≤ interval.upper

def Interval.point (v : Int) : Interval := ⟨v, v⟩

def Interval.join (a b : Interval) : Interval :=
  ⟨min a.lower b.lower, max a.upper b.upper⟩

def Interval.add (a b : Interval) : Interval :=
  ⟨a.lower + b.lower, a.upper + b.upper⟩

def Interval.fits (i : Interval) : Prop :=
  -2147483648 ≤ i.lower ∧ i.upper < 2147483648

def checkedRange (i : Interval) : Option Interval :=
  if decide (-2147483648 ≤ i.lower ∧ i.upper < 2147483648) then some i else none

private theorem checkedRange_eq {i r : Interval} (h : checkedRange i = some r) :
    i = r ∧ i.fits := by
  by_cases fits : -2147483648 ≤ i.lower ∧ i.upper < 2147483648
  · exact ⟨by simpa [checkedRange, fits] using h, fits⟩
  · simp [checkedRange, fits] at h

private theorem int_of_range {i : Interval} {v : Int}
    (fits : i.fits) (contains : i.Contains v) : checkedInt v = some v := by
  have limits : -2147483648 ≤ v ∧ v < 2147483648 := ⟨
    Int.le_trans fits.1 contains.1, Int.lt_of_le_of_lt contains.2 fits.2⟩
  simp [checkedInt, limits]

/-- The modeled 32-bit addition has the mathematical result whenever
    the inferred sum is in range. This lemma makes no use of wrapped
    overflow as an execution outcome. -/
theorem checked_add_int32 {a b sum : Interval} {x y : Int}
    (checked : checkedRange (a.add b) = some sum)
    (left : a.Contains x) (right : b.Contains y) :
    (Int32.ofInt x + Int32.ofInt y).toInt = x + y := by
  obtain ⟨_, fits⟩ := checkedRange_eq checked
  have limits : (a.add b).Contains (x + y) := ⟨
    Int.add_le_add left.1 right.1, Int.add_le_add left.2 right.2⟩
  rw [← Int32.ofInt_add]
  exact Int32.toInt_ofInt_of_le
    (Int.le_trans fits.1 limits.1) (Int.lt_of_le_of_lt limits.2 fits.2)

private theorem join_left {a b : Interval} {v : Int} (h : a.Contains v) :
    (a.join b).Contains v := ⟨Int.le_trans (Int.min_le_left ..) h.1, Int.le_trans h.2 (Int.le_max_left ..)⟩

private theorem join_right {a b : Interval} {v : Int} (h : b.Contains v) :
    (a.join b).Contains v := ⟨Int.le_trans (Int.min_le_right ..) h.1, Int.le_trans h.2 (Int.le_max_right ..)⟩

def choiceRange : List Int → Interval
  | [] => .point 0
  | [v] => .point v
  | v :: w :: tail => (Interval.point v).join (choiceRange (w :: tail))

private theorem choice_contains {values : List Int} {v : Int} (member : v ∈ values) :
    (choiceRange values).Contains v := by
  induction values with
  | nil => simp at member
  | cons head tail ih =>
    cases tail with
    | nil =>
      have same : v = head := by simpa using member
      simp [same, choiceRange, Interval.point, Interval.Contains]
    | cons next rest =>
      rcases List.mem_cons.mp member with rfl | inside
      · exact join_left ⟨Int.le_refl _, Int.le_refl _⟩
      · exact join_right (ih inside)

abbrev Bounds := Nat → Interval

def Covers (bounds : Bounds) (values : Nat → Int) : Prop :=
  ∀ i, (bounds i).Contains (values i)

/-- Check each intermediate addition, including additions inside guards.
    A choice encloses all its alternatives before any branch is selected. -/
def inferExpr (fields params : Bounds) : Expr → Option Interval
  | .literal v => checkedRange (.point v)
  | .field i => checkedRange (fields i)
  | .parameter i => checkedRange (params i)
  | .choice values => checkedRange (choiceRange values)
  | .add a b => do
    let l ← inferExpr fields params a
    let r ← inferExpr fields params b
    checkedRange (l.add r)
  | .equal a b | .less a b => do
    let _ ← inferExpr fields params a
    let _ ← inferExpr fields params b
    pure ⟨0, 1⟩

theorem infer_expr_sound {fields params : Bounds} {store : Store} {args : Arguments}
    (stores : Covers fields store) (arguments : Covers params args)
    {expr : Expr} {out : Option Int} (ran : Evaluates store args expr out)
    {range : Interval} (inferred : inferExpr fields params expr = some range) :
    ∃ v, out = some v ∧ range.Contains v := by
  induction ran generalizing range with
  | literal =>
    obtain ⟨rfl, fits⟩ := checkedRange_eq inferred
    exact ⟨_, int_of_range fits ⟨Int.le_refl _, Int.le_refl _⟩, ⟨Int.le_refl _, Int.le_refl _⟩⟩
  | field =>
    obtain ⟨rfl, fits⟩ := checkedRange_eq inferred
    exact ⟨_, int_of_range fits (stores _), stores _⟩
  | parameter =>
    obtain ⟨rfl, fits⟩ := checkedRange_eq inferred
    exact ⟨_, int_of_range fits (arguments _), arguments _⟩
  | choice member =>
    obtain ⟨rfl, fits⟩ := checkedRange_eq inferred
    exact ⟨_, int_of_range fits (choice_contains member), choice_contains member⟩
  | @add left a right b _ _ ihL ihR =>
    cases hl : inferExpr fields params left with
    | none => simp [inferExpr, hl] at inferred
    | some li =>
      cases hr : inferExpr fields params right with
      | none => simp [inferExpr, hl, hr] at inferred
      | some ri =>
        obtain ⟨v, rfl, withinL⟩ := ihL hl
        obtain ⟨w, rfl, withinR⟩ := ihR hr
        have checked : checkedRange (li.add ri) = some range := by
          simpa [inferExpr, hl, hr] using inferred
        obtain ⟨rfl, fits⟩ := checkedRange_eq checked
        have sum : (li.add ri).Contains (v + w) := ⟨
          Int.add_le_add withinL.1 withinR.1, Int.add_le_add withinL.2 withinR.2⟩
        exact ⟨_, int_of_range fits sum, sum⟩
  | @equal left a right b _ _ ihL ihR | @less left a right b _ _ ihL ihR =>
    cases hl : inferExpr fields params left with
    | none => simp [inferExpr, hl] at inferred
    | some li =>
      cases hr : inferExpr fields params right with
      | none => simp [inferExpr, hl, hr] at inferred
      | some ri =>
        obtain ⟨v, rfl, _⟩ := ihL hl
        obtain ⟨w, rfl, _⟩ := ihR hr
        have same : (⟨0, 1⟩ : Interval) = range := by
          simpa [inferExpr, hl, hr] using inferred
        subst range
        refine ⟨_, rfl, ?_⟩
        dsimp only [Option.bind, Interval.Contains]
        split <;> omega

/-- The inferred store covers normal exits. Assertions keep their
    original behavior. A rejected arithmetic evaluation is impossible
    when inference succeeds and the input values satisfy the bounds. -/
def inferBody (params : Bounds) : Body → Bounds → Option Bounds
  | .skip, fields => some fields
  | .assign i e, fields => do
    let value ← inferExpr fields params e
    pure (fun k => if k = i then value else fields k)
  | .seq first next, fields => do
    let middle ← inferBody params first fields
    inferBody params next middle
  | .branch test yes no, fields => do
    let _ ← inferExpr fields params test
    let y ← inferBody params yes fields
    let n ← inferBody params no fields
    pure (fun k => (y k).join (n k))
  | .assert test, fields => do
    let _ ← inferExpr fields params test
    pure fields

def CoveredResult (bounds : Bounds) : AriaScalarAst.Result → Prop
  | .normal store => Covers bounds store
  | .assertion => True
  | .rejected => False

theorem infer_body_sound {params : Bounds} {args : Arguments} (arguments : Covers params args)
    {body : Body} {store : Store} {out : AriaScalarAst.Result}
    (ran : Executes args body store out) {fields final : Bounds}
    (stores : Covers fields store) (inferred : inferBody params body fields = some final) :
    CoveredResult final out := by
  induction ran generalizing fields final with
  | skip =>
    have same : fields = final := by simpa [inferBody] using inferred
    subst final
    exact stores
  | @assign value expr _ i evaluated =>
    cases h : inferExpr fields params expr with
    | none => simp [inferBody, h] at inferred
    | some interval =>
      obtain ⟨v, rfl, fits⟩ := infer_expr_sound stores arguments evaluated h
      have same : (fun k => if k = i then interval else fields k) = final := by
        simpa [inferBody, h] using inferred
      subst final
      intro k
      by_cases existsAt : k = i <;> simp [assignTo, existsAt, fits, stores k]
  | @thenNormal first _ middle next _ _ _ ihFirst ihNext =>
    cases h : inferBody params first fields with
    | none => simp [inferBody, h] at inferred
    | some intermediate =>
      exact ihNext (ihFirst stores h) (by simpa [inferBody, h] using inferred)
  | thenAssert => trivial
  | @thenRejected first _ next _ ih =>
    cases h : inferBody params first fields with
    | none => simp [inferBody, h] at inferred
    | some intermediate => exact ih (final := intermediate) stores h
  | @ifRejected _ test yes no evaluated =>
    cases h : inferExpr fields params test with
    | none => simp [inferBody, h] at inferred
    | some interval =>
      obtain ⟨_, impossible, _⟩ := infer_expr_sound stores arguments evaluated h
      cases impossible
  | @ifTrue value test _ yes out no evaluated _ _ ih |
    @ifFalse _ test no out yes evaluated _ ih =>
    cases h : inferExpr fields params test with
    | none => simp [inferBody, h] at inferred
    | some interval =>
      cases hy : inferBody params yes fields with
      | none => simp [inferBody, h, hy] at inferred
      | some yi =>
        cases hn : inferBody params no fields with
        | none => simp [inferBody, h, hy, hn] at inferred
        | some ni =>
          have same : (fun k => (yi k).join (ni k)) = final := by
            simpa [inferBody, h, hy, hn] using inferred
          subst final
          first
          | have chosen := ih stores hy
            cases out with
            | normal _ => exact fun k => join_left (chosen k)
            | assertion | rejected => exact chosen
          | have chosen := ih stores hn
            cases out with
            | normal _ => exact fun k => join_right (chosen k)
            | assertion | rejected => exact chosen
  | @assertion value test _ evaluated =>
    cases h : inferExpr fields params test with
    | none => simp [inferBody, h] at inferred
    | some interval =>
      obtain ⟨v, rfl, _⟩ := infer_expr_sound stores arguments evaluated h
      have same : fields = final := by simpa [inferBody, h] using inferred
      subst final
      by_cases zero : v = 0 <;> simp [assertValue, zero, CoveredResult, stores]

theorem checked_handler_no_rejection {body : Body} {params fields final : Bounds}
    (checked : inferBody params body fields = some final)
    {args : Arguments} {store : Store}
    (arguments : Covers params args) (stores : Covers fields store) :
    ¬ Executes args body store .rejected :=
  fun rejected => infer_body_sound arguments rejected stores checked

open AriaUntimedReplay AriaScalarNative

/-- A range check on the independently parsed source discharges the
    defined-arithmetic premise of the compiled assertion theorem. -/
theorem bounded_source_reports_assertion
    {source cpp actor handler : String} {names : AriaScalarCppText.Names}
    {typed parsed : Body} {native : AriaScalarCppText.Statement}
    (translation : AriaScalarRebecaSource.check source cpp actor handler names typed native = true)
    (sourceBody : AriaScalarRebecaSource.parseHandler source actor handler = some (names, parsed))
    {params fields final : Bounds} (ranges : inferBody params parsed fields = some final)
    {args : Arguments} {store : Store} (arguments : Covers params args) (stores : Covers fields store) :
    AriaScalarAst.Result.assertion ∈ untilStop (replay (compileBody args native.lower store)) ↔
      Executes args parsed store .assertion := by
  obtain ⟨body, read, same⟩ := AriaScalarRebecaSource.accepted_source_run translation args store
  have identified : body = parsed :=
    congrArg Prod.snd (Option.some.inj (read.symm.trans sourceBody))
  subst body
  have semantics (out : AriaScalarAst.Result) :
      Executes args native.lower store out ↔ Executes args parsed store out := by
    rw [← scalar_body_exact args native.lower store out, ← scalar_body_exact args parsed store out, same]
  have defined := checked_handler_no_rejection ranges arguments stores
  exact (checked_replay_reports_assertion args native.lower store
    (fun rejected => defined ((semantics _).mp rejected))).trans (semantics _)

#print axioms checked_add_int32
#print axioms infer_expr_sound
#print axioms checked_handler_no_rejection
#print axioms bounded_source_reports_assertion

end AriaScalarIntegerRanges
