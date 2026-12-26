import ScalarTranslationCertificate

namespace AriaScalarCppText

open AriaScalarAst

inductive Literal where
  | integer (value : Int)
  | boolean (value : Bool)

def Literal.value : Literal → Int
  | .integer n => n
  | .boolean b => if b then 1 else 0

def Literal.tokens : Literal → List String
  | .integer n => if n < 0 then ["-", toString (-n)] else [toString n]
  | .boolean true => ["true"]
  | .boolean false => ["false"]

inductive Cast where
  | byte | short | int | boolean

def Cast.name : Cast → String
  | .byte => "byte"
  | .short => "short"
  | .int => "int"
  | .boolean => "boolean"

def Cast.keepsValue : Cast → Literal → Bool
  | .boolean, .boolean _ => true
  | .byte, .integer n => decide (0 ≤ n ∧ n < 128)
  | .short, .integer n => decide (-32768 ≤ n ∧ n < 32768)
  | .int, .integer n => decide (-2147483648 ≤ n ∧ n < 2147483648)
  | _, _ => false

inductive Operator where
  | add | equal | less

def Operator.token : Operator → String
  | .add => "+"
  | .equal => "=="
  | .less => "<"

def Operator.lower : Operator → AriaScalarAst.Expr → AriaScalarAst.Expr → AriaScalarAst.Expr
  | .add => .add
  | .equal => .equal
  | .less => .less

inductive Expression where
  | literal (value : Literal)
  | field (index : Nat)
  | parameter (index : Nat)
  | binary (op : Operator) (left right : Expression)
  | choice (kind : Cast) (values : List Literal)

def Expression.lower : Expression → AriaScalarAst.Expr
  | .literal v => .literal v.value
  | .field i => .field i
  | .parameter i => .parameter i
  | .binary op l r => op.lower l.lower r.lower
  | .choice _ vals => .choice (vals.map Literal.value)

inductive Statement where
  | empty
  | seq (first second : Statement)
  | block (body : Statement)
  | assign (index : Nat) (expr : Expression)
  | ifOnly (test : Expression) (yes : Statement)
  | ifElse (test : Expression) (yes no : Statement)
  | assert (test : Expression)

def Statement.lower : Statement → Body
  | .empty => .skip
  | .seq first next => .seq first.lower next.lower
  | .block body => body.lower
  | .assign i e => .assign i e.lower
  | .ifOnly test yes => .branch test.lower yes.lower .skip
  | .ifElse test yes no => .branch test.lower yes.lower no.lower
  | .assert test => .assert test.lower

def Statement.isBlock : Statement → Bool
  | .block _ => true
  | _ => false

structure Names where
  fields : List String
  parameters : List String

def indexName (i : Nat) : String := "nonDetIndex" ++ toString i
def usedName (i : Nat) : String := "nonDetUsed" ++ toString i

/-- Cursor sites are numbered in expression traversal order. The newest
    cursor is stored first, which is also the order of the native carry. -/
abbrev Render := StateT (List Nat) Option

def refName (names : List String) (i : Nat) : Render String := do
  let name ← liftM names[i]?
  pure ("_ref_" ++ name)

def choiceArms (site : String) : Nat → List Literal → List String
  | _, [] => []
  | _, [last] => ["("] ++ last.tokens ++ [")"]
  | n, first :: next :: rest =>
    [site, "==", toString n, "?", "("] ++ first.tokens ++ [")", ":"] ++
      choiceArms site (n + 1) (next :: rest)

def Expression.requiresEvaluation : Expression → Bool
  | .binary .. | .choice .. => true
  | _ => false

def Expression.render (names : Names) (dynamic : Bool := false) : Expression → Render (List String)
  | .literal v => do
    if (checkedInt v.value).isNone then failure
    pure v.tokens
  | .field i => do pure [← refName names.fields i]
  | .parameter i => do pure [← refName names.parameters i]
  | .binary op l r => do
    let left ← l.render names dynamic
    let right ← r.render names dynamic
    match op with
    | .add => pure (["ariaCheckedIntAdd", "(", "{"] ++ left ++ [","] ++ right ++ ["}", ")"])
    | _ =>
      if dynamic && l.requiresEvaluation && r.requiresEvaluation then
        pure (["(", "[", "&", "]", "(", ")", "{", "auto", "__aria_left", "="] ++
          left ++ [";", "auto", "__aria_right", "="] ++ right ++
          [";", "return", "__aria_left", op.token, "__aria_right", ";", "}", "(", ")", ")"])
      else pure (["("] ++ left ++ [op.token] ++ right ++ [")"])
  | .choice kind vals => do
    if vals.isEmpty || !(vals.all kind.keepsValue) then failure
    let widths ← get
    let site := widths.length
    set (vals.length :: widths)
    let select := if dynamic then
      [indexName site, "=", "choiceReplay", ".", "select", "(", toString vals.length, ")"]
      else [usedName site, "=", "true"]
    pure (["("] ++ select ++ [",", "static_cast", "<", kind.name, ">", "("] ++
      choiceArms (indexName site) 0 vals ++ [")", ")"])

def Statement.render (names : Names) (dynamic : Bool := false) : Statement → Render (List String)
  | .empty => pure []
  | .seq first next => do
    let left ← first.render names dynamic
    let right ← next.render names dynamic
    pure (left ++ right)
  | .block body => do
    pure (["{"] ++ (← body.render names dynamic) ++ ["}"])
  | .assign i e => do
    let field ← refName names.fields i
    pure (["(", field, "="] ++ (← e.render names dynamic) ++ [")", ";"])
  | .ifOnly test yes => do
    if !yes.isBlock then failure
    let cond ← test.render names dynamic
    let consequent ← yes.render names dynamic
    pure (["if", "("] ++ cond ++ [")"] ++ consequent)
  | .ifElse test yes no => do
    if !yes.isBlock || !no.isBlock then failure
    let cond ← test.render names dynamic
    let consequent ← yes.render names dynamic
    let alternative ← no.render names dynamic
    pure (["if", "("] ++ cond ++ [")"] ++ consequent ++ ["else"] ++ alternative)
  | .assert test => do
    pure (["assertion", "("] ++ (← test.render names dynamic) ++ [")", ";"])

def declaration (i : Nat) : List String :=
  ["static", "int", indexName i, "=", "0", ";", "bool", usedName i, "=", "false", ";"]

def carry (width site : Nat) : List String :=
  ["if", "(", usedName site, ")", "{", "if", "(", "++", indexName site, "<",
    toString width, ")", "return", "1", ";", indexName site, "=", "0", ";", "}"]

def signature (actor handler : String) : List String :=
  ["long", actor ++ "Actor", "::", "msgsrv" ++ handler, "("]

def handlerTokens (actor handler : String) (names : Names) (body : Statement)
    (dynamic : Bool := false) (returnLabel : Option String := none) : Option (List String) := do
  if !body.isBlock then failure
  let (statements, widths) ← (body.render names dynamic).run []
  let params := (List.intersperse [","] (names.parameters.map (fun p => ["int", "_ref_" ++ p]))).flatten
  let head := if dynamic && !widths.isEmpty then
      ["static", "std", "::", "vector", "<", "ChoiceCursor", ">", "choicePath", ";",
       "ChoiceReplay", "choiceReplay", "(", "choicePath", ")", ";"] ++
      (List.range widths.length).flatMap (fun i => ["size_t", indexName i, ";"])
    else (List.range widths.length).flatMap declaration
  let tail := if dynamic && !widths.isEmpty then
      ["if", "(", "choiceReplay", ".", "advance", "(", ")", ")", "return", "1", ";"]
    else (widths.zip (List.range widths.length).reverse).flatMap (fun (n, i) => carry n i)
  pure (signature actor handler ++ params ++ [")", "{",
    "long", "arrayIndexChecker", "=", "0", ";", "shift", "=", "1", ";",
    "#", "ifdef", "SAFE_MODE", "string", "reactiveClassName", "=", "this", "->", "getName", "(", ")", ";",
    "string", "methodName", "=", "\"" ++ handler ++ "\"", ";", "#", "endif"] ++
    head ++ ["#", "ifdef", "TTS", "#", "endif"] ++ statements ++
    [returnLabel.getD ("_RETURN_POINT_" ++ handler.toUpper), ":"] ++ tail ++ ["return", "0", ";", "}"])

/-- The lexical scan is limited to the generated dialect. Block comments,
    line comments and quoted literals are never searched as code. -/
private def skipComment : List Char → Option (List Char)
  | '*' :: '/' :: tail => some tail
  | _ :: tail => skipComment tail
  | [] => none

private def quoted (quote : Char) : List Char → Option (List Char × List Char)
  | '\\' :: c :: tail => do
    let (front, remaining) ← quoted quote tail
    pure ('\\' :: c :: front, remaining)
  | c :: tail =>
    if c == quote then some ([c], tail) else do
      let (front, remaining) ← quoted quote tail
      pure (c :: front, remaining)
  | [] => none

private def identifierChar (c : Char) : Bool := c.isAlphanum || c == '_'

private def nextToken (input : List Char) : Option (Option String × List Char) :=
  match input with
  | [] => some (none, [])
  | '/' :: '/' :: rest => some (none, rest.dropWhile (· != '\n'))
  | '/' :: '*' :: rest => (skipComment rest).map (fun tail => (none, tail))
  | c :: rest =>
    if c.isWhitespace then some (none, rest)
    else if c == '"' || c == '\'' then do
      let (text, remaining) ← quoted c rest
      pure (some (String.mk (c :: text)), remaining)
    else if identifierChar c then
      let tail := rest.dropWhile identifierChar
      some (some (String.mk (c :: rest.takeWhile identifierChar)), tail)
    else
      match rest with
      | d :: tail =>
        let pair := String.mk [c, d]
        if ["==", "++", "::", "->"].contains pair then some (some pair, tail)
        else some (some (String.singleton c), rest)
      | [] => some (some (String.singleton c), [])

private def lexAux : Nat → List Char → List String → Option (List String)
  | _, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | fuel + 1, input, acc => do
    let (token, rest) ← nextToken input
    lexAux fuel rest (token.elim acc (· :: acc))

private def hasSplice : List Char → Bool
  | '\\' :: '\n' :: _ | '\\' :: '\r' :: _ | '?' :: '?' :: '/' :: _ => true
  | _ :: rest => hasSplice rest
  | [] => false

def lex (source : String) : Option (List String) :=
  let characters := source.toList
  if hasSplice characters then none else lexAux characters.length characters []

private def hasPrefix (front rest : List String) : Bool :=
  front == rest.take front.length

private def matching (sig expected : List String) : List String → Nat × Bool
  | [] => (0, false)
  | token :: rest =>
    let (count, found) := matching sig expected rest
    if hasPrefix sig (token :: rest) then
      (count + 1, hasPrefix expected (token :: rest))
    else (count, found)

private theorem matched_segment (sig expected items : List String)
    (found : (matching sig expected items).2 = true) :
    ∃ before after, items = before ++ expected ++ after := by
  induction items with
  | nil => simp [matching] at found
  | cons token rest ih =>
    by_cases atSignature : hasPrefix sig (token :: rest) = true
    · have atExpected : hasPrefix expected (token :: rest) = true := by
        simpa [matching, atSignature] using found
      have same : expected = (token :: rest).take expected.length :=
        beq_iff_eq.mp atExpected
      refine ⟨[], (token :: rest).drop expected.length, ?_⟩
      change token :: rest = expected ++ (token :: rest).drop expected.length
      calc
        token :: rest = (token :: rest).take expected.length ++ (token :: rest).drop expected.length :=
          (List.take_append_drop _ _).symm
        _ = _ := by rw [← same]
    · obtain ⟨before, after, tail⟩ := ih (by simpa [matching, atSignature] using found)
      exact ⟨token :: before, after, congrArg (List.cons token) tail⟩


/-- Require exactly one matching signature and check its full definition. -/
def matchesTokens (source : String) (sig expected : List String) : Bool :=
  match lex source with
  | some items => matching sig expected items == (1, true)
  | none => false

theorem checked_tokens_segment {source : String} {sig expected : List String}
    (checked : matchesTokens source sig expected = true) :
    ∃ items before after, lex source = some items ∧ items = before ++ expected ++ after := by
  cases parsed : lex source with
  | none => simp [matchesTokens, parsed] at checked
  | some items =>
    have uniqueAndExact : matching sig expected items = (1, true) := by
      simpa only [matchesTokens, parsed, beq_iff_eq] using checked
    obtain ⟨before, after, split⟩ := matched_segment sig expected items (congrArg Prod.snd uniqueAndExact)
    exact ⟨items, before, after, rfl, split⟩

def matchesSource (source actor handler : String) (names : Names) (body : Statement) : Bool :=
  match handlerTokens actor handler names body with
  | some expected => matchesTokens source (signature actor handler) expected
  | none => false

theorem checked_handler_segment {source actor handler : String} {names : Names} {body : Statement}
    (checked : matchesSource source actor handler names body = true) :
    ∃ items expected before after, lex source = some items ∧
      handlerTokens actor handler names body = some expected ∧ items = before ++ expected ++ after := by
  cases rendered : handlerTokens actor handler names body with
  | none => simp [matchesSource, rendered] at checked
  | some expected =>
    obtain ⟨items, before, after, lexical, split⟩ :=
      checked_tokens_segment (sig := signature actor handler) (expected := expected)
        (by simpa only [matchesSource, rendered] using checked)
    exact ⟨items, expected, before, after, lexical, rfl, split⟩

def check (source actor handler : String) (names : Names) (typed : Body) (body : Statement) : Bool :=
  matchesSource source actor handler names body &&
    AriaScalarTranslationCertificate.check typed body.lower

theorem accepted_translation {source actor handler : String} {names : Names} {typed : Body} {body : Statement}
    (accepted : check source actor handler names typed body = true) :
    AriaScalarTranslationCertificate.check typed body.lower = true := by
  have both : (matchesSource source actor handler names body &&
      AriaScalarTranslationCertificate.check typed body.lower) = true := accepted
  exact (by simpa only [Bool.and_eq_true] using both :
    matchesSource source actor handler names body = true ∧
      AriaScalarTranslationCertificate.check typed body.lower = true).2

theorem accepted_same_run {source actor handler : String} {names : Names} {typed : Body} {body : Statement}
    (accepted : check source actor handler names typed body = true) (args : Arguments) (fields : Store) :
    AriaScalarAst.run args typed fields = AriaScalarAst.run args body.lower fields :=
  AriaScalarTranslationCertificate.accepted_same_run (accepted_translation accepted) args fields

#print axioms checked_handler_segment
#print axioms accepted_same_run

end AriaScalarCppText
