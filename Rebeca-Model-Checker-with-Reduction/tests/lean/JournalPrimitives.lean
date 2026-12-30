import JournalScalarGuards
namespace AriaJournalPrimitives
open AriaTimedJournalProof AriaJournalScalarGuards
abbrev Checked := Except (Option Failure)
abbrev Logical := Bool → Checked Bool → (Unit → Checked Bool) → Checked Bool

/-- Recurse to the chosen slot, then swap adjacent frames while unwinding,
    as in changeOrder's descending loop. -/
def promote {α : Type} : List α → Nat → List α
  | [], _ => []
  | x :: xs, 0 => x :: xs
  | x :: xs, i+1 =>
    match promote xs i with
    | [] => [x]
    | y :: ys => y :: x :: ys

theorem promote_exact {α : Type} (xs : List α) (h : i < xs.length) :
    promote xs i = xs[i] :: xs.eraseIdx i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have lt : i < xs.length := by simpa using h
      simp [promote, ih lt]

def consume {α : Type} (xs : List α) (i : Nat) :=
  if i < xs.length then (promote xs i).tail else xs

theorem consume_exact {α : Type} (xs : List α) (i : Nat) :
    consume xs i = xs.eraseIdx i := by
  unfold consume
  split
  · rename_i h
    rw [promote_exact xs h]
    rfl
  · rename_i h
    simp [List.eraseIdx_eq_take_drop_succ, List.take_of_length_le (by omega : xs.length ≤ i),
      List.drop_eq_nil_of_le (by omega : xs.length ≤ i + 1)]

class Ops where
  load : {α : Type} → List α → Nat → Option α
  put : {α : Type} → List α → Nat → α → List α
  dequeue : {α : Type} → List α → Nat → List α
  number : Arithmetic
  index : Int32 → Nat → Checked Nat
  room : Nat → Nat → Bool → Bool
  logical : Logical
  assertOk : Bool → Checked Unit

def reference : Ops where
  load xs i := xs[i]?
  put xs i v := xs.set i v
  dequeue xs i := xs.eraseIdx i
  number := AriaJournalScalarGuards.reference
  index i n := if i.toInt < 0 || n ≤ i.toInt.toNat then .error (some .arrayBounds)
    else .ok i.toInt.toNat
  room occupied capacity self := decide (occupied + (if self then 1 else 0) < capacity)
  logical isAnd lhs rhs := match lhs with
    | .error e => .error e
    | .ok b => if b == isAnd then rhs () else .ok b
  assertOk b := if b then .ok () else .error (some .assertion)

/-- Checked wide arithmetic, signed remainder narrowing, short-circuit evaluation,
    and guards on subscripts and bounded mailbox writes. The currently executing
    self message occupies slot zero until the end of the atomic step. -/
def cpp : Ops where
  load xs i := xs.toArray[i]?
  put xs i v := (xs.toArray.setIfInBounds i v).toList
  dequeue xs i := consume xs i
  number := AriaJournalScalarGuards.native
  index i n := if 0 ≤ i.toInt ∧ i.toInt < (n : Int) then .ok i.toInt.toNat
    else .error (some .arrayBounds)
  room occupied capacity self :=
    if self then decide (occupied + 1 < capacity) else decide (occupied < capacity)
  logical isAnd lhs rhs := do
    let l ← lhs
    if isAnd then
      if l then rhs () else return false
    else
      if l then return true else rhs ()
  assertOk b := match b with
    | true => .ok ()
    | false => .error (some .assertion)

theorem primitives_exact : cpp = reference := by
  unfold cpp reference
  rw [arithmetic_exact]
  congr 1
  · funext α xs i
    simp
  · funext α xs i v
    simp
  · funext α xs i
    exact consume_exact xs i
  · funext i n
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  · funext occupied capacity self
    cases self <;> rfl
  · funext isAnd lhs rhs
    cases lhs with
    | error => rfl
    | ok b => cases isAnd <;> cases b <;> rfl
  · funext b
    cases b <;> rfl

#print axioms primitives_exact
end AriaJournalPrimitives
