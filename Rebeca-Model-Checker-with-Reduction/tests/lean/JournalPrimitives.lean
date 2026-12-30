import JournalScalarGuards
namespace AriaJournalPrimitives
open AriaTimedJournalProof AriaJournalScalarGuards
abbrev Checked := Except (Option Failure)
abbrev Logical := Bool → Checked Bool → (Unit → Checked Bool) → Checked Bool

class Ops where
  number : Arithmetic
  index : Int32 → Nat → Checked Nat
  room : Nat → Nat → Bool → Bool
  logical : Logical
  assertOk : Bool → Checked Unit

def reference : Ops where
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
