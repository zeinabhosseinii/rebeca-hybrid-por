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

-- ariaJournalArrayCast receives the source by const reference and fills
-- a fresh fixed-size result. Reject either out-of-bounds access.
def arrayLoop {α : Type} (convert : α → Option α) :
    Nat → Nat → List α → List α → Option (List α)
  | 0, _, _, dst => some dst
  | remaining+1, i, src, dst => do
    let value ← convert (← src.toArray[i]?)
    guard (i < dst.length)
    arrayLoop convert remaining (i+1) src (dst.toArray.setIfInBounds i value).toList

def arrayCopy {α : Type} (zero : α) (convert : α → Option α) (xs : List α) :=
  arrayLoop convert xs.length 0 xs (List.replicate xs.length zero)

-- After i iterations the source is unchanged, the first i output
-- elements have been written, and the remainder is still zero-initialized.
theorem array_suffix {α : Type} (zero : α) (convert : α → Option α)
    (xs before written : List α) (aligned : before.length = written.length) :
    arrayLoop convert xs.length before.length (before ++ xs)
      (written ++ List.replicate xs.length zero) =
      (xs.mapM convert).map (written ++ ·) := by
  induction xs generalizing before written with
  | nil => simp [arrayLoop]
  | cons x xs ih =>
    have load : (before ++ x::xs)[before.length]? = some x := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    have safe : before.length < (written ++ List.replicate (xs.length+1) zero).length := by
      simp [aligned]
    simp only [List.length_cons,arrayLoop,List.getElem?_toArray,load,Bind.bind,Option.some_bind,
      List.mapM_cons]
    cases h : convert x with
    | none => rfl
    | some y =>
      have write : ((written ++ List.replicate (xs.length+1) zero).toArray.setIfInBounds
          before.length y).toList = (written ++ [y]) ++ List.replicate xs.length zero := by
        simp only [Array.toList_setIfInBounds,List.toList_toArray,aligned,
          List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self,List.replicate_succ,
          List.set_cons_zero,List.append_assoc,List.singleton_append]
      have recCall := ih (before ++ [x]) (written ++ [y]) (by simp [aligned])
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
        List.append_assoc,List.singleton_append] at recCall
      simp only [Bind.bind,Option.some_bind,_root_.guard,safe,↓reduceIte,write,Pure.pure]
      rw [List.append_assoc,List.singleton_append,recCall]
      cases xs.mapM convert <;> simp

theorem array_copy_exact {α : Type} (zero : α) (convert : α → Option α) (xs : List α) :
    arrayCopy zero convert xs = xs.mapM convert := by
  simpa [arrayCopy] using array_suffix zero convert xs [] [] rfl

#print axioms array_copy_exact

class Ops where
  copy : {α : Type} → α → (α → Option α) → List α → Option (List α)
  load : {α : Type} → List α → Nat → Option α
  put : {α : Type} → List α → Nat → α → List α
  dequeue : {α : Type} → List α → Nat → List α
  number : Arithmetic
  index : Int32 → Nat → Checked Nat
  room : Nat → Nat → Bool → Bool
  logical : Logical
  assertOk : Bool → Checked Unit

def reference : Ops where
  copy _ f xs := xs.mapM f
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
  copy := arrayCopy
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
  · funext α zero f xs
    exact array_copy_exact zero f xs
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
