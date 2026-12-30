import JournalQueueMemory

namespace AriaPayloadLifetime
open AriaJournalPrimitives

-- Successful array new is modeled by a fresh allocation identity, not
-- by address arithmetic on unrelated native pointers.
abbrev Ptr := Nat × Nat

inductive During (capacity : Nat) : List Nat → Prop where
  | allocated : During capacity (List.range capacity)
  | reorder {slots} (h : During capacity slots) {i : Nat} (valid : i < slots.length) :
      During capacity (promote slots i)
  | swap {slots} (h : During capacity slots) (before after : List Nat) (a b : Nat)
      (atPair : slots = before ++ a :: b :: after) :
      During capacity (before ++ b :: a :: after)

theorem promote_perm (slots : List Nat) (valid : i < slots.length) :
    (promote slots i).Perm slots := by
  induction slots generalizing i with
  | nil => simp at valid
  | cons a xs ih =>
    cases i with
    | zero => exact List.Perm.refl _
    | succ j =>
      have lt : j < xs.length := by simpa using valid
      have tail := ih lt
      rw [promote_exact xs lt] at tail
      rw [promote, promote_exact xs lt]
      exact (List.Perm.swap _ _ _).trans (tail.cons a)

theorem owns (h : During n slots) : slots.Perm (List.range n) := by
  induction h with
  | allocated => exact List.Perm.refl _
  | reorder _ valid ih => exact (promote_perm _ valid).trans ih
  | swap _ before after a b eq ih =>
    rw [eq] at ih
    exact (List.Perm.append_left before (List.Perm.swap _ _ _)).trans ih

def address (alive : Bool) (width : Nat) (slots : List Nat) (i off : Nat) : Option Ptr := do
  if alive && off < width then some (← slots[i]?, off) else none

theorem valid_address (h : During n slots) (inside : i < n) (bound : off < width) :
    ∃ id < n, address true width slots i off = some (id,off) := by
  have p := owns h
  have len : slots.length = n := by simpa using p.length_eq
  have hi : i < slots.length := len.symm ▸ inside
  refine ⟨slots[i], List.mem_range.mp (p.mem_iff.mp (List.getElem_mem hi)), ?_⟩
  simp [address, bound, List.getElem?_eq_getElem hi]

theorem disjoint (h : During n slots)
    (left : address true width slots i x = some ptr)
    (right : address true width slots j y = some ptr) : i = j ∧ x = y := by
  have nd := (owns h).nodup_iff.mpr List.nodup_range
  cases a : slots[i]? with
  | none => simp [address,a] at left
  | some u =>
    cases b : slots[j]? with
    | none => simp [address,b] at right
    | some v =>
      simp [address,a,b] at left right
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (left.2.trans right.2.symm)
      have hi : i < slots.length := by
        apply Classical.byContradiction
        intro hn
        rw [List.getElem?_eq_none (by omega)] at a
        contradiction
      exact ⟨List.getElem?_inj hi nd (a.trans b.symm), rfl⟩

theorem released (width : Nat) (slots : List Nat) (i off : Nat) :
    address false width slots i off = none := by simp [address]

theorem empty_payload (slots : List Nat) (i off : Nat) :
    address true 0 slots i off = none := by simp [address]

/-- The modeled allocation loop appends the next fresh object identity. -/
def allocate : Nat → List Nat
  | 0 => []
  | n+1 => allocate n ++ [n]

theorem allocation_exact (n : Nat) : allocate n = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [allocate, ih, List.range_succ]

theorem starts_owned (n : Nat) : During n (allocate n) := by
  rw [allocation_exact]
  exact .allocated

theorem selected_live (run : During n slots) (srcOK : AriaQueueMemory.matchesLoop src = true)
    (hi : i < slots.length) (step : AriaQueueMemory.execute src slots i = some next) :
    During n next ∧ ∀ j off, j < n → off < width →
      ∃ id < n, address true width next j off = some (id,off) := by
  simp [AriaQueueMemory.execute, srcOK, hi] at step
  subst next
  have kept := During.reorder run hi
  exact ⟨kept, fun _ _ h b => valid_address kept h b⟩

#print axioms selected_live
#print axioms valid_address
#print axioms disjoint
end AriaPayloadLifetime
