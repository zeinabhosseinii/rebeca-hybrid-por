import JournalWorklistReplay

namespace AriaLocalCapacity
open AriaCond AriaPorSafety AriaTimedJournalProof AriaWorklist

-- Projection of JournalLocalCapacity onto its only changing field.
-- One actor, one pending tick until the failing assertion.
def counter (limit : Nat) : Expansion Nat := fun n =>
  if n < limit then [(1, .advance (n+1))] else [(1, .fault .assertion)]

private theorem snoc {ref : Expansion Nat} {a b c : Vertex Nat}
    (p : Path (Erase (graph ref)) a b) (e : Erase (graph ref) b c) :
    Path (Erase (graph ref)) a c := by
  induction p with
  | refl => exact .cons e (.refl _)
  | cons h _ ih => exact .cons h (ih e)

theorem reaches {n limit : Nat} (h : n ≤ limit) :
    Path (Erase (graph (counter limit))) (.live 0) (.live n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    apply snoc (ih (by omega))
    exact ⟨1, by simp [graph, counter, show n < limit by omega]⟩

theorem assertion_reachable (limit : Nat) :
    Path (Erase (graph (counter limit))) (.live 0) (.observed .assertion) :=
  snoc (reaches (Nat.le_refl limit)) ⟨1, by simp [graph, counter]⟩

-- Each occupied slot decodes to just one n. No assumption about hashing,
-- collision resolution, duplicate slots or the worklist traversal order.
theorem required_slots (k : Nat) (slots : List (Option Nat))
    (has : ∀ i < k, some i ∈ slots) : k ≤ slots.length := by
  induction k generalizing slots with
  | zero => omega
  | succ k ih =>
    have present := has k (by omega)
    have lower := ih (slots.erase (some k)) (by
      intro i hi
      exact (List.mem_erase_of_ne (by simp; omega)).mpr (has i (by omega)))
    rw [List.length_erase_of_mem present] at lower
    have pos : 0 < slots.length := List.length_pos_of_mem present
    omega

theorem replay_needs_space {limit : Nat} {order : List Nat}
    (ok : replayQueue (counter limit) order [] [0] = true)
    (slots : List (Option Nat))
    (retained : ∀ i ∈ order, some i ∈ slots) : limit + 1 ≤ slots.length := by
  apply required_slots
  intro i h
  exact retained i ((visited_iff ok i).mpr (reaches (by omega)))

theorem default_capacity_obstruction (order : List Nat) (slots : List (Option Nat))
    (capacity : slots.length = 2^24)
    (retained : ∀ i ∈ order, some i ∈ slots) :
    replayQueue (counter 16777216) order [] [0] ≠ true := by
  intro ok
  have need := replay_needs_space ok slots retained
  rw [capacity] at need
  exact (by decide : ¬ (16777216 + 1 ≤ 2^24)) need

#print axioms assertion_reachable
#print axioms default_capacity_obstruction
end AriaLocalCapacity
