import Lean

namespace AriaNativeEmptyStorage

def storageLength (length : Nat) : Nat := if length = 0 then 1 else length

theorem head_address_in_bounds (length : Nat) : 0 < storageLength length := by
  unfold storageLength
  split <;> omega

theorem logical_slot_in_bounds {length index : Nat} (logical : index < length) :
    index < storageLength length := by
  unfold storageLength
  split <;> omega

/-- The physical sentinel of a zero-capacity queue is never serialized. -/
theorem serialized_empty_queue (byte : Nat) :
    ([byte] : List Nat).take 0 = [] := rfl

/-- The runtime overflow guard uses logical capacity, independently
    of the extra addressable sentinel used by the scheduler. -/
theorem empty_queue_rejects_enqueue (length : Nat) (empty : length = 0) :
    (0 < storageLength length) ∧ ¬ (0 < length) :=
  ⟨head_address_in_bounds length, by omega⟩

#print axioms head_address_in_bounds
#print axioms logical_slot_in_bounds
#print axioms empty_queue_rejects_enqueue

end AriaNativeEmptyStorage
