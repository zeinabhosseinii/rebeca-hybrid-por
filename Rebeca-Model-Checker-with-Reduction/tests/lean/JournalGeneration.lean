import JournalPayloadLifetime
namespace AriaGeneration
open AriaPayloadLifetime

-- Abstract ordinary successful new[] / delete[] events. A fresh generation is
-- issued even if the allocator recycles an address. No wraparound or races.
structure Heap where
  serial : Nat
  live : Nat → Option Nat

inductive Step : Heap → Heap → Prop where
  | alloc (h : Heap) (a : Nat) (vacant : h.live a = none) :
      Step h ⟨h.serial + 1, fun p => if p = a then some (h.serial + 1) else h.live p⟩
  | free (h : Heap) (a g : Nat) (owned : h.live a = some g) :
      Step h ⟨h.serial, fun p => if p = a then none else h.live p⟩

inductive Steps : Heap → Heap → Prop where
  | refl (h) : Steps h h
  | cons : Step h k → Steps k l → Steps h l

theorem serial_mono (e : Step h k) : h.serial ≤ k.serial := by
  cases e <;> simp

theorem old_generation (e : Step h k) (old : g ≤ h.serial)
    (live : k.live a = some g) : h.live a = some g := by
  cases e with
  | alloc p _ =>
    change (if a = p then some (h.serial + 1) else h.live a) = some g at live
    split at live
    · have := Option.some.inj live
      omega
    · exact live
  | free p _ _ =>
    change (if a = p then none else h.live a) = some g at live
    split at live <;> simp_all

theorem monotone (run : Steps h k) : h.serial ≤ k.serial := by
  induction run with
  | refl => exact Nat.le_refl _
  | cons e _ ih => exact Nat.le_trans (serial_mono e) ih

theorem no_resurrection (run : Steps h k) (old : g ≤ h.serial)
    (live : k.live a = some g) : h.live a = some g := by
  induction run with
  | refl => exact live
  | cons e _ ih => exact old_generation e old (ih (Nat.le_trans old (serial_mono e)) live)

-- A matching old allocation ID at return implies validity at every intermediate
-- point along the modeled sequence, even under address reuse.
theorem continuous (before : Steps entry mid) (after : Steps mid finish)
    (old : g ≤ entry.serial) (live : finish.live a = some g) :
    mid.live a = some g :=
  no_resurrection after (Nat.le_trans old (monotone before)) live

theorem selected_byte {base generation : Nat → Nat} (before : Steps entry mid) (after : Steps mid finish)
    (slotsOK : During n slots) (hi : i < n) (hw : off < width)
    (issued : ∀ id, id < n → generation id ≤ entry.serial)
    (checked : ∀ id, id < n → finish.live (base id) = some (generation id)) :
    ∃ id < n, address true width slots i off = some (id,off) ∧
      mid.live (base id) = some (generation id) := by
  obtain ⟨id,b,h⟩ := valid_address slotsOK hi hw
  exact ⟨id,b,h,continuous before after (issued id b) (checked id b)⟩

#print axioms selected_byte
end AriaGeneration
