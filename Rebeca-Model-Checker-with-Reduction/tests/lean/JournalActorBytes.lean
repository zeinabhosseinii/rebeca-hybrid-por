import JournalJavaArraySend

namespace AriaActorBytes
open AriaJournalJavaArraySend

-- Straight-line fragment inside the non-null, in-slot branch of auditPayloadByte.
-- The caller has already loaded a live pointer and computed index - offset.
inductive Code where
  | atZero (byte : Nat) (rest : Code)
  | above (limit byte : Nat) (rest : Code)
  | extract (stride last mask : Nat)

def render : Code → List String
  | .atZero b k => s!"if (pos == 0) return {b};" :: render k
  | .above n b k => s!"if (pos > {n}) return {b};" :: render k
  | .extract s n m =>
    [s!"return (static_cast<unsigned long long>(ref->myID) >> ({s} * ({n} - pos))) & {m};"]

-- Reject an underflow or an invalid shift, even on a path the caller never takes.
def run (id : BitVec 32) (pos : Nat) : Code → Option Nat
  | .atZero b k => if pos == 0 then some b else run id pos k
  | .above n b k => if pos > n then some b else run id pos k
  | .extract s n m =>
    if pos > n || s * (n - pos) >= 64 then none else
      some (((id.setWidth 64 >>> (s * (n - pos))) &&& BitVec.ofNat 64 m).toNat)

def encoder := Code.atZero 1 (.above 4 0 (.extract 8 4 255))

theorem extract_exact (id : BitVec 32) (i : Nat) :
    ((id.setWidth 64 >>> i) &&& BitVec.ofNat 64 255).toNat =
      id.toNat / 2^i % 256 := by
  have small : id.toNat < 2^64 := Nat.lt_trans id.isLt (by decide)
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

def slot (id : BitVec 32) := (List.range 8).mapM (fun p => run id p encoder)

theorem slot_exact (id : BitVec 32) : slot id = some (actorSlot id.toNat) := by
  unfold slot
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.mapM_cons, List.mapM_nil, encoder, run, extract_exact]
  simp [actorSlot, Nat.reducePow, Nat.reduceMul, Nat.reduceSub]

theorem slots_exact (ids : List (BitVec 32)) :
    ids.mapM slot = some (ids.map fun id => actorSlot id.toNat) := by
  induction ids with
  | nil => rfl
  | cons head tail ih => rw [List.mapM_cons, slot_exact, ih]; rfl

theorem slot_injective (a b : BitVec 32) : slot a = slot b ↔ a = b := by
  rw [slot_exact, slot_exact, Option.some.injEq, actorSlot_exact a.isLt b.isLt]
  exact ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩

-- Each slice starts immediately after the position declaration and ends
-- at the closing brace. Check the complete slice, including the return.
def slices (source : String) : List (List String) :=
  ((source.splitOn "const size_t pos = index - offset;").drop 1).map fun block =>
    (((block.splitOn "}").headD "").trim.splitOn "\n").map String.trim

def matchesSource (source : String) (count : Nat) : Bool :=
  count > 0 && slices source == List.replicate count (render encoder)

theorem checked_slices {source : String} {count : Nat}
    (ok : matchesSource source count = true) :
    (slices source).length = count ∧
    ∀ block ∈ slices source, ∃ code, render code = block ∧
      ∀ id : BitVec 32, (List.range 8).mapM (fun p => run id p code) =
        some (actorSlot id.toNat) := by
  simp only [matchesSource, Bool.and_eq_true, beq_iff_eq] at ok
  rw [ok.2]
  refine ⟨List.length_replicate, ?_⟩
  intro block mem
  exact ⟨encoder, (List.mem_replicate.mp mem).2.symm, slot_exact⟩

#print axioms slots_exact
#print axioms slot_injective
#print axioms checked_slices
end AriaActorBytes
