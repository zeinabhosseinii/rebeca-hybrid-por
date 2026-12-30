import JournalPayloadLifetime
namespace AriaAllocation
open AriaPayloadLifetime

def source := [
  "constexpr int ariaStorageLength(int length) {",
  "return length == 0 ? 1 : length;", "}",
  "const int storageLength = ariaStorageLength(maxQueueLength);",
  "messageQueue = new MessageId[storageLength]();",
  "senderQueue = new ActorId[storageLength]();",
  "paramQueue = new char*[storageLength]();",
  "if(maxParamLength != 0)",
  "for (int i = 0; i < maxQueueLength; i++) {",
  "paramQueue[i] = new char[maxParamLength];",
  "memset (paramQueue[i], 0, sizeof (char)* (maxParamLength));", "}"]

def recognized (s : String) : Bool :=
  ((s.splitOn "\n").map String.trim).filter (!·.isEmpty) == source

def storage (n : Nat) := if n = 0 then 1 else n

-- Successful allocation only. Objects are named by their allocation index.
def fill : Nat → List (Option Nat) → List (Option Nat)
  | 0, table => table
  | k+1, table => (fill k table).set k (some k)

def run (s : String) (n w : Nat) : Option (List (Option Nat)) :=
  if recognized s then
    let table := List.replicate (storage n) none
    some (if w = 0 then table else fill n table)
  else none

theorem filled (k extra : Nat) :
    fill k (List.replicate (k + extra) none) =
      (allocate k).map some ++ List.replicate extra none := by
  induction k generalizing extra with
  | zero => simp [fill, allocate]
  | succ k ih =>
    rw [fill, show k + 1 + extra = k + (extra + 1) by omega, ih,
        List.replicate_succ, allocate, List.map_append]
    have len : ((allocate k).map some).length = k := by simp [allocation_exact]
    rw [List.set_append_right k _ (by omega : ((allocate k).map some).length ≤ k), len]
    simp

theorem layout (ok : recognized s = true) (n w : Nat) :
    run s n w = some (if n = 0 ∨ w = 0 then List.replicate (storage n) none
      else (allocate n).map some) := by
  by_cases hn : n = 0
  · simp [hn, run, ok, fill]
  by_cases hw : w = 0
  · simp [hw, run, ok]
  simpa [run, ok, storage, hn, hw] using filled n 0

theorem after_selection (ok : recognized s = true) (loop : AriaQueueMemory.matchesLoop cpp = true)
    (created : run s n w = some table) (iok : i < n) (bound : off < w)
    (selected : AriaQueueMemory.execute cpp (table.filterMap id) i = some next) :
    During n next ∧ ∀ j, j < n → ∃ obj < n, address true w next j off = some (obj, off) := by
  rw [layout ok, if_neg (by omega)] at created
  cases created
  have eq : ((allocate n).map some).filterMap id = allocate n := by
    generalize allocate n = xs
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  rw [eq] at selected
  have h := selected_live (width := w) (starts_owned n) loop
    (by simpa [allocation_exact] using iok) selected
  exact ⟨h.1, fun j hj => h.2 j off hj bound⟩

#print axioms after_selection
end AriaAllocation
