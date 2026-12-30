import JournalAllocation
open AriaQueueMemory
namespace QueueMemoryTest
def full := include_str "full.queue.cpp"
def online := include_str "online.queue.cpp"
theorem fullOK : matchesLoop full = true := by native_decide
theorem onlineOK : matchesLoop online = true := by native_decide
example : matchesLoop (online.replace "senderQueue" "messageQueue") = false := by native_decide
example : matchesLoop (full.replace "shiftQueue - 1" "shiftQueue + 1") = false := by native_decide
example : matchesLoop (online.replace "char* __tempvar" "int __tempvar") = false := by native_decide
theorem nativeColumns {α β : Type} (xs : List α) (column : α → β) (h : i < xs.length) :
    execute online (xs.map column) i =
      some (column xs[i] :: (xs.eraseIdx i).map column) := by
  simpa only [AriaJournalPrimitives.primitives_exact, AriaJournalPrimitives.reference] using
    column_exact xs column onlineOK h
end QueueMemoryTest

namespace QueueMemoryTest
open AriaPayloadLifetime
theorem liveAfterPromotion (h : i < n) (bound : off < width) :
    ∃ id < n, address true width (AriaJournalPrimitives.promote (allocate n) i) 0 off =
      some (id,off) := by
  have fits : i < (allocate n).length := by simpa [allocation_exact]
  have step : execute online (allocate n) i =
      some (AriaJournalPrimitives.promote (allocate n) i) := by
    simp [execute, onlineOK, fits]
  exact (selected_live (starts_owned n) onlineOK fits step).2 0 off (by omega) bound
end QueueMemoryTest

namespace QueueMemoryTest
open AriaAllocation
def allocFull := include_str "full.allocation.cpp"
def allocOnline := include_str "online.allocation.cpp"
theorem allocationFullOK : recognized allocFull = true := by native_decide
theorem allocationOnlineOK : recognized allocOnline = true := by native_decide
example : recognized (allocFull.replace "i < maxQueueLength" "i <= maxQueueLength") = false := by native_decide
example : recognized (allocOnline.replace "new char*[storageLength]()" "new char*[storageLength]") = false := by native_decide
example : run allocFull 0 4 = some [none] := by simp [layout allocationFullOK, storage]
example : run allocOnline 2 0 = some [none, none] := by rw [layout allocationOnlineOK]; rfl
end QueueMemoryTest
