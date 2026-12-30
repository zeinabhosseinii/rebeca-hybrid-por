import JournalQueueMemory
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
