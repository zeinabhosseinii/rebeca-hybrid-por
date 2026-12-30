import JournalNativeReplay
namespace AriaQueueMemory
open AriaJournalPrimitives

def swapLine (ty field : String) : String :=
  let column := "rebecs[rebecId]->" ++ field
  let a := column ++ "[shiftQueue]"
  let b := column ++ "[shiftQueue - 1]"
  "{ " ++ ty ++ " __tempvar = " ++ a ++ "; " ++ a ++ " = " ++ b ++ "; " ++ b ++ " = __tempvar; }"

def columns := [("int","executionTime"),("int","deadline"),("MessageId","messageQueue"),
  ("ActorId","senderQueue"),("char*","paramQueue")]

def expected := ["void AbstractTimedRebecaAnalyzer::changeOrder(int rebecId, int alternativesCounter) {",
  "for(int shiftQueue = alternativesCounter; shiftQueue > 0; shiftQueue--) {"] ++
  columns.map (fun p => swapLine p.1 p.2) ++ ["}", "}"]

def matchesLoop (cppText : String) : Bool :=
  ((cppText.splitOn "\n").map String.trim).filter (!·.isEmpty) == expected

/-- The semantics of the recognized loop on one valid, nonaliasing column.
    A projection may be a time, deadline, tag, sender or payload pointer. -/
def execute {α : Type} (src : String) (values : List α) (slot : Nat) : Option (List α) :=
  if matchesLoop src && slot < values.length then some (promote values slot) else none

theorem column_exact {α β : Type} (xs : List α) (column : α → β)
    (ok : matchesLoop src = true) (h : i < xs.length) :
    execute src (xs.map column) i =
      some (column xs[i] :: (cpp.dequeue xs i).map column) := by
  have fits : i < (xs.map column).length := by simpa
  simp only [execute, ok, decide_eq_true fits, Bool.and_self, if_true,
    promote_exact _ fits, List.getElem_map, primitives_exact]
  change some (_ :: (xs.map column).eraseIdx i) = some (_ :: (xs.eraseIdx i).map column)
  simp [List.eraseIdx_eq_take_drop_succ, List.map_take, List.map_drop]

theorem write_read {α : Type} (xs : List α) (v : α) (h : i < xs.length) :
    cpp.load (cpp.put xs i v) i = some v := by
  rw [primitives_exact]
  change (xs.set i v)[i]? = some v
  simp [h]

#print axioms column_exact
#print axioms write_read
end AriaQueueMemory
