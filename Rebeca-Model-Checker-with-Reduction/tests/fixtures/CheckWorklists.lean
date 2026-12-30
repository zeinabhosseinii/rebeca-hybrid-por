import JournalWorklistReplay

open AriaWorklist AriaTimedJournalProof

-- The same label has duplicate outcomes and a fault. No fault is enqueued.
private def sample : Expansion Nat
  | 0 => [(1,.advance 1),(1,.advance 1),(1,.fault .assertion),(2,.advance 2)]
  | 1 => [(3,.advance 0)]
  | 2 => [(4,.advance 3)]
  | _ => [(0,.fault .deadlock)]

example : replayQueue sample [0,2,3,1] [] [0] = true := by native_decide
example : replayQueue sample [0,1,2,3] [] [0] = true := by native_decide
example : replayQueue sample [0,3,2,1] [] [0] = false := by native_decide
example : replayQueue sample [0,1,2] [] [0] = false := by native_decide
example : replayQueue sample [0,1,1,2,3] [] [0] = false := by native_decide
example : replayQueue sample [0,2,3,1,4] [] [0] = false := by native_decide

def main (dirs : List String) : IO Unit := do
  if dirs.isEmpty then throw (IO.userError "supply at least one replay directory")
  let mut failures := 0
  for dir in dirs do
    let model ← IO.FS.readFile (dir ++ "/Model.json")
    let log ← IO.FS.readFile (dir ++ "/full.trace")
    match checkOrder model log with
    | some order => IO.println s!"{dir}: {order.length} states"
    | none =>
      failures := failures + 1
      IO.println s!"{dir}: rejected"
  if failures != 0 then throw (IO.userError s!"{failures} rejected")
