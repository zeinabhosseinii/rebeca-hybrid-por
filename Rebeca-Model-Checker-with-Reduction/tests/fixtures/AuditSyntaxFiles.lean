import JournalSyntaxCodec

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected model JSON paths")
  let mut total := 0
  for path in paths do
    match AriaSyntaxCodec.auditBodies (← IO.FS.readFile path) with
    | .error msg => throw (IO.userError s!"{path}: {msg}")
    | .ok n => total := total + n
  IO.println s!"{paths.length} models, {total} bodies"
