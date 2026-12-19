import NativeEmptyStorage

open AriaExecutableLayout

/-- Check the actual Java projection against the model and print the verified
    layout as JSON. No generated Lean source is required for these inputs. -/
def main (args : List String) : IO Unit := do
  let [model, ast, actor, handler, pointerArg, capacityArg] := args |
    throw (IO.userError "usage: LayoutAudit model.rebeca ast.json actor handler pointerBytes capacity")
  let some pointerSize := pointerArg.toNat? | throw (IO.userError "invalid pointer width")
  if pointerSize != 4 && pointerSize != 8 then throw (IO.userError "unsupported pointer width")
  let some capacity := capacityArg.toNat? | throw (IO.userError "invalid payload capacity")
  let source ← IO.FS.readFile model
  let wire ← IO.FS.readFile ast
  match verifyWire source actor handler wire pointerSize capacity with
  | .error reason => throw (IO.userError reason)
  | .ok cert => IO.println cert.2.layout.encode.compress
