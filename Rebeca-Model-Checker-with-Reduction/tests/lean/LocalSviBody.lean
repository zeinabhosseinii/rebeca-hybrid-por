import LocalSviGate

namespace AriaLocalSviBody

open AriaLocalSviGate AriaSendAnalysis AriaLocalSvi

/-- Executable control flow of a certified local handler. Expressions
    are already typed and interpreted as total scalar operations.
    Native state serialization and the queue pop are outside this body. -/
inductive Code (Store : Type) where
  | finish
  | update (assign : Int → Store → Store) (next : Code Store)
  | choose (test : Int → Store → Bool) (yes no : Code Store)

def Code.run (arg : Int) : Code Store → Store → Store
  | .finish, s => s
  | .update assign next, s => next.run arg (assign arg s)
  | .choose test yes no, s => if test arg s then yes.run arg s else no.run arg s

/-- Blocks thread the remaining statements as a continuation. A missing
    else branch of a parameter guard goes straight to the continuation. -/
def compileInto : Program Store → Code Store → Code Store
  | .skip, rest => rest
  | .assign update, rest => .update update rest
  | .seq first second, rest => compileInto first (compileInto second rest)
  | .branch test yes no, rest => .choose test (compileInto yes rest) (compileInto no rest)
  | .parameterBranch op bound body, rest =>
    .choose (fun arg _ => runMask op arg bound) (compileInto body rest) rest
  | .unsupported, rest => rest

theorem compileInto_preserves_execution {program : Program Store}
    (localProof : program.localOnly = true) (arg : Int) (s : Store) (rest : Code Store) :
    (program.execute arg s).map (rest.run arg) = some ((compileInto program rest).run arg s) := by
  induction program generalizing s rest with
  | skip => rfl
  | assign => rfl
  | seq first second ihFirst ihSecond =>
    have known : first.localOnly = true ∧ second.localOnly = true := by
      simpa [Program.localOnly] using localProof
    obtain ⟨mid, ran⟩ := local_total known.1 arg s
    have remaining := ihFirst known.1 s (compileInto second rest)
    rw [ran] at remaining
    have next := ihSecond known.2 mid rest
    simpa [Program.execute, compileInto, ran, ← Option.some.inj remaining] using next
  | branch test yes no ihYes ihNo =>
    have known : yes.localOnly = true ∧ no.localOnly = true := by
      simpa [Program.localOnly] using localProof
    cases decision : test arg s with
    | true => simpa [Program.execute, compileInto, Code.run, decision] using ihYes known.1 s rest
    | false => simpa [Program.execute, compileInto, Code.run, decision] using ihNo known.2 s rest
  | parameterBranch op bound body ih =>
    cases decision : runMask op arg bound with
    | true => simpa [Program.execute, compileInto, Code.run, decision] using ih localProof s rest
    | false => simp [Program.execute, compileInto, Code.run, decision]
  | unsupported => contradiction

theorem compiled_handler_agrees {program : Program Store}
    (localProof : program.localOnly = true) (arg : Int) (s : Store) :
    program.execute arg s = some ((compileInto program .finish).run arg s) := by
  have preserve := compileInto_preserves_execution localProof arg s Code.finish
  simpa [Code.run, Function.comp_def] using preserve

theorem inactive_compiled_body_unchanged
    (op : Comparison) (bound arg : Int) (body : Program Store) (s : Store)
    (inactive : ¬ op.holds arg bound) :
    (compileInto (.parameterBranch op bound body) .finish).run arg s = s := by
  have off : runMask op arg bound = false := by
    cases decision : runMask op arg bound with
    | true => exact (inactive ((mask_matches_comparison _ _ _).mp decision)).elim
    | false => rfl
  simp [compileInto, Code.run, off]

#print axioms compileInto_preserves_execution
#print axioms compiled_handler_agrees
#print axioms inactive_compiled_body_unchanged

end AriaLocalSviBody
