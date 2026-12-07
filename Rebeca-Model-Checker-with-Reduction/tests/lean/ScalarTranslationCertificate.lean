import ScalarSnapshot

namespace AriaScalarTranslationCertificate

open AriaScalarAst AriaScalarNative AriaScalarSnapshot AriaLocalSviStorage AriaUntimedReplay

/-- Normalize block structure while preserving expression order and all
    choices. The continuation is executed only after normal completion. -/
def normalizeInto : Body → Body → Body
  | .skip, rest => rest
  | .seq first second, rest => normalizeInto first (normalizeInto second rest)
  | .branch test yes no, rest =>
    .seq (.branch test (normalizeInto yes .skip) (normalizeInto no .skip)) rest
  | .assign i e, rest => .seq (.assign i e) rest
  | .assert e, rest => .seq (.assert e) rest

def normalize (body : Body) : Body :=
  normalizeInto body .skip

private theorem run_seq_skip (args : Arguments) (body : Body) (store : Store) :
    AriaScalarAst.run args (.seq body .skip) store = AriaScalarAst.run args body store := by
  rw [AriaScalarAst.run]
  generalize AriaScalarAst.run args body store = results
  induction results with
  | nil => rfl
  | cons result rest ih =>
    rw [List.flatMap_cons, ih]
    cases result <;> rfl

private theorem run_seq_assoc (args : Arguments) (first next rest : Body) (store : Store) :
    AriaScalarAst.run args (.seq (.seq first next) rest) store =
      AriaScalarAst.run args (.seq first (.seq next rest)) store := by
  simp only [AriaScalarAst.run, List.flatMap_assoc]
  congr 1
  funext result
  cases result <;> simp [AriaScalarAst.resume]

theorem normalize_into_preserves_run (args : Arguments) (body rest : Body) (fields : Store) :
    AriaScalarAst.run args (normalizeInto body rest) fields =
      AriaScalarAst.run args (.seq body rest) fields := by
  induction body generalizing rest fields with
  | skip => simp [normalizeInto, AriaScalarAst.run, AriaScalarAst.resume]
  | assign | «assert» => rfl
  | seq first second ihFirst ihSecond =>
    rw [normalizeInto, ihFirst, run_seq_assoc]
    simp only [AriaScalarAst.run]
    congr 1
    funext result
    cases result <;> simp [AriaScalarAst.resume, ihSecond, AriaScalarAst.run]
  | branch test yes no ihYes ihNo =>
    have yesSame := (ihYes .skip fields).trans (run_seq_skip args yes fields)
    have noSame := (ihNo .skip fields).trans (run_seq_skip args no fields)
    simp only [normalizeInto, AriaScalarAst.run, yesSame, noSame]

theorem normalize_preserves_run (args : Arguments) (body : Body) (fields : Store) :
    AriaScalarAst.run args (normalize body) fields = AriaScalarAst.run args body fields :=
  (normalize_into_preserves_run args body .skip fields).trans (run_seq_skip args body fields)

def check (source emitted : Body) : Bool :=
  decide (normalize source = normalize emitted)

theorem accepted_same_run {source emitted : Body} (accepted : check source emitted = true)
    (args : Arguments) (fields : Store) :
    AriaScalarAst.run args source fields = AriaScalarAst.run args emitted fields := by
  have same := of_decide_eq_true accepted
  rw [← normalize_preserves_run args source fields, ← normalize_preserves_run args emitted fields]
  exact congrArg (fun body => AriaScalarAst.run args body fields) same

theorem accepted_same_semantics {source emitted : Body}
    (accepted : check source emitted = true) (args : Arguments) (fields : Store) (out : AriaScalarAst.Result) :
    Executes args emitted fields out ↔ Executes args source fields out := by
  rw [← scalar_body_exact args emitted fields out, ← scalar_body_exact args source fields out,
    accepted_same_run accepted args fields]

/-- Every checked pair has the same outcomes after replay from the saved
    bytes of any well-formed snapshot and selected queue position. -/
theorem accepted_restored_replay_exact
    {source emitted : Body} (accepted : check source emitted = true)
    (saved : Words) (slots width slot : Nat)
    (messages : saved.messages.length = slots) (senders : saved.senders.length = slots)
    (payloads : saved.payloads.length = slots)
    (fixed : ∀ row ∈ saved.payloads, row.length = width)
    (params fields : List Int) (selected : saved.payloads[slot]? = some (wordBytes (payload width params)))
    (store : saved.store = wordBytes (packInts fields))
    (fitsParams : ∀ v ∈ params, fitsInt v) (fitsFields : ∀ v ∈ fields, fitsInt v)
    (table tableAfter : Table) (index : Nat)
    (stored : SaveAt (pack saved) index table tableAfter) (out : AriaScalarAst.Result) :
    let bytes := (tableAfter index).getD []
    let restored := restore slots width bytes
    let restoredParams := readInts params.length ((promote slot restored.payloads).headD [] |>.map Int.ofNat)
    let restoredFields := readInts fields.length (restored.store.map Int.ofNat)
    out ∈ replay (compileBody (fun i => restoredParams[i]?.getD 0) emitted
      (fun i => restoredFields[i]?.getD 0)) ↔
      Executes (fun i => params[i]?.getD 0) source (fun i => fields[i]?.getD 0) out :=
  (restored_slot_replay_exact emitted saved slots width slot messages senders payloads fixed
    params fields selected store fitsParams fitsFields table tableAfter index stored out).trans
    (accepted_same_semantics accepted _ _ _)

/-- The first-assertion convention on the emitted body reports an
    assertion exactly when one is possible in the source handler. -/
theorem accepted_reports_assertion {source emitted : Body}
    (accepted : check source emitted = true) (args : Arguments) (fields : Store)
    (defined : ¬ Executes args source fields .rejected) :
    AriaScalarAst.Result.assertion ∈ untilStop (replay (compileBody args emitted fields)) ↔
      Executes args source fields .assertion :=
  (checked_replay_reports_assertion args emitted fields
    (fun rejected => defined ((accepted_same_semantics accepted _ _ _).mp rejected))).trans
    (accepted_same_semantics accepted _ _ _)

#print axioms accepted_same_run
#print axioms accepted_restored_replay_exact
#print axioms accepted_reports_assertion

end AriaScalarTranslationCertificate
