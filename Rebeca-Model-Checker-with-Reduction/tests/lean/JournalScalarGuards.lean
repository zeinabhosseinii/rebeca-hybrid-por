import JournalHandlerControl
import LocalSviScalars
import JournalArrayArgument
import JournalTranscriptProducer

namespace AriaJournalScalarGuards

open AriaTimedJournalProof
open AriaNativeCheckedIntOps (Op)
open AriaLocalSviScalars (signed8 signed16)

def signedWord (half bits : Int) : Int :=
  if bits < half then bits else bits - 2 * half

def nativeNarrow (half value : Int) : Int :=
  let remainder := value.tmod (2 * half)
  signedWord half (if remainder < 0 then remainder + 2 * half else remainder)

private theorem normalize_remainder (value modulus : Int) (positive : 0 < modulus) :
    (if value.tmod modulus < 0 then value.tmod modulus + modulus else value.tmod modulus) =
      value % modulus := by
  have lower := Int.emod_nonneg value (by omega : modulus ≠ 0)
  have upper := Int.emod_lt_of_pos value positive
  have abs : (modulus.natAbs : Int) = modulus := by omega
  rw [Int.tmod_eq_emod]
  by_cases sign : 0 ≤ value ∨ modulus ∣ value
  · simp [sign, Int.not_lt.mpr lower]
  · simp only [sign, if_false, abs]
    rw [if_pos (by omega)]
    omega

theorem narrow_byte_exact (value : Int) :
    nativeNarrow 128 value = signed8 (value % 256) := by
  have bits := normalize_remainder value 256 (by decide)
  unfold nativeNarrow
  change signedWord 128 (if value.tmod 256 < 0 then value.tmod 256 + 256 else value.tmod 256) = _
  rw [bits]
  unfold signedWord signed8
  split <;> split <;> omega

theorem narrow_short_exact (value : Int) :
    nativeNarrow 32768 value = signed16 (value % 256) (value / 256 % 256) := by
  have bits := normalize_remainder value 65536 (by decide)
  unfold nativeNarrow
  change signedWord 32768
    (if value.tmod 65536 < 0 then value.tmod 65536 + 65536 else value.tmod 65536) = _
  rw [bits]
  dsimp [signedWord, signed16]
  split <;> split <;> omega

theorem native_narrow_range (half value : Int) (positive : 0 < half) :
    -half ≤ nativeNarrow half value ∧ nativeNarrow half value < half := by
  simp only [nativeNarrow, normalize_remainder value (2 * half) (by omega)]
  have low := Int.emod_nonneg value (by omega : 2 * half ≠ 0)
  have high := Int.emod_lt_of_pos value (by omega : 0 < 2 * half)
  unfold signedWord
  split <;> omega

abbrev Read (S V : Type) := S → Except Failure V

structure Arithmetic where
  binary : Op → Int32 → Int32 → Except Failure Int32
  toByte : Int32 → Int32
  toShort : Int32 → Int32

def native : Arithmetic where
  binary op a b := (AriaNativeCheckedIntOps.execute op a b).mapError integerFailure
  toByte n := Int32.ofInt (nativeNarrow 128 n.toInt)
  toShort n := Int32.ofInt (nativeNarrow 32768 n.toInt)

def reference : Arithmetic where
  binary op a b :=
    ((AriaNativeCheckedIntOps.reference op a.toInt b.toInt).map Int32.ofInt).mapError integerFailure
  toByte n := Int32.ofInt (signed8 (n.toInt % 256))
  toShort n := Int32.ofInt (signed16 (n.toInt % 256) (n.toInt / 256 % 256))

theorem arithmetic_exact : native = reference := by
  have binary (op : Op) (a b : Int32) :
      native.binary op a b = reference.binary op a b := by
    have exact := AriaNativeCheckedIntOps.execute_matches_reference op a b
    change (AriaNativeCheckedIntOps.execute op a b).mapError integerFailure =
      ((AriaNativeCheckedIntOps.reference op a.toInt b.toInt).map Int32.ofInt).mapError integerFailure
    rw [← exact]
    cases AriaNativeCheckedIntOps.execute op a b with
    | error => rfl
    | ok word =>
      change Except.ok word = Except.ok (Int32.ofInt word.toInt)
      simp
  have b : native.toByte = reference.toByte := funext fun n => by
    simp [native, reference, narrow_byte_exact]
  have s : native.toShort = reference.toShort := funext fun n => by
    simp [native, reference, narrow_short_exact]
  have op : native.binary = reference.binary := funext fun operation => funext fun left =>
    funext fun right => binary operation left right
  have ext (x y : Arithmetic) (opp : x.binary = y.binary) (bb : x.toByte = y.toByte)
      (ss : x.toShort = y.toShort) : x = y := by
    cases x
    cases y
    cases opp
    cases bb
    cases ss
    rfl
  exact ext native reference op b s

inductive Scalar (S : Type) where
  | read (value : Read S Int32)
  | binary (op : Op) (left right : Scalar S)
  | index (array : Read S (List Int32)) (i : Scalar S)
  | negate (value : Scalar S)
  | toByte (value : Scalar S)
  | toShort (value : Scalar S)

def scalar (ops : Arithmetic) (s : S) : Scalar S → Except Failure Int32
  | .read value => value s
  | .binary op left right => do
    let l ← scalar ops s left
    let r ← scalar ops s right
    ops.binary op l r
  | .index array i => do
    let values ← array s
    let index ← scalar ops s i
    AriaJournalArrayArgument.checkedRead values (.ok index.toInt)
  | .negate value => do
    let operand ← scalar ops s value
    ops.binary .subtract 0 operand
  | .toByte value => (scalar ops s value).map ops.toByte
  | .toShort value => (scalar ops s value).map ops.toShort

inductive Guard (S : Type) where
  | read (value : Read S Bool)
  | index (array : Read S (List Bool)) (i : Scalar S)
  | compare (op : Int32 → Int32 → Bool) (left right : Scalar S)
  | not (arg : Guard S)
  | and (left right : Guard S)
  | or (left right : Guard S)

def guard (ops : Arithmetic) (s : S) : Guard S → Except Failure Bool
  | .read value => value s
  | .index array i => do
    let values ← array s
    let index ← scalar ops s i
    AriaJournalArrayArgument.checkedRead values (.ok index.toInt)
  | .compare op left right => do
    let l ← scalar ops s left
    let r ← scalar ops s right
    return op l r
  | .not arg => (guard ops s arg).map not
  | .and left right => do
    let active ← guard ops s left
    if active then guard ops s right else return false
  | .or left right => do
    let active ← guard ops s left
    if active then return true else guard ops s right

theorem guard_exact (s : S) (test : Guard S) :
    guard native s test = guard reference s test := by rw [arithmetic_exact]

/-- The subscript is evaluated before the read and before checked arithmetic.
    Only a successful result is stored. The journal admits these updates as
    statements, so the prefix/postfix expression value is discarded. -/
def updateIndexed (ops : Arithmetic) (operation : Op) (array : List Int32)
    (index : Except Failure Int32) : Except Failure (List Int32) := do
  let i ← index
  let old ← AriaJournalArrayArgument.checkedRead array (.ok i.toInt)
  let updated ← ops.binary operation old 1
  AriaJournalOrderedEvaluation.assign array (.ok i.toInt) (.ok updated)

theorem indexed_update_exact (op : Op) (array : List Int32) (index : Except Failure Int32) :
    updateIndexed native op array index = updateIndexed reference op array index := by
  rw [arithmetic_exact]

inductive Code (lookup : String → Option AriaResolvedSend.Binding) (S : Type) where
  | primitive (make : S → Handler lookup S)
  | updateIndex (op : Op) (array : Read S (List Int32)) (index : Scalar S)
      (resume : S → List Int32 → Handler lookup S)
  | seq (first second : Code lookup S)
  | branch (test : Guard S) (yes no : Code lookup S)
  | loop (test : Guard S) (body : Code lookup S)

def lower (ops : Arithmetic) : Code lookup S → AriaJournalHandlerControl.Body lookup S
  | .primitive make => .primitive make
  | .updateIndex op array index resume => .primitive fun s =>
    match array s >>= fun values => updateIndexed ops op values (scalar ops s index) with
    | .error reason => .terminal (.fault reason)
    | .ok values => resume s values
  | .seq first second => .seq (lower ops first) (lower ops second)
  | .branch test yes no => .branch (fun s => guard ops s test) (lower ops yes) (lower ops no)
  | .loop test body => .loop (fun s => guard ops s test) (lower ops body)

theorem native_guards_and_body_exact (select : SelectLayouts) (budget : Nat)
    (code : Code lookup S) (source : S) :
    AriaJournalHandlerControl.execute (nativeBody select) budget (lower native code) source =
    AriaJournalHandlerControl.execute referenceBody budget (lower reference code) source := by
  rw [arithmetic_exact, AriaJournalHandlerControl.native_control_exact]

structure Entry (lookup : String → Option AriaResolvedSend.Binding) where
  label : Nat
  budget : Nat
  code : Code lookup Nat

def lowerSchedule (ops : Arithmetic) (schedule : Nat → List (Entry lookup)) :
    Nat → List (AriaJournalHandlerControl.Scheduled lookup) :=
  fun source => (schedule source).map fun entry =>
    ⟨entry.label, entry.budget, lower ops entry.code⟩

theorem published_scalar_guard_faults
    (select : SelectLayouts) (schedule : Nat → List (Entry lookup)) (drained : Nat → Bool)
    (accepted : AriaVerifiedJournalResult.publishWithTranscript initial states
      (AriaJournalHandlerControl.expand (nativeBody select) (lowerSchedule native schedule) drained)
      full observe proposal = some publication) (reason : Failure) :
    AriaCond.Path (AriaPorSafety.Erase (graph
      (AriaJournalHandlerControl.expand referenceBody (lowerSchedule reference schedule) drained)))
      (.live initial) (.observed reason) ↔
    AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
      (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason) := by
  rw [arithmetic_exact] at accepted
  exact AriaJournalHandlerControl.publication_control_fault_exact
    select (lowerSchedule reference schedule) drained accepted reason

theorem fault_aware_scalar_publication
    (select : SelectLayouts) (schedule : Nat → List (Entry lookup)) (drained : Nat → Bool)
    (accepted : AriaJournalFaultAwareAudit.publish initial states
      (AriaJournalHandlerControl.expand (nativeBody select) (lowerSchedule native schedule) drained)
      full observe proposal = some publication) :
    (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph
      (AriaJournalHandlerControl.expand referenceBody (lowerSchedule reference schedule) drained)))
      (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid full publication.edges observe proposal.rank row) := by
  rw [arithmetic_exact,
    show nativeBody select = (referenceBody : Handler lookup Nat → List (Outcome Nat)) from
      funext (body_exact select)] at accepted
  exact AriaJournalFaultAwareAudit.publication_faults_and_commits accepted

/-- The aggregate declaration fills each element independently with the scalar
    default. This also applies to the Boolean array type. -/
def cppDefaultArray (value : V) : Nat → List V
  | 0 => []
  | n + 1 => value :: cppDefaultArray value n

theorem default_array_exact (value : V) (size : Nat) :
    cppDefaultArray value size = List.replicate size value := by
  induction size with
  | zero => rfl
  | succ n ih => simp [cppDefaultArray, List.replicate_succ, ih]

theorem default_array_read_exact (value : V) (size : Nat) (index : Int) :
    AriaJournalArrayArgument.checkedRead (cppDefaultArray value size) (.ok index) =
      (if index < 0 ∨ (size : Int) ≤ index then .error .arrayBounds else .ok value) := by
  rw [default_array_exact]
  by_cases negative : index < 0
  · simp [AriaJournalArrayArgument.checkedRead, negative]
  · have nonneg : 0 ≤ index := by omega
    by_cases outside : (size : Int) ≤ index
    · have h : ¬ index.toNat < size := by omega
      simp [AriaJournalArrayArgument.checkedRead, negative, outside, List.getElem?_replicate, h]
    · have h : index.toNat < size := by omega
      simp [AriaJournalArrayArgument.checkedRead, negative, outside, List.getElem?_replicate, h]

/-- Consume the actual trace certificate against the modeled expression and
    handler expansion. All decisions in the certified result satisfy the
    fault-aware policy against that same reference. -/
theorem certified_scalar_transcript
    (select : SelectLayouts) (schedule : Nat → List (Entry lookup)) (drained : Nat → Bool)
    (accepted : AriaJournalTranscriptProducer.certify initial states
      (AriaJournalHandlerControl.expand (nativeBody select) (lowerSchedule native schedule) drained)
      full online observe seen rows = some publication) :
    (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph
      (AriaJournalHandlerControl.expand referenceBody (lowerSchedule reference schedule) drained)))
      (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason)) ∧
    (∀ row ∈ publication.commits,
      AriaJournalFaultAwareAudit.CommitValid full publication.edges observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row) := by
  exact fault_aware_scalar_publication select schedule drained accepted

/-- Audit arbitrary schedules of modeled handlers, including indexed
    expressions and send primitives. Use the same native expansion for the
    transcript check and the source-level fault refinement. -/
theorem checked_online_handler_faults_and_commits
    (select : SelectLayouts) (schedule : Nat → List (Entry lookup)) (drained : Nat → Bool)
    (accepted : AriaJournalTranscriptProducer.checkOnline initial states
      (AriaJournalHandlerControl.expand (nativeBody select) (lowerSchedule native schedule) drained)
      full online observe seen rows = true) :
    (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph
      (AriaJournalHandlerControl.expand referenceBody (lowerSchedule reference schedule) drained)))
      (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step online))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason)) ∧
    (∀ row ∈ rows,
      AriaJournalFaultAwareAudit.CommitValid full online observe
        (AriaJournalTranscriptProducer.proposal states full online seen rows).rank row) := by
  rw [arithmetic_exact,
    show nativeBody select = (referenceBody : Handler lookup Nat → List (Outcome Nat)) from
      funext (body_exact select)] at accepted
  exact AriaJournalTranscriptProducer.checked_online_faults_and_commits accepted

#print axioms checked_online_handler_faults_and_commits

example : updateIndexed native .add [2147483647] (.ok 1) = .error .arrayBounds := rfl
example : updateIndexed native .add [2147483647] (.ok 0) = .error .numericOverflow := rfl
example : updateIndexed native .subtract [0, 7] (.ok 1) = .ok [0, 6] := rfl

example : native.toByte 128 = (-128 : Int32) := by decide
example : native.toByte (-129) = (127 : Int32) := by decide
example : native.toShort 32768 = (-32768 : Int32) := by decide
example : native.toShort (-32769) = (32767 : Int32) := by decide

#print axioms narrow_byte_exact
#print axioms narrow_short_exact
#print axioms native_guards_and_body_exact
#print axioms published_scalar_guard_faults

end AriaJournalScalarGuards
