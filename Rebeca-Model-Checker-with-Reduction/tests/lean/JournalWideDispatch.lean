import JournalNativeReplay

namespace AriaWideDispatch
open AriaNativeCheckedIntOps AriaJournalJavaArraySend AriaTimedJournalProof

/-- Restricted grammar of the nested conditional in generated ariaWideInt.
    Reject unknown expressions instead of interpreting them as a default. -/
def testOp : String → Option Op
  | "add" => some .add
  | "subtract" => some .subtract
  | "multiply" => some .multiply
  | "divide" => some .divide
  | "remainder" => some .remainder
  | "leftShift" => some .leftShift
  | "rightShift" => some .rightShift
  | _ => none

def rhsOp : String → Option Op
  | "left + right" => some .add
  | "left - right" => some .subtract
  | "left * right" => some .multiply
  | "ariaIntDivide(left, right, false)" => some .divide
  | "ariaIntDivide(left, right, true)" => some .remainder
  | "left * ariaIntShiftScale(right)" => some .leftShift
  | "ariaIntShiftRight(left, ariaIntShiftScale(right))" => some .rightShift
  | _ => none

def signature := "constexpr std::int64_t ariaWideInt(std::int64_t left, std::int64_t right, AriaIntOp operation) {"

def extract (header : String) : Option (Op → Op) := do
  let [_,tail] := header.splitOn signature | none
  let body :: _ :: _ := tail.splitOn "}" | none
  let text := String.intercalate " " (((body.splitOn "\n").map String.trim).filter (!·.isEmpty))
  guard (text.startsWith "return " && text.endsWith ";")
  let last :: tests := (((text.drop 7).dropRight 1).splitOn " : ").reverse | none
  let fallback ← rhsOp last
  let cases ← tests.reverse.mapM fun row => do
    let [lhs,rhs] := row.splitOn " ? " | none
    let pre := "operation == AriaIntOp::"
    guard (lhs.startsWith pre)
    return (← testOp (lhs.drop pre.length), ← rhsOp rhs)
  return fun op => (cases.lookup op).getD fallback

def valid (f : Op → Op) : Bool :=
  [Op.add,.subtract,.multiply,.divide,.remainder,.leftShift,.rightShift].all
    fun op => decide (f op = op)

theorem dispatch_exact (ok : valid f = true) : f = id := by
  funext op
  exact of_decide_eq_true (List.all_eq_true.mp ok op (by cases op <;> simp))

def runtime (f : Op → Op) : AriaJournalPrimitives.Ops :=
  { AriaJournalPrimitives.cpp with number :=
    { AriaJournalScalarGuards.native with
      binary := fun op => AriaJournalScalarGuards.native.binary (f op) } }

def checked (header : String) : Option AriaJournalPrimitives.Ops :=
  match extract header with
  | none => none
  | some f => if valid f then some (runtime f) else none

theorem extracted_exact (ok : checked header = some ops) :
    ops = AriaJournalPrimitives.reference := by
  cases h : extract header with
  | none => simp [checked,h] at ok
  | some f =>
    by_cases v : valid f = true
    · simp [checked,h,v] at ok
      subst ops
      rw [dispatch_exact v]
      exact AriaJournalPrimitives.primitives_exact
    · simp [checked,h,v] at ok

theorem model_exact (ok : checked header = some ops) (ast : String) (fuel : Nat) :
    @modelWith ops ast fuel = model ast fuel ∧
    @widthsWith ops ast fuel = branchWidths ast fuel := by
  rw [extracted_exact ok]
  exact ⟨rfl,rfl⟩

open AriaNativeReplay AriaFaultAuditCertificate AriaOnlineCommitCertificate AriaFinitePor

theorem extracted_replay_sound (source : checked header = some ops) (ok : replay ast exhaustive online observe = some (raw,rows)) :
    ∃ states ready reference,
      @modelWith ops ast (rowBudget exhaustive) = some (states,ready,reference) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step raw)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows, AriaJournalFaultAwareAudit.CommitValid (edgesOf states reference)
        raw observe (AriaJournalTranscriptProducer.proposal states (edgesOf states reference)
          raw (seenOf raw) rows).rank row) :=
  by
    obtain ⟨states,ready,reference,built,errors,commits⟩ := replay_sound ok
    exact ⟨states,ready,reference,(model_exact source _ _).1.trans built,errors,commits⟩

#print axioms extracted_replay_sound
#print axioms model_exact
end AriaWideDispatch
