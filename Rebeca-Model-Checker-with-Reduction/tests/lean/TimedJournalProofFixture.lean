import TimedJournalProof

open AriaTimedJournalProof

namespace AriaTimedJournalProofFixture

def lookup : String → Option AriaResolvedSend.Binding := fun _ => none
def select : SelectLayouts := fun _ _ => none

def assertionBody : Handler lookup Unit := .terminal (.fault .assertion)

def overflowBody : Handler lookup Unit :=
  .arithmetic .multiply 2147483647 2 fun _ => .terminal (.advance ())

def late : Candidate lookup Unit := ⟨1, 2, 1, assertionBody⟩
def atDeadline : Candidate lookup Unit := ⟨2, 2, 2, assertionBody⟩
def overflow : Candidate lookup Unit := ⟨3, 0, 0, overflowBody⟩

example : nativeDispatch select late = [.fault .deadlineMissed] := by decide
example : nativeDispatch select atDeadline = [.fault .assertion] := by decide
example : nativeDispatch select overflow = [.fault .numericOverflow] := by decide

def byteOverflowBody : Handler lookup Unit :=
  .cast .byte (.finite 128 1 (by decide)) fun _ => .terminal (.advance ())

example : nativeBody select byteOverflowBody = [.fault .numericOverflow] := by decide

example : AriaFttsTimingCertificate.checkedTimes ⟨some 2147483647, none⟩ 1 2147483647
    = none := by decide
example : AriaFttsTimingCertificate.checkedTimes ⟨none, some 2147483647⟩ 1 2147483647
    = none := by decide

def schedule : Unit → List (Candidate lookup Unit) := fun _ => [late, atDeadline, overflow]
def drained : Unit → Bool := fun _ => false
def emitted : Expansion Unit := fun _ => [
  (1, .fault .deadlineMissed), (2, .fault .assertion), (3, .fault .numericOverflow)]

example : checkRows [()] emitted (batch (nativeDispatch select) schedule drained) = true := by decide

example : checkRows [()] (fun _ => [(2, .fault .assertion), (3, .fault .numericOverflow)])
    (batch (nativeDispatch select) schedule drained) = false := by decide
example : checkRows [()] (fun _ => [(1, .fault .deadlineMissed), (2, .fault .assertion)])
    (batch (nativeDispatch select) schedule drained) = false := by decide

end AriaTimedJournalProofFixture
