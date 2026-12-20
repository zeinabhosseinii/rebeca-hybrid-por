import FaultAuditCertificate

namespace AriaFaultAuditCertificateFixture

open AriaCond AriaPorSafety AriaFinitePor AriaTimedJournalProof AriaFaultAuditCertificate

def noBinding : String → Option AriaResolvedSend.Binding := fun _ => none
def noLayout : SelectLayouts := fun _ _ => none

def lateSchedule (_ : Nat) : List (Candidate noBinding Nat) :=
  [⟨1, 2, 1, .terminal (.fault .assertion)⟩]

def lateDrained (_ : Nat) : Bool := false
def lateReference := batch (nativeDispatch noLayout) lateSchedule lateDrained

def delaySchedule (_ : Nat) : List (Candidate noBinding Nat) :=
  [⟨1, 1, 2147483647, .delay 1 2147483647 (fun _ => .terminal (.fault .assertion))⟩]

def delayDrained (_ : Nat) : Bool := false
def delayReference := batch (nativeDispatch noLayout) delaySchedule delayDrained

def waitingSchedule : Nat → List (Candidate noBinding Nat)
  | 0 =>
    [⟨1, -2, 2147483647, .delay (-2) 2147483647 fun now =>
      .delay (Int32.ofInt now) 2 fun _ => .terminal (.advance 1)⟩]
  | _ =>
    [⟨2, 2147483647, 2147483647, .waitingTime 2147483647 (-1)
      (fun _ => .terminal (.fault .assertion))⟩]

def waitingDrained (_ : Nat) : Bool := false
def waitingReference := batch (nativeDispatch noLayout) waitingSchedule waitingDrained

def startBody (target : Nat) : Handler noBinding Nat :=
  let success := .terminal (.advance target)
  let overflow := .arithmetic .add 2147483647 1 fun _ => success
  let branch := .choose overflow success
  .choose (.terminal (.fault .assertion)) (.choose branch branch)

def siblingsSchedule : Nat → List (Candidate noBinding Nat)
  | 0 => [⟨1, 0, 2147483647, startBody 1⟩, ⟨2, 0, 2147483647, .terminal (.advance 2)⟩]
  | 1 => [⟨2, 0, 2147483647, .terminal (.advance 3)⟩]
  | 2 => [⟨1, 0, 2147483647, startBody 3⟩]
  | _ => []

def siblingsDrained (state : Nat) : Bool := state == 3
def siblingsReference := batch (nativeDispatch noLayout) siblingsSchedule siblingsDrained

example :
    AriaFttsTimingCertificate.checkedTimes ⟨some 1, none⟩ 2147483646 2147483647 =
      some (2147483647, 2147483647) := by decide

example :
    AriaFttsTimingCertificate.checkedTimes ⟨some 1, none⟩ 2147483647 2147483647 =
      none := by decide

/-- Independently modeled: two commuting steps precede a faulting step. -/
def commuting : Expansion Nat
  | 0 => [(1, .advance 1), (2, .advance 2)]
  | 1 => [(2, .advance 3)]
  | 2 => [(1, .advance 3)]
  | _ => [(3, .fault .numericOverflow)]

def allStates : List Nat := [0, 1, 2, 3]
def complete : List Edge := edgesOf allStates commuting
def retained : List Edge := complete.filter (fun edge => edge.1 != live 0 || edge.2.1 == 1)

def rank (id : Nat) : Nat := if id == live 0 then 1 else 0

def choice (id : Nat) : Decision :=
  if id == live 0 then .reduced [1] [live 0, live 2] else .full

theorem valid :
    checkAudit allStates commuting complete retained rank (fun _ => 0) choice 1 = true := by decide

example :
    checkAudit allStates commuting complete
      (retained.filter (fun edge => edge.2.2 != fault .numericOverflow))
      rank (fun _ => 0) choice 1 = false := by decide

example :
    checkAudit allStates commuting
      (complete.filter (fun edge => edge.2.2 != fault .numericOverflow))
      retained rank (fun _ => 0) choice 1 = false := by decide

example (bad : Nat → Prop) :
    (∃ t, Path (Erase (step complete)) (live 0) t ∧ bad (view (fun _ => 0) t)) ↔
    ∃ t, Path (Erase (step retained)) (live 0) t ∧ bad (view (fun _ => 0) t) :=
  (accepted_audit_preserves_observations valid 0 bad).2

end AriaFaultAuditCertificateFixture
