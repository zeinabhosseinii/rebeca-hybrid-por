import JournalFaultAwareAudit
import JournalArrayArgument
import JournalScalarGuards

namespace AriaJournalFaultAwareAuditFixture

open AriaCond AriaPorSafety AriaTimedJournalProof AriaFinitePor AriaFaultAuditCertificate
open AriaVerifiedJournalResult AriaOnlineCommitCertificate
open AriaJournalOrderedEvaluation AriaJournalArrayArgument AriaScalarSnapshot

def disjointReference : Expansion Nat
  | 0 => [(1, .advance 1), (2, .fault .assertion)]
  | 1 => [(2, .fault .assertion)]
  | _ => []

def disjointStates : List Nat := [0, 1]

def disjointProposal (edges : List Edge) (commits : List Row) : Proposal where
  edges := edges
  commits := commits
  seen := [live 0, live 1, fault .assertion]
  decision s := if s = live 0 then .reduced [1] [live 0, fault .assertion] else .full
  rank s := if s = live 0 then 1 else 0
  ceiling := 1

def full : List Edge := edgesOf disjointStates disjointReference
def reduced : List Edge := [(live 0, 1, live 1), (live 1, 2, fault .assertion)]
def commits : List Row := [⟨live 0, [1], [live 1]⟩]
def proposal := disjointProposal reduced commits
def observe (_ : Nat) : Nat := 0

def publish (p : Proposal) :=
  AriaJournalFaultAwareAudit.publish 0 disjointStates disjointReference full observe p

example : AriaVerifiedJournalResult.checkProposal 0 disjointStates disjointReference
    full observe proposal = false := by decide

example : publish proposal = some ⟨reduced, commits⟩ := by decide

def changedFault : Expansion Nat
  | 1 => [(2, .fault .numericOverflow)]
  | s => disjointReference s

def changedProposal : Proposal :=
  { disjointProposal [(live 0, 1, live 1), (live 1, 2, fault .numericOverflow)] commits with
    seen := [live 0, live 1, fault .assertion, fault .numericOverflow] }

-- The two executions do not commute if moving the selected action changes the fault.
example : AriaJournalFaultAwareAudit.checkFaultPolicy 0 disjointStates changedFault
    (edgesOf disjointStates changedFault) changedProposal.edges changedProposal.rank
    observe changedProposal.atVisited 1 = false := by decide

example : AriaJournalFaultAwareAudit.publish 0 disjointStates changedFault
    (edgesOf disjointStates changedFault) observe changedProposal =
      some ⟨edgesOf disjointStates changedFault, []⟩ := by decide

example : AriaJournalFaultAwareAudit.publish 0 disjointStates disjointReference full id proposal =
    some ⟨full, []⟩ := by decide

example : publish { proposal with commits := [] } = some ⟨full, []⟩ := by decide

example : AriaJournalFaultAwareAudit.publish 0 disjointStates disjointReference full.dropLast
    observe proposal = none := by decide

def arrayStates : List Nat := [0, 1, 2]

open AriaJournalScalarGuards

def arraySnapshot : List Nat :=
  match updateIndexed native .add [7, 0] (.ok 1) with
  | .ok array => wordBytes (payload 8 (array.map Int32.toInt))
  | .error _ => []

private def arrayLookup : String → Option AriaResolvedSend.Binding := fun _ => none
def arrayLayout : SelectLayouts := fun _ _ => none

private def literal (value : Int32) : Scalar Nat := .read fun _ => .ok value
private def eqWord (l r : Scalar Nat) : Guard Nat := .compare (· == ·) l r

private def storedSnapshot : List Int32 :=
  (readInts 2 (arraySnapshot.map Int.ofNat)).map Int32.ofInt

private def readPayload (index : Scalar Nat) : Scalar Nat :=
  .index (fun _ => .ok storedSnapshot) index

private def verifySnapshot : Guard Nat :=
  .and (.not (.index (fun _ => .ok (cppDefaultArray false 2)) (literal 0)))
    (.and (eqWord (.index (fun _ => .ok (cppDefaultArray 0 2)) (literal 1)) (literal 0))
      (.and (.index (fun _ => .ok ((cppDefaultArray false 2).set 1 true))
          (readPayload (literal 1)))
        (.and (eqWord (.negate (readPayload (readPayload (literal 1)))) (literal (-1)))
          (eqWord (readPayload (literal 0)) (literal 7)))))

def arraySchedule : Nat → List (Entry arrayLookup)
  | 0 => [⟨1, 1, .primitive fun _ => .terminal (.advance 1)⟩]
  | 1 => [⟨2, 2, .branch verifySnapshot
    (.primitive fun _ => .terminal (.advance 2))
    (.primitive fun _ => .terminal (.fault .assertion))⟩]
  | _ => []

def arrayDrained (s : Nat) : Bool := s == 2

def arrayReference : Expansion Nat :=
  AriaJournalHandlerControl.expand referenceBody (lowerSchedule reference arraySchedule) arrayDrained

def arrayModeledNative : Expansion Nat :=
  AriaJournalHandlerControl.expand (nativeBody arrayLayout) (lowerSchedule native arraySchedule)
    arrayDrained

example : assign ([7, 1] : List Int) (.ok 1) (.ok 2) = .ok [7, 2] := rfl
example : checkedRead (readInts 2 (arraySnapshot.map Int.ofNat)) (.ok 1) = .ok 1 := rfl
example : checkedRead (readInts 2 (arraySnapshot.map Int.ofNat)) (.ok 2) =
    .error .arrayBounds := rfl

end AriaJournalFaultAwareAuditFixture
