import JournalFaultAwareAudit
import JournalArrayArgument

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

def arrayReference : Expansion Nat
  | 0 => [(1, .advance 1)]
  | 1 => [(2, .advance 2)]
  | 2 => [(0, .fault .deadlock)]
  | _ => []

def arraySnapshot : List Nat :=
  match assign ([7, 9] : List Int) (.ok 1) (.ok 1) with
  | .ok array => wordBytes (payload 8 array)
  | .error _ => []

example : assign ([7, 1] : List Int) (.ok 1) (.ok 2) = .ok [7, 2] := rfl
example : checkedRead (readInts 2 (arraySnapshot.map Int.ofNat)) (.ok 1) = .ok 1 := rfl
example : checkedRead (readInts 2 (arraySnapshot.map Int.ofNat)) (.ok 2) =
    .error .arrayBounds := rfl

end AriaJournalFaultAwareAuditFixture
