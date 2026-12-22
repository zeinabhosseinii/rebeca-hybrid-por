import JournalHandlerControl

namespace AriaJournalHandlerControlFixture

open AriaJournalHandlerControl AriaTimedJournalProof

def noBinding : String → Option AriaResolvedSend.Binding := fun _ => none
def noLayout : SelectLayouts := fun _ _ => none

/-- Represent the two loop locals by 3 * iteration + accumulated choices. -/
def branchInLoop : Body noBinding Nat :=
  .primitive fun state => .choose (.terminal (.advance (state + 3)))
    (.terminal (.advance (state + 4)))

def controlBody : Body noBinding Nat :=
  .seq (.loop (fun state => .ok (state < 6)) branchInLoop)
    (.branch (fun state => .ok (state % 3 == 0)) (.primitive fun _ => .terminal (.fault .assertion))
      (.branch (fun state => .ok (state % 3 == 2))
        (.primitive fun _ => .arithmetic .add 2147483647 1 fun _ => .terminal (.advance 1))
        (.primitive fun _ => .terminal (.advance 1))))

def controlSchedule (state : Nat) : List (Scheduled noBinding) :=
  if state == 0 then [⟨1, 5, controlBody⟩] else []

def controlDrained (state : Nat) : Bool := state == 1

def controlNative := expand (nativeBody noLayout) controlSchedule controlDrained

example : controlNative 0 =
    [(1, .fault .assertion), (1, .advance 1), (1, .advance 1), (1, .fault .numericOverflow)] := by
  decide

end AriaJournalHandlerControlFixture
