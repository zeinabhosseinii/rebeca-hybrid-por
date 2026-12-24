import JournalScalarGuards

namespace AriaJournalScalarGuardsFixture

open AriaJournalScalarGuards AriaTimedJournalProof

def noBinding : String → Option AriaResolvedSend.Binding := fun _ => none
def noLayout : SelectLayouts := fun _ _ => none

def raw : Scalar Nat := .read fun code => .ok
  (if code == 0 then 128 else if code == 1 then -129 else 32768)

def constant (value : Int32) : Scalar Nat := .read fun _ => .ok value

def equal (l r : Scalar Nat) : Guard Nat := .compare (· == ·) l r

def success : Code noBinding Nat := .primitive fun _ => .terminal (.advance 1)
def failure : Code noBinding Nat := .primitive fun _ => .terminal (.fault .assertion)

def control : Code noBinding Nat :=
  .seq (.primitive fun _ =>
    .choose (.terminal (.advance 0)) (.choose (.terminal (.advance 1)) (.terminal (.advance 2))))
  (.branch (equal raw (constant 128))
    (.branch (equal (.toByte raw) (constant (-128))) success failure)
    (.branch (equal raw (constant (-129)))
      (.branch (.not (.and (equal (.toByte raw) (constant 127))
        (equal (.binary .divide (constant 1) (constant 0)) (constant 0)))) success failure)
      (.branch (.not (equal (.toShort raw) (constant (-32768)))) success failure)))

def schedule (source : Nat) : List (Entry noBinding) :=
  if source == 0 then [⟨1, 6, control⟩] else []

def drained (source : Nat) : Bool := source == 1

def castGuardNative := AriaJournalHandlerControl.expand (nativeBody noLayout)
  (lowerSchedule native schedule) drained

example : castGuardNative 0 =
    [(1, .advance 1), (1, .fault .zeroDivisor), (1, .fault .assertion)] := by decide

def nestedIndex : Scalar Nat := .index (fun _ => .ok [7, 1])
  (.index (fun _ => .ok [0, 1]) (constant 1))

def indexedGuard : Guard Nat :=
  .and (.index (fun _ => .ok [false, true]) nestedIndex)
    (equal (.negate nestedIndex) (constant (-1)))

example : guard native 0 indexedGuard = .ok true := rfl

example :
    guard native 0 (.index (fun _ => .ok [true]) (.negate nestedIndex)) =
      .error .arrayBounds := rfl

example :
    guard native 0 (.and (.index (fun _ => .ok [false]) (constant 0))
      (equal (.negate (constant (-2147483648))) (constant 0))) = .ok false := rfl

end AriaJournalScalarGuardsFixture
