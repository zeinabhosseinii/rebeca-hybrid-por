import VerifiedJournalResult
import NativeMessageIds

namespace AriaJournalSelfSend

open AriaTimedJournalProof

/-- The receiving instance and local message ID are separate coordinates
    throughout dispatch and conservative dependency analysis. -/
structure ActionKey where
  actor : Nat
  message : Nat
  deriving DecidableEq

theorem same_action_iff (actor message otherActor otherMessage : Nat) :
    ActionKey.mk actor message = ActionKey.mk otherActor otherMessage ↔
      actor = otherActor ∧ message = otherMessage := by
  simp

open AriaLocalSviStorage AriaNativeRuntimeInvariants AriaNativeRuntimeRefinement AriaNativeMessageIds in
/-- Snapshot restoration and slot promotion supply the same local message
    ID used in the analysis key. The scheduler supplies the actor index. -/
theorem restored_action_key
    {order : List Nat → List Nat} {before after : Table}
    {w : Words} {slots width index slot actor message : Nat}
    (layout : WellPacked w slots width)
    (fits : ∀ id ∈ w.messages, id < 4294967296)
    (senderFits : ∀ id ∈ w.senders, id < 4294967296)
    (interned : probe before (widePack w) (order (widePack w)) = some index)
    (later : InternRun order (writeBytes before (widePack w) index) after)
    (selected : w.messages[slot]? = some message) :
    ((AriaScalarSnapshot.promote slot
      (wideRestore slots width ((after index).getD [])).messages).head?).map (ActionKey.mk actor) =
      some ⟨actor, message⟩ := by
  rw [restored_dispatch_id layout fits senderFits interned later selected]
  rfl

/-- Leaf evaluation and guard evaluation come from the typed handler
    semantics. Only the receiver spelling is rewritten here. -/
inductive Body (Args Leaf Guard : Type) where
  | leaf (statement : Leaf)
  | send (receiver : Option Nat) (message : Nat) (args : Args)
  | seq (first second : Body Args Leaf Guard)
  | branch (test : Guard) (yes no : Body Args Leaf Guard)
  | loop (test : Guard) (body : Body Args Leaf Guard)

def normalize (actor : Nat) : Body Args Leaf Guard → Body Args Leaf Guard
  | .leaf statement => .leaf statement
  | .send receiver message args => .send (some (receiver.getD actor)) message args
  | .seq first second => .seq (normalize actor first) (normalize actor second)
  | .branch test yes no => .branch test (normalize actor yes) (normalize actor no)
  | .loop test body => .loop test (normalize actor body)

def actions (actor : Nat) : Body Args Leaf Guard → List ActionKey
  | .leaf _ => []
  | .send receiver message _ => [⟨receiver.getD actor, message⟩]
  | .seq first second => actions actor first ++ actions actor second
  | .branch _ yes no => actions actor yes ++ actions actor no
  | .loop _ body => actions actor body

theorem normalization_preserves_actions (actor : Nat) (body : Body Args Leaf Guard) :
    actions actor (normalize actor body) = actions actor body := by
  induction body <;> simp_all [normalize, actions]

structure Semantics (Args Leaf Guard State : Type) where
  leaf : Leaf → State → List (Outcome State)
  send : ActionKey → Args → State → List (Outcome State)
  guard : Guard → State → Except Failure Bool

def continueWith (next : State → List (Outcome State)) : Outcome State → List (Outcome State)
  | .advance state => next state
  | .fault reason => [.fault reason]

/-- Fuel bounds the depth of a finite execution, including loop unfolding.
    Reaching the bound contributes no successful or fault outcome. -/
def execute (semantics : Semantics Args Leaf Guard State) (actor : Nat) :
    Nat → Body Args Leaf Guard → State → List (Outcome State)
  | 0, _, _ => []
  | _ + 1, .leaf statement, state => semantics.leaf statement state
  | _ + 1, .send receiver message args, state =>
    semantics.send ⟨receiver.getD actor, message⟩ args state
  | fuel + 1, .seq first second, state =>
    (execute semantics actor fuel first state).flatMap
      (continueWith (execute semantics actor fuel second))
  | fuel + 1, .branch test yes no, state =>
    match semantics.guard test state with
    | .error reason => [.fault reason]
    | .ok active => execute semantics actor fuel (if active then yes else no) state
  | fuel + 1, .loop test body, state =>
    match semantics.guard test state with
    | .error reason => [.fault reason]
    | .ok false => [.advance state]
    | .ok true => (execute semantics actor fuel body state).flatMap
      (continueWith (execute semantics actor fuel (.loop test body)))

theorem normalization_preserves_execution (semantics : Semantics Args Leaf Guard State)
    (actor fuel : Nat) (body : Body Args Leaf Guard) (state : State) :
    execute semantics actor fuel (normalize actor body) state =
      execute semantics actor fuel body state := by
  induction fuel generalizing body state with
  | zero => rfl
  | succ fuel ih =>
    cases body with
    | leaf => rfl
    | send => rfl
    | seq first second =>
      simp only [normalize, execute, ih first state]
      rw [show execute semantics actor fuel (normalize actor second) =
        execute semantics actor fuel second from funext (ih second)]
    | branch test yes no =>
      simp only [normalize, execute]
      cases guardResult : semantics.guard test state with
      | error => rfl
      | ok active => cases active <;> simp [guardResult, ih]
    | loop test body =>
      simp only [normalize, execute]
      cases guardResult : semantics.guard test state with
      | error => rfl
      | ok active =>
        cases active with
        | false => rfl
        | true =>
          simp only [ih body state]
          have loopExit := funext (ih (.loop test body))
          rw [normalize] at loopExit
          rw [loopExit]

/-- For any finite semantic derivation, normalization preserves both
    genuine transitions and fault outcomes. -/
theorem finite_outcome_exact (semantics : Semantics Args Leaf Guard State)
    (actor : Nat) (body : Body Args Leaf Guard) (state : State) (outcome : Outcome State) :
    (∃ fuel, outcome ∈ execute semantics actor fuel (normalize actor body) state) ↔
      ∃ fuel, outcome ∈ execute semantics actor fuel body state := by
  simp only [normalization_preserves_execution]

structure Attempt (Args Leaf Guard : Type) where
  label : Nat
  actor : Nat
  fuel : Nat
  body : Body Args Leaf Guard

def expansion (semantics : Semantics Args Leaf Guard Nat)
    (schedule : Nat → List (Attempt Args Leaf Guard)) (drained : Nat → Bool)
    (rewrite : Bool) : Expansion Nat :=
  fun state => if drained state then [(0, .fault .deadlock)] else
    (schedule state).flatMap fun entry =>
      (execute semantics entry.actor entry.fuel
        (if rewrite then normalize entry.actor entry.body else entry.body) state).map (entry.label, ·)

theorem normalized_expansion_exact (semantics : Semantics Args Leaf Guard Nat)
    (schedule : Nat → List (Attempt Args Leaf Guard)) (drained : Nat → Bool) :
    expansion semantics schedule drained true = expansion semantics schedule drained false := by
  funext state
  simp only [expansion, Bool.true_eq, if_true, Bool.false_eq_true, if_false,
    normalization_preserves_execution]

theorem publication_keeps_original_identity (semantics : Semantics Args Leaf Guard Nat)
    (schedule : Nat → List (Attempt Args Leaf Guard)) (drained : Nat → Bool)
    (initial : Nat) (states : List Nat) (full : List AriaFinitePor.Edge)
    (observe : Nat → Nat) (proposal : AriaVerifiedJournalResult.Proposal) :
    AriaVerifiedJournalResult.publishWithTranscript initial states
        (expansion semantics schedule drained true) full observe proposal =
      AriaVerifiedJournalResult.publishWithTranscript initial states
        (expansion semantics schedule drained false) full observe proposal := by
  rw [normalized_expansion_exact]

/-- The checked publication theorem can be stated against the original
    receiver spelling. The supplied leaf/guard semantics and schedules
    remain explicit inputs to the audit. -/
theorem published_faults_for_original_sends (semantics : Semantics Args Leaf Guard Nat)
    (schedule : Nat → List (Attempt Args Leaf Guard)) (drained : Nat → Bool)
    (accepted : AriaVerifiedJournalResult.publishWithTranscript initial states
      (expansion semantics schedule drained true) full observe proposal = some publication)
    (reason : Failure) :
    AriaCond.Path (AriaPorSafety.Erase (graph (expansion semantics schedule drained false)))
        (.live initial) (.observed reason) ↔
      AriaCond.Path (AriaPorSafety.Erase (AriaFinitePor.step publication.edges))
        (AriaFaultAuditCertificate.live initial) (AriaFaultAuditCertificate.fault reason) := by
  rw [normalized_expansion_exact] at accepted
  exact (AriaVerifiedJournalResult.publication_faults_and_decisions accepted).1 reason

#print axioms same_action_iff
#print axioms restored_action_key
#print axioms normalization_preserves_actions
#print axioms finite_outcome_exact
#print axioms publication_keeps_original_identity
#print axioms published_faults_for_original_sends

end AriaJournalSelfSend
