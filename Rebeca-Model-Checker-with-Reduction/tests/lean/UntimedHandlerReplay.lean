import UntimedNativeBridge
import LocalSviStorage

namespace AriaUntimedReplay

open AriaUntimed AriaUntimedNative

/-- An execution tree has one node for each choice encountered in the
    current branch. Branch-sensitive sites need not occur in siblings. -/
inductive Tree (α : Type) where
  | leaf (value : α)
  | choices (branches : List (Tree α))

inductive Reaches : Tree α → α → Prop where
  | leaf : Reaches (.leaf value) value
  | choose : branch ∈ branches → Reaches branch value → Reaches (.choices branches) value

structure Position where
  used : Bool
  index : Nat
  width : Nat

/-- The Java tail is emitted in reverse order. An inactive position
    is skipped, an exhausted position is cleared, and the first
    position that can advance returns immediately. -/
def carry : List Position → List Position × Bool
  | [] => ([], false)
  | position :: rest =>
    if position.used && decide (position.index + 1 < position.width) then
      ({position with index := position.index + 1} :: rest, true)
    else
      let (updated, more) := carry rest
      ((if position.used then {position with index := 0} else position) :: updated, more)

theorem carry_deeper_before_parent (deeper enclosing : List Position) :
    carry (deeper ++ enclosing) =
      let (visited, more) := carry deeper
      if more then (visited ++ enclosing, true)
      else (visited ++ (carry enclosing).1, (carry enclosing).2) := by
  induction deeper with
  | nil => simp [carry]
  | cons position rest ih =>
    cases active : position.used <;>
      by_cases advance : position.index + 1 < position.width <;>
        cases returned : carry rest with
        | mk updated more =>
          cases more <;> simp [carry, active, advance, ih, returned]

/-- The modeled scheduler replays a branch to completion before its
    enclosing cursor advances. Inactive sites have no node in that run. -/
def replay : Tree α → List α
  | .leaf value => [value]
  | .choices branches =>
    (cursorPositions branches.length 0 branches.length).flatMap fun index =>
      if h : index < branches.length then replay branches[index] else []
termination_by tree => sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem (List.getElem_mem h)
  simp_wf
  omega

theorem replay_exact (tree : Tree α) (value : α) : value ∈ replay tree ↔ Reaches tree value := by
  have check (fuel : Nat) : ∀ plan : Tree α, sizeOf plan = fuel →
      ∀ result, result ∈ replay plan ↔ Reaches plan result := by
    induction fuel using Nat.strongRecOn with
    | ind size ih =>
      intro plan sized result
      cases plan with
      | leaf output =>
        constructor
        · intro found
          have eq : result = output := by simpa [replay] using found
          subst result
          exact .leaf
        · intro legal
          cases legal
          simp [replay]
      | choices branches =>
        have bound {branch : Tree α} (member : branch ∈ branches) : sizeOf branch < size := by
          have smaller := List.sizeOf_lt_of_mem member
          rw [← sized, Tree.choices.sizeOf_spec]
          omega
        constructor
        · intro seen
          rw [replay] at seen
          obtain ⟨index, _, returned⟩ := List.mem_flatMap.mp seen
          by_cases inside : index < branches.length
          · have member : branches[index] ∈ branches := List.getElem_mem inside
            exact .choose member ((ih _ (bound member) _ rfl result).mp
              (by simpa only [inside, dif_pos] using returned))
          · simp [inside] at returned
        · intro legal
          cases legal with
          | choose member reached =>
            obtain ⟨index, inside, exactBranch⟩ := List.getElem_of_mem member
            have atIndex : Reaches branches[index] result := by simpa only [exactBranch] using reached
            rw [replay]
            apply List.mem_flatMap.mpr
            refine ⟨index, ?_, ?_⟩
            · rw [cursor_positions_exact _ _ _ (by simp)]
              simpa using List.mem_range.mpr inside
            · simp only [inside, dif_pos]
              exact (ih _ (bound (List.getElem_mem inside)) _ rfl result).mpr atIndex
  exact check _ tree rfl value

/-- Graft the continuation only at a completed leaf. This lets a later
    choice, including the existence of that site, depend on the result
    of an earlier choice. -/
def Tree.bind (tree : Tree α) (next : α → Tree β) : Tree β :=
  match tree with
  | .leaf value => next value
  | .choices branches => .choices (branches.attach.map (fun t => t.val.bind next))
termination_by sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem t.property
  simp_wf
  omega

theorem reaches_bind (tree : Tree α) (next : α → Tree β) (result : β) :
    Reaches (tree.bind next) result ↔ ∃ value, Reaches tree value ∧ Reaches (next value) result := by
  have check (fuel : Nat) : ∀ plan : Tree α, sizeOf plan = fuel →
      (Reaches (plan.bind next) result ↔ ∃ value, Reaches plan value ∧ Reaches (next value) result) := by
    induction fuel using Nat.strongRecOn with
    | ind size ih =>
      intro plan sized
      cases plan with
      | leaf value =>
        constructor
        · intro reached
          exact ⟨value, .leaf, by simpa [Tree.bind] using reached⟩
        · rintro ⟨_, source, target⟩
          cases source
          simpa [Tree.bind] using target
      | choices branches =>
        have bound {branch : Tree α} (member : branch ∈ branches) : sizeOf branch < size := by
          have smaller := List.sizeOf_lt_of_mem member
          rw [← sized, Tree.choices.sizeOf_spec]
          omega
        constructor
        · intro observed
          rw [Tree.bind] at observed
          cases observed with
          | choose member reached =>
            obtain ⟨sub, _, rfl⟩ := List.mem_map.mp member
            obtain ⟨value, atSub, runNext⟩ := (ih _ (bound sub.property) _ rfl).mp reached
            exact ⟨value, .choose sub.property atSub, runNext⟩
        · rintro ⟨value, reached, runNext⟩
          cases reached with
          | choose member childReached =>
            rw [Tree.bind]
            exact .choose (List.mem_map.mpr ⟨⟨_, member⟩, by simp, rfl⟩)
              ((ih _ (bound member) _ rfl).mpr ⟨value, childReached, runNext⟩)
  exact check _ tree rfl

variable {n : Nat} {M P Store : Type}

def resume (out : Result n M P Store)
    (next : Configuration n M P Store → Tree (Result n M P Store)) :
    Tree (Result n M P Store) :=
  match out with
  | .normal state => next state
  | .fault error => .leaf (.fault error)

def compile (model : Model n M P Store) (actor : Actor n) :
    Command n M P Store → Configuration n M P Store → Tree (Result n M P Store)
  | .skip, s => .leaf (.normal s)
  | .update f, s => .leaf (.normal {s with store := f s.store})
  | .send receiver frame, s => .leaf (primitiveSend model s receiver (frame s))
  | .assert test, s => .leaf (primitiveAssert actor s (test s))
  | .seq first next, s =>
    (compile model actor first s).bind (fun out => resume out (compile model actor next))
  | .branch test yes no, s =>
    if test s then compile model actor yes s else compile model actor no s
  | .choose left right, s => .choices [compile model actor left s, compile model actor right s]

theorem compiled_handler_exact (model : Model n M P Store) (actor : Actor n)
    (cmd : Command n M P Store) (s : Configuration n M P Store) (out : Result n M P Store) :
    Reaches (compile model actor cmd s) out ↔ Executes model actor cmd s out := by
  induction cmd generalizing s out with
  | skip =>
    constructor <;> intro legal
    · cases legal
      exact .skip
    · cases legal
      exact .leaf
  | update f =>
    constructor <;> intro legal
    · cases legal
      exact .update
    · cases legal
      exact .leaf
  | send receiver frame =>
    constructor <;> intro legal
    · cases legal
      exact .send
    · cases legal
      exact .leaf
  | assert test =>
    constructor <;> intro legal
    · cases legal
      exact .assert
    · cases legal
      exact .leaf
  | seq first next ihFirst ihNext =>
    rw [compile, reaches_bind]
    constructor
    · rintro ⟨outcome, before, after⟩
      have ran := (ihFirst s outcome).mp before
      cases outcome with
      | normal mid => exact .seq ran ((ihNext mid out).mp after)
      | fault error =>
        cases after
        exact .seqFault ran
    · intro legal
      cases legal with
      | seq before after =>
        exact ⟨_, (ihFirst _ _).mpr before, (ihNext _ _).mpr after⟩
      | seqFault before => exact ⟨_, (ihFirst _ _).mpr before, .leaf⟩
  | branch test yes no ihYes ihNo =>
    cases h : test s with
    | true =>
      simp only [compile, h, if_true, ihYes]
      constructor
      · exact Executes.yes h
      · intro legal
        cases legal with
        | yes _ ran => exact ran
        | no impossible _ => simp [h] at impossible
    | false =>
      simp only [compile, h, Bool.false_eq_true, if_false, ihNo]
      constructor
      · exact Executes.no h
      · intro legal
        cases legal with
        | no _ ran => exact ran
        | yes impossible _ => simp [h] at impossible
  | choose left right ihLeft ihRight =>
    constructor
    · intro observed
      cases observed with
      | choose member ran =>
        rcases List.mem_cons.mp member with rfl | rest
        · exact .left ((ihLeft _ _).mp ran)
        · have eq := List.mem_singleton.mp rest
          subst eq
          exact .right ((ihRight _ _).mp ran)
    · intro legal
      cases legal with
      | left ran => exact .choose (by simp) ((ihLeft _ _).mpr ran)
      | right ran => exact .choose (by simp) ((ihRight _ _).mpr ran)

theorem replay_handler_exact (model : Model n M P Store) (actor : Actor n)
    (cmd : Command n M P Store) (s : Configuration n M P Store) (out : Result n M P Store) :
    out ∈ replay (compile model actor cmd s) ↔ Executes model actor cmd s out :=
  (replay_exact _ _).trans (compiled_handler_exact model actor cmd s out)

/-- A saved source can be reused for each branch, provided the native
    serializer restores that source. This does not assume that a previous
    branch returned to the source on its own. -/
theorem restored_replay_exact (model : Model n M P Store) (actor : Actor n)
    (cmd : Command n M P Store) (s : Configuration n M P Store)
    (save : Configuration n M P Store → Bytes) (restore : Bytes → Configuration n M P Store)
    (roundtrip : restore (save s) = s) (out : Result n M P Store) :
    out ∈ replay (compile model actor cmd (restore (save s))) ↔ Executes model actor cmd s out := by
  rw [roundtrip]
  exact replay_handler_exact model actor cmd s out

/-- The proved fixed-width storage layout can supply the round trip of
    a replay snapshot, independently of the semantics of its decoder. -/
theorem restored_words_replay_exact (model : Model n M P Store) (actor : Actor n)
    (cmd : Command n M P Store) (words : AriaLocalSviStorage.Words) (slots width : Nat)
    (messages : words.messages.length = slots) (senders : words.senders.length = slots)
    (payloads : words.payloads.length = slots)
    (fixed : ∀ row ∈ words.payloads, row.length = width)
    (decode : AriaLocalSviStorage.Words → Configuration n M P Store) (out : Result n M P Store) :
    out ∈ replay (compile model actor cmd
      (decode (AriaLocalSviStorage.restore slots width (AriaLocalSviStorage.pack words)))) ↔
      Executes model actor cmd (decode words) out := by
  rw [AriaLocalSviStorage.stored_words_roundtrip words slots width messages senders payloads fixed]
  exact replay_handler_exact model actor cmd _ out

def replayDispatch (model : Model n M P Store) (s : Configuration n M P Store)
    (slot : Slot n) : List (Result n M P Store) :=
  match (s.queue slot.1)[slot.2]? with
  | none => []
  | some frame =>
    (replay (compile model slot.1 (model.handler slot.1 frame) (promoteFrame s slot frame))).map
      (finish slot.1)

theorem replay_dispatch_coverage (model : Model n M P Store) (s : Configuration n M P Store)
    (slot : Slot n) (result : Result n M P Store) :
    result ∈ replayDispatch model s slot ↔ result ∈ dispatch model s slot := by
  cases selected : (s.queue slot.1)[slot.2]? with
  | none => simp [replayDispatch, dispatch, selected]
  | some frame =>
    simp only [replayDispatch, dispatch, selected, List.mem_map, replay_handler_exact]
    exact exists_congr fun out => and_congr_left fun _ => ⟨run_complete, run_sound⟩

theorem replay_expansion_exact (model : Model n M P Store) (s : Configuration n M P Store)
    (top : Nat) (bounded : ∀ a, model.actorPriority a ≤ top)
    (fits : ∀ a, (s.queue a).length ≤ model.capacity a)
    (slot : Slot n) (out : Result n M P Store) :
    (slot, out) ∈ nativeExpansion model s top (replayDispatch model s) ↔ legalStep model s slot out :=
  native_expansion_exact model s top bounded fits _ (replay_dispatch_coverage model s) slot out

#print axioms carry_deeper_before_parent
#print axioms replay_exact
#print axioms compiled_handler_exact
#print axioms restored_replay_exact
#print axioms restored_words_replay_exact
#print axioms replay_expansion_exact

end AriaUntimedReplay
