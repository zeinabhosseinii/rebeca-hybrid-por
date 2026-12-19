import JournalProofChain

namespace AriaJournalProofChainFixture

open AriaUntimed AriaCond AriaPorSafety AriaPorActionSets AriaJournalProofChain

abbrev Config := Configuration 1 Unit Unit Unit
abbrev JNode := Node 1 Unit Unit Unit
abbrev JAction := Action 1

def frame : Frame 1 Unit Unit := ⟨0, (), ()⟩
def empty : Config := ⟨(), fun _ => []⟩
def pending : Config := ⟨(), fun _ => [frame]⟩

def toyModel (command : Command 1 Unit Unit Unit) : Model 1 Unit Unit Unit where
  capacity _ := 1
  actorPriority _ := 0
  messagePriority _ _ := 0
  insert _ queue message := queue ++ [message]
  handler _ _ := command

private theorem slotReady (command : Command 1 Unit Unit Unit) :
    ready (toyModel command) pending (0, 0) := by
  simp [ready, actorReady, equalPriorityPrefix, pending, toyModel]

private theorem assertionObserved :
    Observed (toyModel (.assert fun _ => false)) pending (.dispatch (.assertion 0)) := by
  refine ⟨pending, (0, 0), .refl _, slotReady _, frame, .fault (.assertion 0), rfl, ?_, rfl⟩
  exact Executes.assert

private theorem overflowObserved :
    Observed (toyModel (.send 0 fun _ => frame)) pending (.dispatch (.overflow 0)) := by
  refine ⟨pending, (0, 0), .refl _, slotReady _, frame, .fault (.overflow 0), rfl, ?_, rfl⟩
  exact Executes.send

private theorem deadlockObserved :
    Observed (toyModel .skip) empty .deadlock :=
  ⟨empty, .refl _, fun _ => rfl⟩

private def allPolicy (full : Transition JNode JAction) (category : Observation 1 → Prop) :
    SetPolicy full full (bad category) where
  legal := id
  rank _ := 0
  ceiling := 0
  rank_le _ := Nat.le_refl _
  choose _ := Or.inl (fun _ _ legal => legal)

private theorem preserved (model : Model 1 Unit Unit Unit) (start : Config)
    (error : Observation 1) (found : Observed model start error) :
    ∃ target,
      Path (Erase (batchGraph (expand model))) (.live start) target ∧
        bad (· = error) target :=
  (reduced_observations_exact
    (fun s _ => full_expand_exact model s)
    (allPolicy (batchGraph (expand model)) (· = error))).mp ⟨error, found, rfl⟩

example := preserved _ _ _ assertionObserved
example := preserved _ _ _ overflowObserved
example := preserved _ _ _ deadlockObserved

/-- A worklist containing only the initial drained state is not closed:
    it omitted the explicit deadlock observation. -/
example : ¬ (∀ {s a t}, s = (Vertex.live empty : JNode) →
    batchGraph (expand (toyModel .skip)) s a t → t = .live empty) := by
  intro closed
  have wrong := closed (s := .live empty) (a := .quiescence) (t := .observed .deadlock) rfl
    (show EmptyQueues empty from fun _ => rfl)
  cases wrong

open AriaFinitePor

private def deadlockOnly : Observation 1 → Prop
  | .deadlock => True
  | .dispatch _ => False

private def nodeId : JNode → Nat
  | .live _ => 0
  | .observed .deadlock => 1
  | .observed (.dispatch _) => 2

private def deadlockEdges : List Edge := [(0, 0, 1)]

private theorem empty_no_dispatch (slot : Slot 1) (out : Result 1 Unit Unit Unit) :
    ¬ legalStep (toyModel .skip) empty slot out := by
  intro legal
  simpa [ready, actorReady, empty] using legal.1

private theorem empty_path {s : Config} (path : Path (normalEdge (toyModel .skip)) empty s) :
    s = empty := by
  cases path with
  | refl => rfl
  | cons edge _ =>
    obtain ⟨slot, legal⟩ := edge
    exact (empty_no_dispatch slot _ legal).elim

private def deadlockImage :
    GraphImage (toyModel .skip) empty (expand (toyModel .skip)) deadlockEdges id
      deadlockOnly (· = 1) where
  encode := nodeId
  includes := by
    intro source action target reachable edge
    cases source with
    | observed _ => cases action <;> cases target <;> contradiction
    | live state =>
      have dr : state = empty := empty_path reachable
      subst state
      cases action with
      | dispatch slot =>
        cases target with
        | live next =>
          exact (empty_no_dispatch slot (.normal next) ((full_expand_exact _ _ _ _).mp edge)).elim
        | observed error =>
          cases error with
          | dispatch fault =>
            exact (empty_no_dispatch slot (.fault fault) ((full_expand_exact _ _ _ _).mp edge)).elim
          | deadlock => contradiction
      | quiescence =>
        cases target with
        | live _ => contradiction
        | observed error =>
          cases error with
          | dispatch _ => contradiction
          | deadlock => exact ⟨0, by simp [step, nodeId, deadlockEdges]⟩
  reflects := by
    intro source label target reachable edge
    have ids : nodeId source = 0 ∧ label = 0 ∧ target = 1 := by simpa [step, deadlockEdges] using edge
    cases source with
    | live state =>
      have dr : state = empty := empty_path reachable
      subst state
      exact ⟨.quiescence, .observed .deadlock, (show EmptyQueues empty from fun _ => rfl), ids.2.2.symm⟩
    | observed error => cases error <;> simp [nodeId] at ids
  agrees := by
    intro state _
    cases state with
    | live _ => simp [nodeId, bad]
    | observed error => cases error <;> simp [nodeId, bad, deadlockOnly]

example : ∃ t, Path (Erase (step deadlockEdges)) 0 t ∧ t = 1 := by
  have targets : ∀ s a t, step deadlockEdges s a t → t ∈ [0, 1] := by
    intro s a t membership
    have key : s = 0 ∧ a = 0 ∧ t = 1 := by simpa [step, deadlockEdges] using membership
    simp [key.2.2]
  have semantics := finite_certificate_observations_exact
    (fun s _ => full_expand_exact (toyModel .skip) s)
    deadlockImage
    (show check [0, 1] deadlockEdges deadlockEdges (fun _ => 0) id (fun _ => .full) = true by decide)
    0 (fun _ _ => by simp) targets
  exact semantics.mp ⟨.deadlock, deadlockObserved, trivial⟩

end AriaJournalProofChainFixture
