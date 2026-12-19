import NativeFullSearch
import FinitePorPolicy

namespace AriaJournalProofChain

open AriaCond AriaUntimed AriaNativeFullSearch AriaPorSafety AriaPorActionSets

variable {n : Nat} {M P Store : Type}

inductive Observation (n : Nat) where
  | dispatch (fault : Fault n)
  | deadlock

inductive Vertex (n : Nat) (S : Type) where
  | live (state : S)
  | observed (error : Observation n)

abbrev Node (n : Nat) (M P Store : Type) := Vertex n (Config n M P Store)

inductive Action (n : Nat) where
  | dispatch (slot : Slot n)
  | quiescence

def EmptyQueues (state : Config n M P Store) : Prop :=
  ∀ actor, state.queue actor = []

/-- Make error outcomes explicit edges. A policy over normal successors
    alone cannot guarantee preservation of an omitted faulting dispatch. -/
def graph (dispatch : Config n M P Store → Slot n → Result n M P Store → Prop) :
    Transition (Node n M P Store) (Action n)
  | .live s, .dispatch slot, .live t => dispatch s slot (.normal t)
  | .live s, .dispatch slot, .observed (.dispatch fault) => dispatch s slot (.fault fault)
  | .live s, .quiescence, .observed .deadlock => EmptyQueues s
  | _, _, _ => False

def referenceGraph (model : Model n M P Store) := graph (legalStep model)

def batchGraph (expand : Config n M P Store → List (Slot n × Result n M P Store)) :=
  graph (fun s slot out => (slot, out) ∈ expand s)

def Observed (model : Model n M P Store) (initial : Config n M P Store) :
    Observation n → Prop
  | .dispatch fault => reachedFault model initial fault
  | .deadlock => ∃ s, Path (normalEdge model) initial s ∧ EmptyQueues s

def Witness (model : Model n M P Store) (initial : Config n M P Store) :
    Node n M P Store → Prop
  | .live state => Path (normalEdge model) initial state
  | .observed error => Observed model initial error

private theorem snoc {step : S → S → Prop} {a b c : S}
    (path : Path step a b) (last : step b c) : Path step a c := by
  induction path with
  | refl => exact .cons last (.refl _)
  | cons first _ ih => exact .cons first (ih last)

private theorem witness_step (haveSource : Witness model initial a)
    (step : referenceGraph model a action b) : Witness model initial b := by
  cases a with
  | observed _ => cases action <;> cases b <;> contradiction
  | live s =>
    cases action with
    | dispatch slot =>
      cases b with
      | live t => exact snoc haveSource ⟨slot, step⟩
      | observed error =>
        cases error with
        | deadlock => contradiction
        | dispatch f => exact ⟨s, slot, haveSource, step⟩
    | quiescence =>
      cases b with
      | live _ => contradiction
      | observed error =>
        cases error with
        | dispatch _ => contradiction
        | deadlock => exact ⟨s, haveSource, step⟩

private theorem reference_path (path : Path (Erase (referenceGraph model)) a b) :
    Witness model initial a → Witness model initial b := by
  induction path with
  | refl => exact id
  | cons edge _ ih =>
    obtain ⟨_, step⟩ := edge
    exact fun reached => ih (witness_step reached step)

private theorem lift_normal (path : Path (normalEdge model) a b) :
    Path (Erase (referenceGraph model)) (.live a) (.live b) := by
  induction path with
  | refl => exact .refl _
  | cons edge _ ih =>
    obtain ⟨slot, legal⟩ := edge
    refine .cons ?_ ih
    exact ⟨.dispatch slot, legal⟩

theorem observation_exact (model : Model n M P Store) (initial : Config n M P Store)
    (error : Observation n) :
    (Path (Erase (referenceGraph model)) (.live initial) (.observed error)) ↔
      Observed model initial error := by
  constructor
  · intro path
    exact reference_path path (.refl _)
  · intro reached
    cases error with
    | dispatch fault =>
      obtain ⟨state, slot, path, legal⟩ := reached
      exact snoc (lift_normal path) ⟨.dispatch slot, legal⟩
    | deadlock =>
      obtain ⟨_, path, empty⟩ := reached
      exact snoc (lift_normal path) ⟨.quiescence, empty⟩

def ExactReachable (model : Model n M P Store) (initial : Config n M P Store)
    (expand : Config n M P Store → List (Slot n × Result n M P Store)) : Prop :=
  ∀ s, Path (normalEdge model) initial s →
    ∀ slot out, (slot, out) ∈ expand s ↔ legalStep model s slot out

variable {model : Model n M P Store} {initial : Config n M P Store}
variable {expand : Config n M P Store → List (Slot n × Result n M P Store)}
variable {reduced : Transition (Node n M P Store) (Action n)} {category : Observation n → Prop}

private theorem graph_step_exact (exactHere : ExactReachable model initial expand)
    (haveSource : Witness model initial a) :
    batchGraph expand a action b ↔ referenceGraph model a action b := by
  cases a with
  | observed _ => cases action <;> cases b <;> rfl
  | live s =>
    cases action with
    | dispatch slot =>
      cases b with
      | live t => exact exactHere s haveSource slot (.normal t)
      | observed error =>
        cases error with
        | deadlock => rfl
        | dispatch f => exact exactHere s haveSource slot (.fault f)
    | quiescence =>
      cases b with
      | live _ => rfl
      | observed error => cases error <;> rfl

theorem batch_paths_exact (exactHere : ExactReachable model initial expand)
    (haveSource : Witness model initial a) :
    Path (Erase (batchGraph expand)) a b ↔ Path (Erase (referenceGraph model)) a b := by
  constructor
  · intro run
    induction run with
    | refl => exact .refl _
    | cons edge _ ih =>
      obtain ⟨action, emitted⟩ := edge
      have legal := (graph_step_exact exactHere haveSource).mp emitted
      exact .cons ⟨action, legal⟩ (ih (witness_step haveSource legal))
  · intro run
    induction run with
    | refl => exact .refl _
    | cons edge _ ih =>
      obtain ⟨action, legal⟩ := edge
      have emitted := (graph_step_exact exactHere haveSource).mpr legal
      exact .cons ⟨action, emitted⟩ (ih (witness_step haveSource legal))

def bad (category : Observation n → Prop) : Vertex n S → Prop
  | .live _ => False
  | .observed error => category error

/-- Compose native enumeration, the reference semantics, and a certified
    reduction. Quantifying over the category avoids requiring two searches
    to encounter the same error first. The policy must observe that category. -/
theorem reduced_observations_exact
    (exactHere : ExactReachable model initial expand)
    (policy : SetPolicy (batchGraph expand) reduced (bad category)) :
    (∃ error, Observed model initial error ∧ category error) ↔
      ∃ target, Path (Erase reduced) (.live initial) target ∧ bad category target := by
  have start : Witness model initial (.live initial) := Path.refl initial
  rw [← certified_action_set_preserves_errors policy (.live initial)]
  constructor
  · rintro ⟨error, reached, classified⟩
    have path := (observation_exact model initial error).mpr reached
    exact ⟨.observed error, (batch_paths_exact exactHere start).mpr path, classified⟩
  · rintro ⟨target, path, classified⟩
    cases target with
    | live _ => contradiction
    | observed error =>
      have legal := (batch_paths_exact exactHere start).mp path
      exact ⟨error, (observation_exact model initial error).mp legal, classified⟩

theorem native_journal_observations_exact
    (top : Nat) (bounded : ∀ a, model.actorPriority a ≤ top)
    (restore : Config n M P Store → Config n M P Store)
    (restored : ∀ s, Path (normalEdge model) initial s → restore s = s)
    (fits : ∀ s, Path (normalEdge model) initial s → ∀ a, (s.queue a).length ≤ model.capacity a)
    (policy : SetPolicy (batchGraph (batch model top restore)) reduced (bad category)) :
    (∃ error, Observed model initial error ∧ category error) ↔
      ∃ target, Path (Erase reduced) (.live initial) target ∧ bad category target :=
  reduced_observations_exact
    (fun s travel => batch_exact model top bounded s (fits s travel) restore (restored s travel))
    policy

/-- A negative verdict is justified by a closed reduced worklist that
    has no observed error. This does not assume equality of search order. -/
theorem completed_journal_safe
    (exactHere : ExactReachable model initial expand)
    (policy : SetPolicy (batchGraph expand) reduced (bad category))
    (seen : Node n M P Store → Prop)
    (initialSeen : seen (.live initial))
    (closed : ∀ {s a t}, seen s → reduced s a t → seen t)
    (noError : ∀ t, seen t → ¬ bad category t) :
    ¬ ∃ error, Observed model initial error ∧ category error := by
  intro witnessed
  obtain ⟨target, run, classified⟩ := (reduced_observations_exact exactHere policy).mp witnessed
  have visit {s t} (trace : Path (Erase reduced) s t) : seen s → seen t := by
    induction trace with
    | refl => exact id
    | cons edge _ ih =>
      obtain ⟨_, step⟩ := edge
      exact fun known => ih (closed known step)
  exact noError target (visit run initialSeen) classified

open AriaFinitePor

/-- State numbers in a finite certificate must reflect both directions
    of the native graph and preserve its observation labels. Witnesses
    are needed only at reference-reachable sources. -/
structure GraphImage (model : Model n M P Store) (initial : Config n M P Store)
    (expand : Config n M P Store → List (Slot n × Result n M P Store))
    (edges : List Edge) (view : Nat → Nat) (category : Observation n → Prop)
    (observes : Nat → Prop) where
  encode : Node n M P Store → Nat
  includes : ∀ {s a t}, Witness model initial s → batchGraph expand s a t →
    ∃ label, step edges (encode s) label (encode t)
  reflects : ∀ {s label code}, Witness model initial s → step edges (encode s) label code →
    ∃ a t, batchGraph expand s a t ∧ encode t = code
  agrees : ∀ {s}, Witness model initial s → (observes (view (encode s)) ↔ bad category s)

private theorem image_paths
    (exactHere : ExactReachable model initial expand)
    (image : GraphImage model initial expand edges view category observes) :
    (∃ t, Path (Erase (batchGraph expand)) (.live initial) t ∧ bad category t) ↔
      (∃ code, Path (Erase (step edges)) (image.encode (.live initial)) code ∧ observes (view code)) := by
  have reached : Witness model initial (.live initial) := Path.refl initial
  have forward {a b} (trace : Path (Erase (batchGraph expand)) a b) :
      Witness model initial a →
      Path (Erase (step edges)) (image.encode a) (image.encode b) ∧ Witness model initial b := by
    induction trace with
    | refl => exact fun valid => ⟨.refl _, valid⟩
    | cons edge _ ih =>
      intro valid
      obtain ⟨_, native⟩ := edge
      obtain ⟨mapped, witness⟩ := ih (witness_step valid ((graph_step_exact exactHere valid).mp native))
      exact ⟨.cons (image.includes valid native) mapped, witness⟩
  have backward {a b} (trace : Path (Erase (step edges)) a b) :
      ∀ s, image.encode s = a → Witness model initial s →
      ∃ t, Path (Erase (batchGraph expand)) s t ∧ image.encode t = b ∧ Witness model initial t := by
    induction trace with
    | refl => exact fun s same valid => ⟨s, .refl _, same, valid⟩
    | cons edge _ ih =>
      intro s same valid
      obtain ⟨label, recorded⟩ := edge
      obtain ⟨action, next, native, nextCode⟩ := image.reflects valid (same ▸ recorded)
      obtain ⟨t, path, finish, witnessed⟩ :=
        ih next nextCode (witness_step valid ((graph_step_exact exactHere valid).mp native))
      exact ⟨t, .cons ⟨action, native⟩ path, finish, witnessed⟩
  constructor
  · intro ⟨t, path, error⟩
    obtain ⟨codePath, witness⟩ := forward path reached
    exact ⟨image.encode t, codePath, (image.agrees witness).mpr error⟩
  · intro ⟨code, path, error⟩
    obtain ⟨t, native, same, witnessed⟩ := backward path (.live initial) rfl reached
    exact ⟨t, native, (image.agrees witnessed).mp (same.symm ▸ error)⟩

/-- The finite decision checker discharges the POR policy premise on a
    faithful exported graph. Missing native outcomes still have to be
    ruled out by the graph image, rather than by a decision check alone. -/
theorem finite_certificate_observations_exact
    (exactHere : ExactReachable model initial expand)
    (image : GraphImage model initial expand edges view category observes)
    (passed : check vertices edges kept rank view decision = true)
    (ceiling : Nat) (bounded : ∀ s ∈ vertices, rank s ≤ ceiling)
    (targets : ∀ s a t, step edges s a t → t ∈ vertices) :
    (∃ error, Observed model initial error ∧ category error) ↔
      ∃ t, Path (Erase (step kept)) (image.encode (.live initial)) t ∧ observes (view t) := by
  let fullPolicy : SetPolicy (batchGraph expand) (batchGraph expand) (bad category) :=
    { legal := id, rank := fun _ => 0, ceiling := 0, rank_le := fun _ => Nat.le_refl _,
      choose := fun _ => Or.inl (fun _ _ => id) }
  exact (reduced_observations_exact exactHere fullPolicy).trans
    ((image_paths exactHere image).trans
      (checked_choices_preserve_observations passed ceiling bounded targets observes
        (image.encode (.live initial))))

#print axioms finite_certificate_observations_exact
#print axioms native_journal_observations_exact
#print axioms completed_journal_safe

end AriaJournalProofChain
