import PorSafety
import ArgumentBridge

/- The runtime queue gate supplies one isolated, equally ready queue.
   An occurrence tag identifies a complete frame, including its arguments
   and sender. Tags survive promotion and are distinct within the queue. -/
namespace AriaLocalSvi

open AriaCond AriaPorSafety

structure State (Store : Type) where
  store : Store
  queue : List Nat

variable {Store : Type}

def remove (tag : Nat) (queue : List Nat) : List Nat :=
  queue.filter (fun other => other != tag)

theorem mem_remove {a b : Nat} {queue : List Nat} :
    a ∈ remove b queue ↔ a ∈ queue ∧ a ≠ b := by
  simp [remove]

theorem remove_comm (a b : Nat) (queue : List Nat) :
    remove a (remove b queue) = remove b (remove a queue) := by
  simp [remove, List.filter_filter, Bool.and_comm]

/-- After promotion and consumption, only the promoted occurrence is
    absent. The relative order of every surviving frame is unchanged. -/
theorem remove_promoted (before after : List Nat) (tag : Nat)
    (freshBefore : tag ∉ before) (freshAfter : tag ∉ after) :
    remove tag (before ++ tag :: after) = before ++ after := by
  have keep (queue : List Nat) (fresh : tag ∉ queue) : remove tag queue = queue := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp only [bne_iff_ne]
    exact fun same => fresh (same ▸ hx)
  have kept : remove tag before ++ remove tag after = before ++ after := by
    rw [keep before freshBefore, keep after freshAfter]
  simpa [remove, List.filter_append] using kept

/-- A handler can change only the local store. It always consumes exactly
    its own queue entry, and the handler relation can be nondeterministic. -/
inductive Step (handler : Nat → Store → Store → Prop) :
    Transition (State Store) Nat where
  | dispatch {source : State Store} {tag : Nat} {result : Store} :
      tag ∈ source.queue → handler tag source.store result →
      Step handler source tag ⟨result, remove tag source.queue⟩

def Inert (handler : Nat → Store → Store → Prop) (tag : Nat) : Prop :=
  ∀ input output, handler tag input output ↔ output = input

theorem avoids_keeps_tag {handler : Nat → Store → Store → Prop}
    {start finish : State Store} {tag : Nat} (path : Avoids (Step handler) tag start finish)
    (present : tag ∈ start.queue) : tag ∈ finish.queue := by
  induction path with
  | refl => exact present
  | snoc _ different step ih =>
    cases step with
    | dispatch => exact mem_remove.mpr ⟨ih, Ne.symm different⟩

/-- Dispatch may shrink the queue, while the observation of a bad store or
    an empty queue cannot become false merely by consuming an inert frame. -/
theorem inert_is_persistent {handler : Nat → Store → Store → Prop}
    {bad : State Store → Prop} {source : State Store} {tag : Nat}
    (present : tag ∈ source.queue) (inert : Inert handler tag)
    (stable : ∀ s, bad s → bad ⟨s.store, remove tag s.queue⟩) :
    PersistentChoice (Step handler) bad source tag where
  enabled avoided := ⟨_, Step.dispatch (avoids_keeps_tag avoided present) ((inert _ _).mpr rfl)⟩
  commuteBack avoided different other chosen := by
    cases other with
    | @dispatch s a result queued effect =>
      cases chosen with
      | @dispatch _ _ last _ skipped =>
        have equal : last = result := (inert _ _).mp skipped
        subst last
        refine ⟨_, Step.dispatch (avoids_keeps_tag avoided present) ((inert _ _).mpr rfl), ?_⟩
        rw [remove_comm]
        exact Step.dispatch (mem_remove.mpr ⟨queued, different⟩) effect
  preservesError _ chosen badBefore := by
    cases chosen with
    | @dispatch s _ result _ effect =>
      have equal := (inert _ _).mp effect
      subst result
      exact stable _ badBefore

theorem remove_shorter {tag : Nat} {queue : List Nat} (present : tag ∈ queue) :
    (remove tag queue).length < queue.length := by
  induction queue with
  | nil => simp at present
  | cons first tail ih =>
    by_cases same : first = tag
    · subst first
      have bound := List.length_filter_le (fun other : Nat => other != tag) tail
      simpa [remove] using Nat.lt_succ_of_le bound
    · have inTail : tag ∈ tail := by simpa [Ne.symm same] using present
      simpa [remove, same] using ih inTail

/-- This policy models the isolated SVI candidate with full fallback.
    It does not impose a priority among full expansions. -/
def SelectedStep (handler : Nat → Store → Store → Prop) (pick : State Store → Option Nat)
    (s : State Store) (tag : Nat) (t : State Store) : Prop :=
  Step handler s tag t ∧ (pick s = none ∨ pick s = some tag)

def isolatedSviPolicy (handler : Nat → Store → Store → Prop) (pick : State Store → Option Nat)
    (bad : State Store → Prop) (capacity : Nat)
    (soundPick : ∀ s tag, pick s = some tag →
      tag ∈ s.queue ∧ Inert handler tag ∧ s.queue.length ≤ capacity)
    (stable : ∀ s tag, bad s → bad ⟨s.store, remove tag s.queue⟩) :
    Policy (Step handler) (SelectedStep handler pick) bad where
  legal selected := selected.1
  rank s := min s.queue.length capacity
  ceiling := capacity
  rank_le _ := Nat.min_le_right _ _
  choose s := by
    cases decision : pick s with
    | none => exact Or.inl (fun _ _ step => ⟨step, Or.inl decision⟩)
    | some tag =>
      obtain ⟨present, inert, within⟩ := soundPick s tag decision
      refine Or.inr ⟨tag, inert_is_persistent present inert (fun t => stable t tag), ?_⟩
      intro t step
      refine ⟨⟨step, Or.inr decision⟩, ?_⟩
      cases step
      rw [Nat.min_eq_left within]
      exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (remove_shorter present)

/-- The mask is evaluated on the immutable bytes of the selected occurrence.
    Its false branch must skip the entire body of the certified handler. -/
theorem false_mask_is_inert {handler : Nat → Store → Store → Prop} {tag : Nat}
    (active : Store → Store → Prop)
    (op : AriaSendAnalysis.Comparison) (payload : AriaArgumentBridge.Bytes)
    (argument bound : Int)
    (encoded : payload = AriaArgumentBridge.encode argument)
    (lower : -2147483648 ≤ argument) (upper : argument < 2147483648)
    (body : ∀ input output, handler tag input output ↔
      ((op.holds argument bound ∧ active input output) ∨
       (¬ op.holds argument bound ∧ output = input)))
    (inactive : AriaSendAnalysis.runMask op (AriaArgumentBridge.signed payload) bound = false) :
    Inert handler tag := by
  have notHolds : ¬ op.holds argument bound := by
    intro holds
    rw [encoded, (AriaArgumentBridge.queued_mask_agrees op argument bound lower upper).mpr holds]
      at inactive
    contradiction
  intro input output
  simpa [notHolds] using body input output

/-- Both reachability of an error in the store and reachability of a
    drained queue are preserved by the same isolated SVI policy. -/
theorem isolated_svi_preserves_observations
    (handler : Nat → Store → Store → Prop) (pick : State Store → Option Nat)
    (capacity : Nat) (badStore : Store → Prop)
    (soundPick : ∀ s tag, pick s = some tag →
      tag ∈ s.queue ∧ Inert handler tag ∧ s.queue.length ≤ capacity)
    (observeEmpty : Bool) (start : State Store) :
    let bad := fun s : State Store => badStore s.store ∨ (observeEmpty = true ∧ s.queue = [])
    (∃ t, Path (Erase (Step handler)) start t ∧ bad t) ↔
    (∃ t, Path (Erase (SelectedStep handler pick)) start t ∧ bad t) := by
  dsimp only
  apply certified_por_preserves_errors
  apply isolatedSviPolicy handler pick _ capacity soundPick
  intro s tag observed
  rcases observed with error | ⟨watch, empty⟩
  · exact Or.inl error
  · exact Or.inr ⟨watch, by simp [remove, empty]⟩

/-- With total local handlers, a drained isolated queue is precisely a
    deadlock in the full reference semantics. -/
theorem deadlock_iff_empty (handler : Nat → Store → Store → Prop)
    (total : ∀ tag input, ∃ output, handler tag input output) (state : State Store) :
    (¬ ∃ tag target, Step handler state tag target) ↔ state.queue = [] := by
  constructor
  · intro noStep
    cases queued : state.queue with
    | nil => rfl
    | cons tag tail =>
      obtain ⟨output, effect⟩ := total tag state.store
      have present : tag ∈ state.queue := by simp [queued]
      exact (noStep ⟨tag, _, Step.dispatch present effect⟩).elim
  · intro empty ⟨_, _, step⟩
    cases step with
    | dispatch present _ => simp [empty] at present

theorem isolated_svi_preserves_deadlock
    (handler : Nat → Store → Store → Prop) (pick : State Store → Option Nat)
    (capacity : Nat) (total : ∀ tag input, ∃ output, handler tag input output)
    (soundPick : ∀ s tag, pick s = some tag →
      tag ∈ s.queue ∧ Inert handler tag ∧ s.queue.length ≤ capacity)
    (start : State Store) :
    let deadlocked := fun s => ¬ ∃ tag target, Step handler s tag target
    (∃ t, Path (Erase (Step handler)) start t ∧ deadlocked t) ↔
    (∃ t, Path (Erase (SelectedStep handler pick)) start t ∧ deadlocked t) := by
  simpa only [deadlock_iff_empty handler total, true_and, false_or] using
    (isolated_svi_preserves_observations handler pick capacity (fun _ => False)
      soundPick true start)

#print axioms remove_promoted
#print axioms inert_is_persistent
#print axioms false_mask_is_inert
#print axioms isolated_svi_preserves_observations
#print axioms isolated_svi_preserves_deadlock

end AriaLocalSvi
