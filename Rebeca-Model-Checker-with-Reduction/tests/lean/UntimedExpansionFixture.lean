import UntimedFullExpansion
import ExpansionReference

namespace AriaUntimedFixture

open AriaUntimed AriaExpansionReference

abbrev Store := Nat × Bool
abbrev Snapshot := Configuration 2 Bool Nat Store

def worker : Fin 2 := 0
def spinner : Fin 2 := 1

def queuedChoose (payload : Nat) : Frame 2 Bool Nat := ⟨worker, false, payload⟩
def tick : Frame 2 Bool Nat := ⟨spinner, true, 0⟩

def adapt (s : State) : Snapshot :=
  ⟨(s.value, s.bit), fun actor => if actor = worker then s.queue.map queuedChoose else [tick]⟩

def abstract (state : Snapshot) : State :=
  ⟨(state.queue worker).map Frame.payload, state.store.1, state.store.2⟩

def model : Model 2 Bool Nat Store where
  capacity a := if a = worker then 6 else 3
  actorPriority _ := 0
  messagePriority _ _ := 0
  insert _ queue frame := queue ++ [frame]
  handler _ frame :=
    if frame.message then
      .seq (.update (fun (value, bit) => (value, !bit))) (.send spinner (fun _ => tick))
    else
      .choose (.update (fun (_, bit) => (frame.payload, bit)))
              (.update (fun (_, bit) => (frame.payload + 1, bit)))

def slotKey (slot : AriaUntimed.Slot 2) : AriaExpansionReference.Slot :=
  if slot.1 = worker then .worker slot.2 else .spinner

/-- A fault remains visible as none and cannot match any normal
    exported row. The schema check also rejects unexpected queues
    or a spinner state that loses its only self-message. -/
def project (slot : AriaUntimed.Slot 2) :
    Result 2 Bool Nat Store → Option AriaExpansionReference.Outcome
  | .normal target =>
    if (target.queue spinner).length == 1 then some (slotKey slot, abstract target)
    else none
  | .fault _ => none

def expected (s : State) : List (Option AriaExpansionReference.Outcome) :=
  (expand model (adapt s)).map (fun (slot, outcome) => project slot outcome)

theorem expected_is_semantic (s : State) (outcome : Option AriaExpansionReference.Outcome) :
    outcome ∈ expected s ↔
      ∃ slot actual, legalStep model (adapt s) slot actual ∧ project slot actual = outcome := by
  constructor
  · intro observed
    obtain ⟨⟨slot, actual⟩, member, eq⟩ := List.mem_map.mp observed
    exact ⟨slot, actual, (full_expand_exact _ _ _ _).mp member, eq⟩
  · rintro ⟨slot, actual, step, eq⟩
    exact List.mem_map.mpr ⟨(slot, actual), (full_expand_exact _ _ _ _).mpr step, eq⟩

end AriaUntimedFixture
