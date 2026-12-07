import ScalarHandlerAst
import ExpansionReference

namespace AriaScalarAstReplayFixture

open AriaExpansionReference

def workerResults (body : AriaScalarAst.Body) (s : State) (payload : Nat) :
    List AriaScalarAst.Result :=
  AriaScalarAst.run (fun _ => Int.ofNat payload) body (fun _ => Int.ofNat s.value)

theorem worker_results_exact (body : AriaScalarAst.Body) (s : State) (payload : Nat)
    (outcome : AriaScalarAst.Result) :
    outcome ∈ workerResults body s payload ↔
      AriaScalarAst.Executes (fun _ => Int.ofNat payload) body
        (fun _ => Int.ofNat s.value) outcome :=
  AriaScalarAst.scalar_body_exact _ _ _ _

def atSlot (body : AriaScalarAst.Body) (s : State) (slot : Slot) : List (Option State) :=
  match slot with
  | .spinner => [some {s with bit := !s.bit}]
  | .worker i =>
    match s.queue[i]? with
    | none => []
    | some payload => (workerResults body s payload).map fun
      | .normal fields =>
        if 0 ≤ fields 0 then some ⟨s.queue.eraseIdx i, (fields 0).toNat, s.bit⟩ else none
      | _ => none

def slots (s : State) : List Slot :=
  .spinner :: (List.range s.queue.length).map Slot.worker

def expected (body : AriaScalarAst.Body) (s : State) : List (Option Outcome) :=
  (slots s).flatMap fun slot => (atSlot body s slot).map (Option.map (Prod.mk slot))

def expectedSelected (body : AriaScalarAst.Body) (s : State) (selected : List Choice) :
    List (Option ChosenOutcome) :=
  (slots s).flatMap fun slot =>
    match choice s slot with
    | some key =>
      if key ∈ selected then (atSlot body s slot).map (Option.map (Prod.mk key)) else []
    | none => []

end AriaScalarAstReplayFixture
