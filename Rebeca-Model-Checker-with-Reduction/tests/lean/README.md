# ARIA reachability proof: imported priorities

Run `lean tests/lean/PriorityOverflow.lean` from the RMC directory with Lean 4.
Both printed theorems were checked with Lean 4.19.0 without additional axioms.

The model interprets the handlers in `tests/fixtures/PriorityOverflow.rebeca`.
It models bounded queues, including the slot occupied by the dispatching
message during self sends. Only the head needs to be considered in the
counterexample. The two actors start with one message each. Repeated Idle steps
return to the same state and hard priority prevents the Worker from running.
The full scheduler can instead run Worker and reach a queue overflow.

The legacy implementation through commit `f1a9eb2` returned `satisfied` for this
fixture with `--aria --aria-json`. ARIA exported `idle=1, worker=2` with
`ARIA_PRUNE=1 ARIA_EXPORT=1`. The unprioritized full checker and the corrected
journal report `queue overflow`. Both actors are now eligible and the cycle
check rejects using only Idle's self-loop.

Imported ranks now order trials only. Lean proves that an enumeration
covering every actor keeps the same actions and paths when reordered.
That theorem does not justify an individual partial expansion. The
counterexample proof is for the fragment above, and there is no compiler
refinement or general Java/C++ POR correctness claim in this file. The next
proof obligations are refinement of the untimed message and queue semantics,
certificates for the partial choices, and the worklist and cycle checks.
