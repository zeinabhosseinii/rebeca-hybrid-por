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

## Closed-region COND proof

`ClosedRegion.lean` defines the receiver's region as backward reachability
in a may-send graph. Under the checked fragment's assumptions, it proves
that outside steps cannot send into the region and that a one-frame initial
bound is invariant when each region handler produces at most one frame into
the region. The proof also bounds aggregate occupancy during enqueue before
dequeue by two. Starting at a reachable false frame, the bridge to
`CondFragment.lean` proves preservation of errors observed only outside.

The may-send graph must cover every runtime send. The outside step relation
has access only to the outside component, and the guarded handler is modeled
with an empty false branch. These are assumptions of this formal fragment.
A refinement proof connecting them to Java's AST checks and compiled C++
has yet to be provided. This theorem does not cover the separate local SVI
rule, global deadlock, or the search cycle proviso.

To check both files using Lean 4.19.0 from the RMC directory:

```sh
cd tests/lean
proof_cache=$(mktemp -d)
lean -o "$proof_cache/CondFragment.olean" CondFragment.lean
LEAN_PATH="$proof_cache" lean ClosedRegion.lean
```

## Send analysis and guard masks

`SendAnalysis.lean` defines a reference AST with pure local updates and
expressions, resolved sends, sequencing, and conditionals. Its dynamic send
targets form a sublist of the conservative scan, including multiplicity.
The resulting bound supplies the one-frame invariant for scanned
initialization and handlers. The file also proves that the six mask
constants used by the runtime agree with the signed integer comparisons,
assuming that the argument and bound have been decoded correctly.

Assertions, dynamic target resolution, and the Java/C++ translation are
outside this AST model. Its unbounded proof integers are used only for the
comparison agreement on already-decoded values.

After the two checking commands above, run:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/ClosedRegion.olean" ClosedRegion.lean
LEAN_PATH="$proof_cache" lean SendAnalysis.lean
```
