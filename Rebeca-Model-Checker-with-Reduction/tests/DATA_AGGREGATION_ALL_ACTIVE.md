# DataAggregation with all collectors active

This is now the canonical `ARIA/benchmarks/DataAggregation.rebeca` benchmark.
All four collectors have immutable `Active=true`, so no send is NEVER-pruned.
The one-NEVER comparison variant remains separately available as
`DataAggregationNever.rebeca`.

## Compared implementations

| Path | Implementation and settings |
|---|---|
| Full | Canonical `DataAggregation.rebeca`, without reduction flags |
| Static | `zeinabhosseinii/aria-model-checker` `main` at `2adde82ec4d3b62685789c2b2af2dbbd65e77c46`; default unpruned priorities, run without `--aria` |
| Journal | Hybrid JSON export with `ARIA_PRUNE=1 ARIA_EXPORT=1`, run with `--aria --aria-json`; no send was pruned |

The linked static implementation has no guard-pruning pass. It reports six
collector-pair RIG edges. The journal analyzer also retains all four senders;
its JSON contains 9 actions and 45 pairs.

## Results

Counts are reached states / transitions before the first error, not complete
reachability graphs.

| Path | States / transitions | Result | Counterexample trace states |
|---|---:|---|---:|
| Full, no reduction | 225 / 303 | queue overflow | 13 |
| Static, unpruned baseline | 189 / 266 | queue overflow | 13 |
| Journal, no NEVER sends | 26 / 26 | queue overflow | 23 |
| Journal-generated control, PO disabled | 225 / 303 | queue overflow | 13 |

The PO-disabled control matches the full exploration, confirming that the
journal's 26-state result comes from POR. All three production paths detect the
real queue overflow. Because the runs stop at the first error, the counts do
not establish equivalence of complete graphs or a general correctness theorem.

## Why 26 states also appeared with one NEVER send

With queue capacity one, the all-active run finds the overflow before the newly
enabled third send can extend the explored prefix. The one-NEVER run therefore
also stopped at 26 states. This is early-error truncation; it does not mean the
new send was still treated as NEVER. The exported dependency table changes
from 16 ALWAYS / 29 INDEPENDENT action pairs with one NEVER send to 19 ALWAYS /
26 INDEPENDENT pairs with all sends active.

As a diagnostic only, both variants were rerun with repository capacity four,
so the earlier queue overflow no longer terminates exploration. They then stop
on deadlock; these are still prefixes through the first deadlock, not complete
graphs:

| Variant | Full | Static, unpruned | Journal |
|---|---:|---:|---:|
| One NEVER send | 439 / 674 | 334 / 548 | 41 / 54 |
| All sends active | 498 / 720 | 346 / 573 | 62 / 92 |

Here cells are states / transitions. The journal's larger prefix with all sends
active confirms that the extra send dependencies reduce fewer interleavings.
The original capacity-one experiment hides that increase because the first
overflow is reached at the same point in the reduced search.

The generated checkers and first-error traces for these measurements are in
`/tmp/DataAggregationAllActive_run`.
