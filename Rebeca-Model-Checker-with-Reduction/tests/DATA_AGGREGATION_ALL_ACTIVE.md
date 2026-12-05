# DataAggregation with all collectors active

This variant is based on `DataAggregationNever.rebeca`, but sets all four
collectors' immutable `Active` constructor value to `true`. No send is
NEVER-pruned. The original DataAggregation and the one-NEVER variant remain
available separately.

## Compared implementations

| Path | Implementation and settings |
|---|---|
| Full | Unannotated variant, without reduction flags |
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

The generated checkers and first-error traces are in
`/tmp/DataAggregationAllActive_run`.
