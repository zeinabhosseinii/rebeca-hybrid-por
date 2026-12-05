# DataAggregation with NEVER-pruned sends

This variant keeps the original `DataAggregation.rebeca` intact and gives two
collectors an immutable `Active=false` constructor value. Their `submit` handler
contains a send guarded by `Active`; the journal analyzer proves those two sends
NEVER. The other two collectors remain active. The repository capacity is one,
so both active sends can still produce a real queue overflow.

## Compared implementations

| Path | Implementation and settings |
|---|---|
| Full | Original, unannotated variant with no reduction flags |
| Static | `zeinabhosseinii/aria-model-checker` `main` at `2adde82ec4d3b62685789c2b2af2dbbd65e77c46`; its unpruned priority output, run without `--aria` |
| Journal | Hybrid project JSON export with `ARIA_PRUNE=1 ARIA_EXPORT=1`, run with `--aria --aria-json` |

The static source above has no guard-pruning implementation or `ARIA_PRUNE`
switch. Its ordinary analysis retains the syntactic sends from all four
collectors and reports six collector-pair RIG edges. The journal JSON prunes the
two `submit -> Repository.Store` sends for `Collector3` and `Collector4`, leaving the active `Collector1`/`Collector2` pair dependent.

## Results

Counts are reached states / reported transitions. Every run stops at the first
queue overflow, so these are error-prefix counts, not complete reachability
graphs.

| Path | States / transitions | Result | Counterexample trace states |
|---|---:|---|---:|
| Full, no reduction | 306 / 463 | queue overflow | 22 |
| Static, unpruned ARIA baseline | 296 / 453 | queue overflow | 22 |
| Journal, pruned JSON | 26 / 26 | queue overflow | 25 |
| Journal-generated control, PO disabled | 306 / 463 | queue overflow | 22 |

The same-generated control shows that the journal's 26-state result comes from
POR, not just from a different generated representation. A diagnostics run
recorded 22 accepted action-level `global_dependency_check` trials and two full
expansions before the error. Both statically dependent active senders remain
dependent, and all three production paths report the overflow.

This is a focused finite benchmark showing that NEVER pruning can improve the
dynamic result while the unpruned static priorities reduce less. Since each
production run stops on the overflow, the counts do not establish equivalence
of complete graphs or a general correctness theorem.

## Reproduction outline

1. Build the linked static repository with JDK 17 and run it on this model with
   its default unpruned behavior to produce the priority-annotated model.
2. In the hybrid `ARIA` directory, export journal JSON with
   `ARIA_PRUNE=1 ARIA_EXPORT=1` from this same unannotated model.
3. Generate and run three FTTS RMC variants: original model, static annotated
   model, and original model with `--aria --aria-json <export>`.

The full logs, generated checkers and first-error traces from the measurement are
kept in the temporary comparison directory used during the run, not committed
to the repository.
