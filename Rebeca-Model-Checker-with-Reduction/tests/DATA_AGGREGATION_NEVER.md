# DataAggregation with one NEVER-pruned send

This separate variant is based on the current all-active `DataAggregation.rebeca`.
Only `Collector3` receives the immutable constructor value `Active=false`. Its
`submit` handler contains a send guarded by `Active`; the journal analyzer proves
that single send NEVER. Collectors 1, 2 and 4 remain active. The repository has
capacity one, so two active sends still produce a real queue overflow.

## Compared implementations

| Path | Implementation and settings |
|---|---|
| Full | Unannotated variant, without reduction flags |
| Static | `zeinabhosseinii/aria-model-checker` `main` at `2adde82ec4d3b62685789c2b2af2dbbd65e77c46`; default unpruned priority output, run without `--aria` |
| Journal | Hybrid JSON export with `ARIA_PRUNE=1 ARIA_EXPORT=1`, run with `--aria --aria-json` |

The static repository has no guard-pruning pass or `ARIA_PRUNE` option. Its
dependency analysis retains the syntactic sends from all four collectors and
reports six collector-pair RIG edges. The journal export prunes only
`Collector3.submit -> Repository.Store`; the other three senders remain active
and dependent.

## Results

Counts are reached states / transitions before the first error. They are
error-prefix counts, not complete reachability graphs.

| Path | States / transitions | Result | Counterexample trace states |
|---|---:|---|---:|
| Full, no reduction | 295 / 397 | queue overflow | 16 |
| Static, unpruned baseline | 221 / 310 | queue overflow | 15 |
| Journal, one NEVER-pruned send | 26 / 26 | queue overflow | 24 |
| Journal-generated control, PO disabled | 295 / 397 | queue overflow | 16 |

The same-generated control confirms that the 26-state journal run is reduced by
POR, rather than only differing because of code generation. All three
production paths still detect the actual overflow. Since each production
exploration stops at that error, these counts do not prove equivalence of the
complete graphs or a general correctness theorem.

## Reproduction outline

1. Build the linked static repository with JDK 17; run its default, unpruned
   analysis on this model and check the generated priority-annotated model.
2. Export journal JSON from the hybrid `ARIA` analyzer with
   `ARIA_PRUNE=1 ARIA_EXPORT=1` on the same input model.
3. Generate and run the full, static-priority and journal-JSON FTTS variants.
   For the control, use the generated journal C++ and disable `PO` in `Config.h`.

The generated checkers and first-error traces are in the temporary comparison
directory `/tmp/DataAggregationOneNever_run`.
