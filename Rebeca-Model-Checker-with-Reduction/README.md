# org.rebecalang.rmc

Rebeca Model Checker (RMC) with Partial Order Reduction (POR), Aria's ERDG-based POR, and Symmetry Reduction for Timed Rebeca models.

## Fixed ARIA implementation baseline

The historical scope, proviso contract, first-error behavior, verified measurements
and remaining limitations are recorded in [tests/ARIA_BASELINE.md](tests/ARIA_BASELINE.md),
anchored to implementation commit `0a4687b`. This is finite-model validation,
not a general correctness proof. The dynamic/static LoadBalancer gap remains
27 versus 22 states. Older test documents include historical measurements.

The later restricted source-assertion extension and its validation are described
in [tests/INVARIANT_GATE_INTEGRATION.md](tests/INVARIANT_GATE_INTEGRATION.md).

## Build

Requires JDK 17 (JDK 25+ breaks Lombok).

```bash
mvn package -P executable -DskipTests
```

This produces `target/rmc-2.14.jar`.

## Flags

| Flag | Description |
|------|-------------|
| `-s <file>` | Rebeca model source file (required) |
| `-e TIMED_REBECA` | Extension — always use this for Timed Rebeca |
| `-v 2.3` | Compiler version |
| `-x` | Export state space to `statespace.xml` |
| `-o <dir>` | Output directory for generated C++ files |
| `--por` | Enable Partial Order Reduction (sole-sender safety analysis) |
| `--aria` | Enable Aria's ERDG-based POR (shared-destination interference analysis) |
| `--symm` | Enable Symmetry Reduction |
| `--nosafemode` | Disable array bounds / null checks |
| `--tts` | Use TTS semantics instead of FTTS |

`--por` and `--aria` are mutually exclusive reduction strategies. Either can be combined with `--symm`.

## Running a model

### Step 1 — Generate C++ from a Rebeca model

**No reduction (baseline):**
```bash
java -jar target/rmc-2.14.jar -s <model.rebeca> -e TIMED_REBECA -v 2.3 -x -o <output_dir>
```

**Partial Order Reduction (`--por`):**
```bash
java -jar target/rmc-2.14.jar -s <model.rebeca> -e TIMED_REBECA -v 2.3 -x -o <output_dir> --por
```

**Aria's ERDG-based POR (`--aria`):**
```bash
java -jar target/rmc-2.14.jar -s <model.rebeca> -e TIMED_REBECA -v 2.3 -x -o <output_dir> --aria
```

**Symmetry Reduction (`--symm`):**
```bash
java -jar target/rmc-2.14.jar -s <model.rebeca> -e TIMED_REBECA -v 2.3 -x -o <output_dir> --symm
```

**POR + Symmetry:**
```bash
java -jar target/rmc-2.14.jar -s <model.rebeca> -e TIMED_REBECA -v 2.3 -x -o <output_dir> --por --symm
```

**Aria's POR + Symmetry:**
```bash
java -jar target/rmc-2.14.jar -s <model.rebeca> -e TIMED_REBECA -v 2.3 -x -o <output_dir> --aria --symm
```

### Step 2 — Compile the generated C++

```bash
g++ -std=c++11 -O2 <output_dir>/*.cpp -o execute
```

### Step 3 — Run the model checker

```bash
./execute
```

## Test models

Test models are located in `src/main/java/org/rebecalang/rmc/testrebecamodels/`.

## Import ARIA action dependencies

Generate a fresh schema-v3 JSON with `ARIA_EXPORT=1` from the exact source model
passed to RMC. The export now includes `sourceSha256`. Older exports must be
regenerated. Use the original unannotated model in both commands.

```bash
cd "$HOME/Desktop/rebeca-hybrid-por/ARIA"
mvn clean package
ARIA_PRUNE=1 ARIA_EXPORT=1 ./run.sh file benchmarks/SlotGuard.rebeca
cd ../Rebeca-Model-Checker-with-Reduction
mvn package -P executable -DskipTests
java -jar target/rmc-2.14.jar \
  -s ../ARIA/benchmarks/SlotGuard.rebeca -e TIMED_REBECA -v 2.3 \
  --aria --aria-json ../ARIA/output/SlotGuard_pruned/SlotGuard_conditional.json \
  -o tmp/SlotGuard_json
cd tmp/SlotGuard_json
g++ -std=c++11 -pthread -O2 *.cpp -o execute
./execute
```

Schema v3 includes the base static actor and message-server priority ranks.
Journal exports keep these ranks based on the base static analysis (guards
treated as true), even when `ARIA_PRUNE=1` is used for the dynamic dependency
table. RMC uses these ranks to order actor and action candidate attempts.
Imported ranks do not change enabled actors or message queue ordering. If a
candidate fails the POR checks, the normal complete expansion remains available.
With an external property file, imported static ranks are ignored. Schema-v2
inputs are still accepted and retain the prior scheduling behavior.

`--aria-json` requires `--aria` and FTTS timed model checking. RMC checks the
source hash, instance/class inventory, action names, unique pair IDs and complete
pair coverage before importing. Invalid input aborts generation. The
`ARIA-JSON: loaded ...` message confirms successful import.

The imported table replaces the pairwise SDI matrix embedded in generated C++.
INDEPENDENT pairs map to false. ALWAYS and COND map to true symmetrically.
Actions absent from the export remain dependent. Existing ample-set ordering
and the FTTS proviso still apply. Runtime conditional-guard resolution remains
a separate implementation step.


## FTTS validation and complete terminal exploration

Build with JDK 17 (`JAVA_HOME=$(/usr/libexec/java_home -v 17)` on macOS).
Safe array accesses now use an immediately invoked C++11 lambda with a private
index value. This avoids shared scratch-index writes in array assignments and
also evaluates nested indices exactly once.

ARIA singleton selection conservatively checks the candidate against every
message-server ID of other actors, including future actions. Unknown/omitted
IDs retain dependency. Same-time alternatives for the candidate force full
expansion. This can reduce less than the old queue-head-only check. The BFS
proviso requires every generated successor to be new or open; any closed
successor forces fallback. Earlier comments incorrectly described an existential
check. Successors already generated during failed attempts remain stored, so
transition counts may include repeat attempts. This is not a proof of timed POR:
the exported relation still needs validation for queue ordering, enabling,
timing and property visibility before dynamic guard pruning is trusted.

Deadlocks always stop exploration immediately and produce a counterexample.
The former EXPLORE_ALL_TERMINALS mode has been removed. Use a model whose
normal search returns satisfied to compare complete state counts.

Run `bash tests/compare_loadbalancer.sh` to build ARIA and RMC and compare:
original baseline, ARIA priority-annotated model, dynamic ARIA analysis, and
imported ARIA JSON. The comparison reports normal property outcomes, never
continues past deadlocks, and does not equate equal outcomes with a POR proof.
The English comment describing channel balance is not an executable property.
Run `python3 tests/validate_ftts.py` for standalone snippet regressions.


### Experimental external-property visibility filter

Timed FTTS offers explicit `--aria --aria-property-filter -p MODEL.property` generation for an unannotated model. The default remains unchanged. Partial permissions admit structurally checked actor-local runtime models nullary communicating models with a bounded-queue certificate, and the separately reviewed CellRegisterObserved fixture; other unannotated sources or unsupported metadata retain full choices. Annotated models and incompatible modes are refused. This does not restore legacy static-priority preservation for arbitrary properties. See [the integration contract and native validation](tests/PROPERTY_FILTER_INTEGRATION.md) and run `bash tests/check_property_filter_integration.sh` to reproduce.

See [the structural certificate and native graph comparisons](tests/ACTOR_LOCAL_PROPERTY_CERTIFICATE.md), including peer-send refusal, deferred-actor assertions and actual deadlock stopping. Reproduce with `bash tests/check_actor_local_properties.sh`.

Communicating models: [queue certificate, native results and limitations](tests/NULLARY_QUEUE_COMMUNICATION.md). Run `bash tests/check_communicating_properties.sh` for structural refusal tests and 24 native control/reduced executions.

The optional communicating certificate also admits [literal payloads with unread handler parameters](tests/UNREAD_MESSAGE_PARAMETERS.md); parameter-dependent handlers remain conservative.

[Fixed-parameter communication](tests/FIXED_PARAMETER_COMMUNICATION.md) extends the optional queue certificate to actual parameter use in updates, guards and source assertions, under one fixed literal argument vector per receiver/method.
