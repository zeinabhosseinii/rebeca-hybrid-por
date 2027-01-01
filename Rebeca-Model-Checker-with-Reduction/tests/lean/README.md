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

## Signed COND arguments

`ArgumentBridge.lean` proves that the four-byte little-endian reference
format round-trips every signed 32-bit value. It combines that result with
the mask theorem to verify the comparison on the decoded value. The
correspondence between the reference format and the native payload layout
is checked on the current host with an integration test:

```sh
python3 tests/validate_cond_argument_bridge.py --output "$(mktemp -d)"
```

Run it from the RMC directory with both executable JARs built. The test
checks all six emitted mask rows and the queue arguments read by C++ for
each operator, including negative values and values using multiple bytes.
It requires both true and false outcomes for both actors and verifies
that accepted partial COND trials use false guards. The existing
certificate accepts primitive literal main arguments; negative message
arguments are formed inside the constructor in the test. The scope is the
closed-region COND rule. Full Java/C++ refinement still remains open.

To check the Lean module after the previous commands:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/SendAnalysis.olean" SendAnalysis.lean
LEAN_PATH="$proof_cache" lean ArgumentBridge.lean
```

## Candidate selection, deadlock, and cycle checking

- `CondSelection.lean` checks the modeled queue head, readiness, ABI
  size, handler identity, and false mask result. It applies the previous
  preservation theorem given the static region certificate, guard/row
  agreement, and proof that the queue payload belongs to the selected frame.
- `CondDeadlock.lean` proves that initially consuming a false frame
  preserves reachable **global deadlock** in the closed fragment. An empty
  region is deadlocked exactly when its outside is stuck. A reachable
  pending false frame can be consumed, so it is not itself a deadlock.
- `CycleProviso.lean` proves preservation of acyclicity when all new
  partial edges leave one source and none of their targets can reach it.
  New/open and fully expanded target states can use the sink lemma only
  if they are distinct from the current source and have no outgoing
  partial edges. If every reduced edge between non-full states is recorded
  in this graph, every reduced cycle hits a full expansion.

These are theorems about the reference relations. Remaining implementation
obligations include showing that C++ state identities and queue handling
realize the premises, that rejected trials and full expansions do not add
outgoing partial edges, and that every committed partial successor is
covered. The proofs do not establish correctness for all POR candidate
types or queue overflow in the general generator.

After the previous Lean checks, check these files in `tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/ArgumentBridge.olean" ArgumentBridge.lean
LEAN_PATH="$proof_cache" lean CondSelection.lean
LEAN_PATH="$proof_cache" lean CondDeadlock.lean
LEAN_PATH="$proof_cache" lean CycleProviso.lean
```

## Single-bundle worklist and rejected trials

`WorklistInvariant.lean` models unseen, queued, in-progress, partial
and full state phases. Recording an outcome may discover a new state
without committing a partial edge. A rejected trial leaves the previously
recorded observations intact. The proof shows that committed edges
were observed and originate only at partially expanded states, that
the committed graph stays acyclic, and that completed states cannot be
put back in the queue by these operations.

Run the native audit with prebuilt ARIA and RMC executable JARs:

```sh
python3 tests/validate_worklist_invariant.py --output "$(mktemp -d)"
```

The audit instruments copies of generated C++. It checks the identities,
open counts and committed batches in `PartialLoop` and
`TelemetryShutdown`. On the tested host, the former has four states,
three committed partial expansions and three rejected trials. The latter
has 297 states and 216 partial expansions. `PartialLoop` exhibits a
cycle between partially expanded vertices in the exported XML: the XML
includes an attempted transition from a rejected trial. That cycle is
absent from the committed partial graph. Both are graphs of observed
execution steps, with different edge selection rules. The cycle proof
uses the committed graph.

The model assumes a single bundle per state identity. The two native
runs check this assumption on those runs. A general refinement proof
for state storage, time bundles, and completeness of all selected
expansions is still separate.

To check the Lean module after preparing the proof cache:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/CycleProviso.olean" CycleProviso.lean
LEAN_PATH="$proof_cache" lean WorklistInvariant.lean
```

## Full expansion and complete outcomes

`ExpansionCoverage.lean` proves that its reference enumeration contains
every outcome of every ready action. The executable set checker is correct
with respect to that enumeration. It also proves that choosing either of
two adjacent identical complete frames gives the same promoted queue, and
that keeping representatives with equal outcomes preserves the outcome
set. The search lemmas separate closure under chosen edges from validity
of observed trial edges.

Run the native audit with prebuilt ARIA and RMC executable JARs:

```sh
python3 tests/validate_expansion_coverage.py --output "$(mktemp -d)"
```

The audit instruments the generated journal and copies it with POR off.
It compares each accepted trial with all outcomes of its selected frames
and compares each full trial and fallback with all enabled outcomes. It
keeps sender, payload, time, deadline, and queue order in the comparison.
The fixture has adjacent identical `choose(7)` frames and a distinct
`choose(9)` frame. Each of the two dispatch choices at the initial state
has two nondeterministic outcomes. The tested host produces 30 states
without POR and 23 with POR, including 11 partial trials, eight full
trials, four fallbacks and five exact duplicate skips.

The production template requires that the equivalent predecessor frame
belong to the same candidate before suppressing an alternative in a trial.
This avoids using an unselected predecessor as a representative. The
reference proof and the native audit do not prove that the C++ compiler
enumerates every nondeterministic branch for every supported AST.

## Error reachability for certified POR

`PorSafety.lean` proves that the reduced and full relations agree on
reachability of a given error predicate. A partial expansion must include
all outcomes of a certified action. The action stays enabled while
postponed, commutes backwards across postponed transitions, and preserves
the error predicate once observed. A bounded rank decreases on the
chosen outcomes. `completed_search_detects_full_errors` lifts this result
to a completed exploration closed under chosen successors, with every
visited state witnessed by a legal execution.

`CondPolicy.lean` proves the policy assumptions for the closed one-frame
reference model. The observed error depends only on the outside state.
The native worklist trace can independently certify its partial-edge rank.
The trace is an input to that certificate. Correspondence with the full
Java/C++ implementation and other reduction candidates remains open.

From this directory, compile the reference modules:

```sh
proof_cache="$(mktemp -d)"
lean -o "$proof_cache/CondFragment.olean" CondFragment.lean
LEAN_PATH="$proof_cache" lean -o "$proof_cache/PorSafety.olean" PorSafety.lean
LEAN_PATH="$proof_cache" lean CondPolicy.lean
```

Generate and verify a certificate from a completed
`validate_worklist_invariant.py` trace:

```sh
python3 ../make_rank_certificate.py /path/to/worklist.log --output "$proof_cache/RankCertificate.lean"
LEAN_PATH="$proof_cache" lean "$proof_cache/RankCertificate.lean"
```

## Conditional interference in an isolated queue

`LocalSvi.lean` applies the reference POR theorem to
`cond_inactive_local_svi`. Occurrence tags identify entire frames.
Promoting and consuming a distinct tag preserves the relative order of
all remaining tags. The byte-mask lemma uses the immutable argument of
that occurrence and the semantics of a single guard covering the whole
body. Once the selected handler is inert, it commutes backwards across
each concrete outcome of a different queued handler.

The reference rule assumes that all queued messages are equally ready,
that handlers neither enqueue messages nor run another actor, and that
their effects depend only on the frame and store. It preserves any store
error predicate. It also preserves deadlock reachability when each
handler has an outcome. The Java scanner and C++ queue gate still have to
be proved to establish these assumptions on all accepted inputs.

The native control `tests/fixtures/ConditionalLocalSvi.rebeca` exercised
both payloads of the same handler. On the tested host both runs reported
deadlock, after 19 states in the full run and 11 in the journal. Only
`copy(0)` was selected by the local SVI rule. Changing that message to
`copy(2)` prevented the rule from selecting either occurrence. Inserting a
failing assertion in the active branch prevented the rule and both runs
reported the failure. These are execution checks with generated C++,
separate from the Lean reference proof.

With `ClosedRegion.olean`, `SendAnalysis.olean`, `ArgumentBridge.olean`,
and `PorSafety.olean` built in the same cache as above, check the module:

```sh
LEAN_PATH="$proof_cache" lean LocalSvi.lean
```

### Admission gate and error reachability

`LocalSviGate.lean` connects the scanner's normalized local-program
fragment and the native snapshot gate to `LocalSvi.lean`. It proves
total store execution, full coverage of a packed queue when the
ready prefix ends at an empty slot, and that every admitted snapshot
provides the inert occurrence and queue bound needed by the POR theorem.
`admitted_policy_preserves_errors` combines these results for arbitrary
store error predicates.

The proof takes the normalized program, the packed queue, and the
immutable frame identity at the translation boundary. It uses one
decoder for both admission and dispatch. A mechanized correspondence
proof for the entire translated handler body and state serialization
remains open. A native trace checks the boundary on the fixture it
exercises.

The Java SVI scanner omits handlers with unchecked signed arithmetic.
Such arithmetic is emitted directly as C++ and is outside the total
store fragment. Other reduction candidates use their existing checks.
`python3 tests/validate_local_svi_gate.py --output /path/to/new-audit` from
the model-checker root checks that the original fixture can still use the
rule and that adding unchecked arithmetic prevents its use in the
initial state. A later state can use the rule after that handler leaves
the queue.

### Native guard and queue promotion

`LocalSviNative.lean` proves that reverse adjacent swaps of the five
native queue columns promote the same complete occurrence, including
its payload and sender. The gate and dispatcher call the same decoder.
The proof that the promoted read agrees with the selected read applies
to any decoder. The shared helper is also used by the closed-region
guard and by ordinary single-int handler dispatch.

Build `LocalSviGate.olean` and `LocalSviNative.olean` into the same
`proof_cache` using `LEAN_PATH="$proof_cache" lean -o`, after building the
other modules described above. Then from this directory run:

```sh
python3 ../check_local_svi_source.py --output "$proof_cache/NativeWitness.lean"
LEAN_PATH="$proof_cache" lean "$proof_cache/NativeWitness.lean"
```

The script verifies the shapes of the native code relevant to this
argument and extracts the Java masks and C++ comparison bits. Lean
checks the generated witness for every argument and bound. The native
local SVI regression also checks a selected occurrence after the head
of the queue, where dispatch must read the promoted frame.

### Local state storage and handler control flow

`LocalSviStorage.lean` proves that the fixed-width local state layout
restores message IDs, senders, payloads and store bytes, including the
post-dispatch head removal and tail padding. It also proves exact byte
retrieval for a successful empty-slot insertion or byte-equal reuse.
Its time bundle lemma covers the non-symmetry zero-time fragment with
infinite deadlines. The byte layout theorem treats the serialized
representation as input and does not establish when payload
canonicalization or primitive representation conversion is valid.

`LocalSviBody.lean` proves that translating the normalized local
program's assignment, sequencing and branch constructs into executable
control flow preserves store results. A false outer parameter guard
leaves the store intact. This proof assumes the typed scalar expression
denotations and the mapping of actual compiler AST nodes to the
normalized program. A complete formalization of those implementation
interfaces remains open.

The local SVI native regression snapshots all actor state exports before
promotion and compares them with the same exports after trial rollback.
The short-state hash regression runs the actual hash fragment on
buffers touching a protected page:

```sh
python3 tests/validate_short_state_hash.py
python3 tests/validate_local_svi_gate.py --output /path/to/new-audit
```

### Scalar operands and typed stores

`LocalSviScalars.lean` proves agreement for the normalized scalar
operand grammar, including comparisons, reads, and short-circuit
Boolean operators. It proves round trips for representable signed
8-, 16-, and 32-bit values and for Boolean bit groups, and connects those
results to the compiled local-body theorem. The source witness additionally
checks the eight Boolean coefficients extracted from the C++ template.
The native SVI test exercises a local handler with signed boundary values
and nine Boolean fields spanning two bytes, and checks both the saved data
and the result of the active branch.

The proof is for the normalized fragment under the stated scalar
representation. It does not mechanize Java AST name/type resolution,
host C++ conversions outside the representable range, or the remaining
journal candidates.

### Certificates over completed native graph exports

`NativeGraphCertificate.lean` checks a discovery order, closure under
exported edges, legal labeled edges of the journal graph, and equal sets
of reachable observation labels. A proved theorem turns a successful
check into reachability equivalence for every predicate on those
observations. The observation key includes actor store fields, atomic
propositions, and deadlock status. The state identity key also includes
the complete exported queues.

`tests/certify_native_svi_graph.py` generates two native executables per
case and instruments generated copies to record deadlocks and drain
the worklist. Each export must match the completed expansion log.
A run that stops on an assertion, overflow, or other error is rejected.
The witness concerns the finite exported graphs. It assumes correctness
of state export and completeness of the unreduced generator, and does
not verify the Java/C++ implementation for other models.

From the model-checker root, generate a witness and a label legend:

```sh
python3 tests/certify_native_svi_graph.py --output /path/to/new-audit
```

With `CondFragment.olean` already in the proof cache, from `tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/NativeGraphCertificate.olean" NativeGraphCertificate.lean
LEAN_PATH="$proof_cache" lean /path/to/new-audit/localCertificate.lean
LEAN_PATH="$proof_cache" lean /path/to/new-audit/scalarsCertificate.lean
```

### Action sets and explicit fault outcomes

`PorActionSets.lean` proves that choosing a persistent set of actions
preserves reachability of a fixed error predicate. Retaining every
outcome of a selected action matters. The first chosen member of an
error trace can vary by trace. The proof uses the same bounded-rank
argument as the singleton policy.

The separate `--errors` audit mode uses fixed deterministic, untimed
fixtures with handler exceptions. It checks the uninstrumented verdicts
first. Generated audit copies record the action and each thrown
`AssertionFailedException` or `QueueOverflowException` as a terminal
outcome. If a partial trial throws, the audit restores the source,
rejects the trial and fully expands that state. It records fault edges
during full expansion and restores the source to explore other outcomes.
The combined fixture checks that a failed trial cannot suppress another
fault at the same state. The
`recorded_assertion` and `recorded_overflow` theorems check reachability
of those explicit observations in both exported graphs. This mode does
not certify arbitrary native code, nondeterministic exception recovery,
or the completeness of the unreduced generator.

```sh
python3 tests/certify_native_svi_graph.py --errors --output /path/to/new-audit
```

Check the generated `assertionCertificate.lean`, `overflowCertificate.lean`,
and `bothCertificate.lean` using the proof cache from above.

### Decision certificates for native POR

`FinitePorPolicy.lean` checks, for each partial choice, the closure of
its avoidance region, continued enablement, backward commutation,
unchanged observations, coverage of every selected outcome, and a
decreasing rank. It checks full expansion at each full decision.
Successful checking produces the hypotheses of the general action-set
POR theorem. Unvisited vertices get full expansion solely to define
the policy on the whole finite graph. Closure of the native searched
graph proves that those added edges cannot affect the result.

The extraction script compares committed native trial/fallback edges
with an exhausted PO-off graph and groups identical enabled frames by
actor, sender, payload and exported metadata. For its unprioritized
untimed fixtures the generated witness checks that each distinct ready
frame has an exported outcome. It proves preservation for predicates on
the exported store and state propositions. These checks do not prove
that export or the unreduced generator implements every Rebeca handler
outcome on arbitrary inputs. The fault and deadlock audits remain
separate certificates.

From the model-checker root:

```sh
python3 tests/certify_native_por_policy.py --output /path/to/new-audit
```

With `CondFragment.olean`, `PorSafety.olean`, and `PorActionSets.olean`
already built, from `tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/FinitePorPolicy.olean" FinitePorPolicy.lean
LEAN_PATH="$proof_cache" lean /path/to/new-audit/localPolicy.lean
LEAN_PATH="$proof_cache" lean /path/to/new-audit/scalarsPolicy.lean
```

### Independent expansion semantics for the 7/9 fixture

`ExpansionReference.lean` defines a separate untimed step relation for
`ExpansionCoverage.rebeca`: each indexed Worker dispatch removes
exactly that frame, uses the selected payload, and returns both offsets
0 and 1; Spinner toggles while replacing its tick. Lean proves the
reference enumerator equivalent to this relation. The generated witness
checks exact sets of outcomes per exported full state and that the
exported full states are exactly the reachable reference states. For
each committed journal decision it checks all reference outcomes of
its selected frame keys. The full graph distinguishes queue slots;
the journal keys identify identical promoted frames with identical
remainder queues. The native report counts 99 full and 64 journal
transitions, including trial work on the journal side.

Generate the execution witness from the model-checker root:

```sh
python3 tests/compare_expansion_reference.py --output /path/to/new-audit
```

With `CondFragment.olean` and `ExpansionCoverage.olean` in the proof cache,
from `tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/ExpansionReference.olean" ExpansionReference.lean
LEAN_PATH="$proof_cache" lean /path/to/new-audit/ExpansionExecution.lean
```

The semantics is independent of native graph export and specific to
the fixture. It does not establish semantic completeness for other
Rebeca programs.

### General untimed full expansion

`UntimedFullExpansion.lean` proves that its enumerator returns exactly
every semantic outcome of every enabled dispatch. The bounded set of
actors, actor priorities, the equal-priority prefix of each queue, and
the atomic, finite command tree are explicit. The command semantics
includes assignments, sends, assertions, sequencing, conditionals and
nondeterministic choice. A dispatch promotes its selected frame,
retains it while the handler runs, and removes it after successful
execution. Thus overflow is checked before removing that frame.
`completed_full_exact` proves reachability and fault completeness when
the full worklist is closed and all visited states and fault reports
are witnessed by legal transitions.

`UntimedExpansionFixture.lean` also applies that general semantics to
the 7/9 fixture. When building the witness described above, compile
`UntimedFullExpansion.olean` and `UntimedExpansionFixture.olean` in the
same proof cache after `ExpansionReference.olean`. The witness compares
the general model to every exported full-state row. Run the same audit
with `--choices duplicates` to replace `?(0, 1)` with `?(0, 0, 1)`.
The native translator now advances an indexed choice instead of
advancing by value. Both variants have the same outcome sets although
the duplicate variant enumerates additional branches.

The theorem is about the modeled finite untimed fragment and completed
reference exploration. An arbitrary native program still needs a
translation and worklist correspondence proof. The reference leaves
pure scalar evaluation and the precise queue insertion order to the model.

### Native scheduler and indexed replay boundary

`UntimedNativeBridge.lean` proves that the two-pass actor selection and
bounded prefix scan match `readySlots` when pending frames have the same
arrival time, queues are packed within capacity, and the initial priority
sentinel bounds the actor priorities. It also proves exact enumeration
for one indexed nondeterministic site and models the untimed insertion
swaps, including preserving the running head on a self-send.

The source witness checks specific Java/C++ template shapes and extracts
the three counter initial values. It is not a verifier for arbitrary
Java or C++. The theorem `native_expansion_exact` additionally requires
the native replay for each slot to produce the semantic outcome set.
Multi-site replay, whole-handler compilation, and native state
restoration for arbitrary inputs remain implementation obligations.
The completed-without-fault theorem describes a fault-free completed
worklist. A native first-error report does not imply enumeration of
other reachable faults.

From the model-checker root:

```sh
python3 tests/check_untimed_native_source.py --output /path/to/NativeLoopWitness.lean
```

With `CondFragment.olean`, `ExpansionCoverage.olean`, and
`UntimedFullExpansion.olean` already built in the same cache, from
`tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/UntimedNativeBridge.olean" UntimedNativeBridge.lean
LEAN_PATH="$proof_cache" lean /path/to/NativeLoopWitness.lean
```

### Handler choice trees and replay

`UntimedHandlerReplay.lean` proves that replay of a finite choice tree
produces exactly its relational outcomes. Sequencing can graft a
continuation that depends on a previous choice and can have a different
set of active sites. The carry lemma models the generated reverse
sweep, and the handler theorem connects the model to the untimed
command semantics, including faults. The saved-word theorem reuses the
fixed-width byte layout round trip.

`compare_handler_replay.py` compares a generated untimed conditional
handler with the Lean reference. It checks all five index combinations
of its nested choices, checks a saved state export before and after each
dispatch, and emits exact outcome-set checks for the full execution and
for the journal's selected frame groups. The fixture makes a branch
depend on the previous store, so a replay from a mutated source can
change the result. The sample contains successful dispatches. Native
first-error behavior remains separate from an exhaustive all-fault audit.

```sh
python3 tests/compare_handler_replay.py --output /path/to/new-audit
```

With the previously documented dependencies in the proof cache, from
`tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/UntimedHandlerReplay.olean" UntimedHandlerReplay.lean
LEAN_PATH="$proof_cache" lean -o "$proof_cache/UntimedReplayFixture.olean" UntimedReplayFixture.lean
LEAN_PATH="$proof_cache" lean /path/to/new-audit/NestedReplayExecution.lean
```

The formal command compiler begins at the normalized untimed AST. Its
agreement with parsing, type conversion, and the native heap for every
accepted Java/C++ input is not proved by the fixture witness.

### Typed Java handler AST

`HandlerAstAudit.java` reads the typed AST for `Worker.choose` from the
same source file passed to the C++ generator. Its supported fragment
covers actor-local integer fields and parameters, scalar literals and
literal choices, addition and comparisons, assignments, conditionals,
and single-argument assertions. Unsupported nodes cause extraction to
fail. The reference reports signed integer overflow as a rejected
evaluation. This report is a validation result and carries no claim
about overflowing native C++ execution.

`ScalarHandlerAst.lean` proves that the interpreters enumerate exactly
the relational results of normalized expressions and statements. The second witness,
`TypedAstReplayExecution.lean`, compares the outcome sets obtained from
the compiler's exported body to those recorded by generated C++,
both for full dispatch and for the selected journal groups. This checks
the fixture's projected states. General correctness of Java
normalization, native arithmetic and storage, and unhandled AST
constructs remains open.

From `tests/lean`, after generating and checking the previous witness:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/ScalarHandlerAst.olean" ScalarHandlerAst.lean
LEAN_PATH="$proof_cache" lean -o "$proof_cache/ScalarAstReplayFixture.olean" ScalarAstReplayFixture.lean
audit=/path/to/new-audit
LEAN_PATH="$proof_cache" lean --root="$audit" -o "$proof_cache/NestedReplayExecution.olean" "$audit/NestedReplayExecution.lean"
LEAN_PATH="$proof_cache" lean --root="$audit" "$audit/TypedAstReplayExecution.lean"
```

### Scalar replay and first-error reporting

`ScalarNativeRefinement.lean` proves that replay of the compiled choice
tree for any normalized scalar handler produces exactly its relational
outcomes. On a fixed-width snapshot, the byte round trip preserves the
arguments and store used for that execution. The carry theorem identifies
the first active cursor that can advance and the exhausted cursors that
reset before it.

The generated checker stops at the first assertion. For executions in
the defined integer domain, the first-error model reports an assertion
exactly when the selected handler has an assertion outcome. Full outcome
coverage holds when the handler has no assertion outcome. The audit
checks both choice orders in full and journal execution, using the typed
AST from the same source passed to the generator. It records cursor
attempts, the normal result when executed, and the assertion report.

```sh
python3 tests/check_scalar_first_error.py --output /path/to/first-error-audit
```

With `ScalarHandlerAst.olean` and `UntimedHandlerReplay.olean` in the
proof cache, from `tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/ScalarNativeRefinement.olean" ScalarNativeRefinement.lean
LEAN_PATH="$proof_cache" lean /path/to/first-error-audit/ScalarFirstErrorExecution.lean
```

The general theorems use the normalized AST and the reference snapshot
format. Correspondence of the Java emitter, native operand evaluation,
and runtime layout to those definitions for every input remains open.

### Checking generated scalar code and restoring a selected slot

`check_scalar_cpp_translation.py` compares a typed handler AST with
the actual generated atomic FTTS C++ before instrumentation. It checks
field and parameter references, literal alternatives and value-preserving
casts, choice cursor order and widths, both integer argument readers,
field and queue copy layouts, and message promotion. The nested-replay
and first-error audits run this validation for the full and journal
generators before compiling the native witnesses. To validate a generated
handler separately:

```sh
python3 tests/check_scalar_cpp_translation.py generated-directory handler-ast.json Worker choose
```

`ScalarSnapshot.lean` proves that lookup of a saved state, parsing of
separate fixed-width columns, promotion at an arbitrary valid index, and
decoding successive signed integers recover the original fields and
arguments for replay. The statement covers any number of integer fields
and parameters, including zero, and allows payload padding. It assumes
the queue row and store use the reference four-byte little-endian layout
and a successful immutable table access. The handler replay semantics
require that signed arithmetic stays in range.

The Python source check accepts the audited, non-symmetry atomic code
shape and rejects unexpected syntax. It compares specific generated
outputs. A universal proof that every supported source is emitted in
that shape, and that C++ compilation and native storage implement the
reference for every build, remains separate.

### Lean certificates for generated scalar handlers

`ScalarTranslationCertificate.lean` checks the compiler's typed body
against the body independently parsed from generated C++. Its verified
normalization flattens sequencing and removes empty statements while
preserving guards, branch order and nondeterministic alternatives.
Acceptance implies equality of the ordered reference results for
**all** initial fields and arguments. The main theorem composes this
equality with the immutable snapshot and arbitrary-slot replay theorem.
The first-assertion corollary assumes all attempted arithmetic is in
the defined integer domain.

The nested replay and first-error scripts generate
`ScalarTranslationExecution.lean` and the adjacent raw C++ inputs
before instrumentation. `ScalarCppText.lean` scans the raw source,
ignores comments and quoted literals while searching for the definition,
and checks the exact token sequence of the selected definition against
a rendering of the proposed witness. That rendering includes the
signature, casts, choice indices, reverse carry and return. The theorem
`checked_handler_segment` exposes the matched token segment. Python
proposes the witness. Lean validates it against the raw file.

For a separate native directory, add
`--certificate /path/to/ScalarTranslationExecution.lean` to the source
validation command above. Keep the emitted `.cpp` files next to the Lean
certificate. With `ScalarSnapshot.olean` in the proof cache, from
`tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/ScalarTranslationCertificate.olean" ScalarTranslationCertificate.lean
LEAN_PATH="$proof_cache" lean -o "$proof_cache/ScalarCppText.olean" ScalarCppText.lean
LEAN_PATH="$proof_cache" lean /path/to/ScalarTranslationExecution.lean
```

The concrete source scan uses `native_decide`, which relies on Lean's
native compiler. The AST comparison uses kernel `decide`, and the
general semantic theorems use neither the Python parser nor native
evaluation. This checks a restricted generated dialect under its
normal preprocessor configuration. Native C++ preprocessing and compilation, queue-layout extraction, and
correspondence of the native scheduler to the reference remain outside
the certificate.

### Checking the original Rebeca handler

`ScalarRebecaSource.lean` locates the named class and handler in the
original Rebeca text and independently parses integer field and
parameter declarations, scalar expressions, literal choices,
conditionals, assertions and assignments. The generated pair of
certificates now compares this parse with the Java AST and checks the raw
C++ as above. The theorem `accepted_restored_source_exact` relates the
independently parsed source to replay from any selected queue slot in
the verified snapshot model. This validates the extracted handler for
each accepted certificate.

Include the original Rebeca file with `--rebeca /path/to/Model.rebeca`
when invoking the standalone checker. Keep the emitted `.rebeca` and
`.cpp` files next to the certificate. With `ScalarCppText.olean` already
built, use:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/ScalarRebecaSource.olean" ScalarRebecaSource.lean
LEAN_PATH="$proof_cache" lean /path/to/ScalarTranslationExecution.lean
```

The parser describes the supported fragment. This certificate does
not prove the entire Java frontend or that the native checker always
implements the snapshot and replay models. Native arithmetic must
respect the defined integer domain. For example, an unguarded C++
addition of one to the maximum signed 32-bit integer can have undefined
behavior even when the source and emitted text pass validation.

### Checking the defined integer domain

`ScalarIntegerRanges.lean` checks signed 32-bit bounds for every
intermediate expression. It propagates ranges through assignment and
sequencing and joins both conditional branches. Choice bounds include
every literal alternative. The analysis is conservative and may reject
a handler whose unsafe branch is infeasible.

`checked_handler_no_rejection` proves that successful inference
rules out the reference arithmetic rejection for every input covered
by the supplied ranges. The inferred fields also cover all normal
outputs. `checked_add_int32` connects an accepted sum to the signed
32-bit model, and `bounded_source_reports_assertion` combines the range
check with the source and C++ text certificate and first-error
semantics. The caller supplies bounds that cover actual reachable
dispatches. Native execution, ABI, and scheduler correspondence
remain separate obligations.

With `ScalarRebecaSource.olean` already built, run from `tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/ScalarIntegerRanges.olean" ScalarIntegerRanges.lean
```

### Reachable ranges for the two-message Worker fixture

`WorkerReachableRanges.lean` connects checked handler ranges to reachability
in the existing scalar replay fixture. From `([7, 9], 0, false)`, the
Worker queue contains at most two messages with payloads in `[7, 9]`,
and `value + 39 * queue.length ≤ 78`. Every Worker dispatch
erases the chosen queue entry. Spinner dispatches preserve the Worker
queue and field. The invariant is inductive for every successful path,
and the separate dispatch theorem excludes arithmetic rejection before
successors are projected.

For this fixture, the two arithmetic certificates are `check body 0 39`
and `check body 39 78`. The desktop example reads and checks the actual
handler emitted by the nested-replay audit. This argument uses the
fixture's initial state and dispatch relation. Native search and
storage correspondence are separate proof obligations.

With `ScalarIntegerRanges.olean` and `ScalarAstReplayFixture.olean` in
the proof cache, from `tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/WorkerReachableRanges.olean" WorkerReachableRanges.lean
```

### Full search worklist and the first-fault verdict

`NativeFullSearch.lean` models the no-POR loop without reference to a
benchmark. `slot_loop_exact` gives the ordered results up through the
first fault when the per-attempt successor and continuation flag agree
with the reference. Each attempt gets the restored source and the same
slot promotion.

`full_native_terminal` composes the existing scheduler and replay
lemmas with an inductive worklist proof. Taking states in any order is
permitted. An implementation may omit duplicate insertions when an
equal state is already open or processed. The theorem shows that an
empty worklist after successful processing excludes all reachable
assertion and queue-overflow faults, and a reported fault is reachable.
It applies to terminating runs. It does not assume exhaustive
enumeration after a fault.

The implementation obligations are to relate the executed C++ steps
to this worklist, verify native state identity and snapshot restoration,
and relate the native handler results and continuation flag to the
reference on every reachable dispatch. The existing source audit is a
structural check of the emitted loop. Deadlock and other native exit
conditions are outside this verdict theorem.

With `UntimedHandlerReplay.olean` already built, from `tests/lean`:

```sh
LEAN_PATH="$proof_cache" lean -o "$proof_cache/NativeFullSearch.olean" NativeFullSearch.lean
```

### Native table, cursor arithmetic and deadlock

`NativeRuntimeRefinement.lean` models the C++ linear-probe branches.
`probe_roundtrip` proves that a successful lookup and save preserve
the packed snapshot, including through a collision. For two occupied
references in the same table, a shared index implies equal decoded
states. Equal bytes are reused when the matching slot is preceded only
by occupied unequal slots on the probe path.

`cpp_carry_exact` relates the reverse scan of used sites, signed
32-bit increments, resets and continuation to the abstract carry
operation. It assumes the active cursor indices are in range and
their widths fit in a signed int. This is a per-iteration result.

The FTTS initial search now checks queue occupancy and reports a
deadlock for empty initial queues. The checks for initial occupancy
and for the sentinel after dispatch are related to empty reference
queues. The post-dispatch theorem requires real pending times below
the sentinel. The completion theorem rules out a reachable drained
state when the initial check and all processed successor checks pass.

The structural source audit checks the relevant template fragments.
The Lean theorems leave native buffer layout and byte equality,
probe-path invariants for the real allocated tables and time bundles,
and the correspondence of dynamically visited choice sites as
implementation obligations.

With a rebuilt generator, run the generated C++ regression with
`python3 tests/check_native_initial_deadlock.py --output /path/to/audit`.
Use `--rmc-jar` to select a particular build.

### Local table invariants and repeated choice sites

`NativeRuntimeInvariants.lean` proves the local table invariant starting
with the empty table. Each successful store preserves old bytes and the
probe path to every occupied cell. Consequently a saved snapshot can
still be decoded after any later successful stores, and two indices in
that table are equal exactly when the two fixed-layout snapshots are
equal. The proof also covers wraparound and a full unsuccessful probe.
The native-side obligations are that the generated serializer writes
exactly that fixed layout and that the actual buffer, copies, comparisons
and table accesses refine these byte sequences. This result concerns the
local table and does not identify full FTTS states including time bundles.

The cursor theorem relates signed carry to the ordered pending subtrees
of the reference tree when each dynamically pending choice has its own
frame. It preserves list order and duplicate outcomes. The current
translator gives each syntactic choice site one counter. A loop can
evaluate the same site twice with the same counter. The theorem
`repeated_static_site_misses_reference_choice` proves that the mixed
outcome is absent from this protocol and present in the reference tree.

The current ordinary Core/FTTS translator emits a dynamic path for
handlers containing a loop. It records each execution of a choice at
its actual depth. A new depth starts at zero. On return the runtime
advances the deepest remaining choice and drops the exhausted suffix.
The straight-line protocol used by the scalar certificates remains in
use for handlers without loops. The weighted, trace and TTS resume
protocols are outside this change.

`NativeDynamicReplay.lean` proves that popping and incrementing the
recorded cursor suffix selects the next sibling in the reference
choice tree, and that the reference replay order preserves multiplicity
for arbitrary finite trees. The native regression checks exact outcome
order for a repeated site and for branch-dependent depth. It also checks
that the formerly missed assertion is reported.

The memory theorems give fixed-layout buffer equality and recovery after
arbitrary later successful interning operations, including zero-initialized
padding. The clock bundle theorems give recovery of the active time columns
by the stored shift, preserve earlier bundle indices on append, and prove
that the C++ sentinel comparison distinguishes finite and infinite
deadlines. At zero shift, equal clocks and matching active columns give
equal time frames. The runtime source audit checks the corresponding
buffer and time-bundle operations.

The remaining native refinement obligations are to establish the emitted
field layout, bounds and object representation for every admitted
model, and to show that every compiled handler reaches the reference
choice-tree leaf claimed by its dynamic path. The source audit checks
structure and the native tests check concrete executions. Neither supplies
a semantics for arbitrary emitted C++.

```sh
python3 tests/check_native_repeated_choice.py --rmc-jar /path/to/rmc.jar \
  --output /path/to/audit
```

### Handler attempts and inherited payload bounds

`NativeHandlerConformance.lean` models the executable selection of a
leaf from a saved cursor path. Each completed attempt follows its
recorded path, and the set of all represented attempts is exactly the
set of reference leaves. The scalar theorem composes this result with
the independent source check, restoration of the selected queue row,
and evaluation of the complete checked handler. The range-checked
version excludes rejected scalar arithmetic.

The layout results bound both queue headers, all in-range payload rows,
and each store-field copy. The payload-row allocation includes methods
from all ancestors. The Lean checker can also inspect the exact scalar
store-field encoder and decoder token sequences in generated actor C++.
These theorems use the recorded allocation sizes and the fixed-width
scalar ABI. The checked handler language and byte operations here cover
the modeled fragment. A proof that every accepted Java input and
generated C++ execution implement that fragment's contracts remains open.

The inherited-dispatch regression runs both ordinary Core and FTTS
under UBSan.

### Checked signed-int addition

The translator emits the checked helper for binary `+` with type
`int`. The list initializer evaluates the left operand before the
right. The helper adds in 64 bits, checks the signed 32-bit range,
and narrows only on success. A fault produces the `integer overflow`
verdict and includes the handler in the trace when it occurs during
dispatch. The scalar source checker recognizes this emitted form and
checks the helper body.

`NativeCheckedIntAdd.lean` proves that the widened sum is exact for all
pairs of signed 32-bit operands. The helper returns the reference sum
when it fits and reports overflow exactly when `checkedInt` rejects it.
This result covers binary addition. It leaves other arithmetic
operations and end-to-end refinement of arbitrary emitted C++ open.

```sh
python3 tests/check_native_int_overflow.py --output /path/to/audit
```

### Checked integer operations

The same runtime now checks subtraction, multiplication, division,
remainder, shifts, integer negation and increment/decrement. Compound
integer assignments save the destination and old value once and write
the result only after the checked calculation succeeds. Prefix returns
the new value, postfix returns the old one. Division and remainder
truncate the quotient toward zero. Signed right shift rounds toward
negative infinity. Left shift is checked multiplication by a power of
two. Zero divisors and shift counts outside 0 through 31 report
`invalid integer operation`. Bitwise operations and comparisons do
not use an arithmetic overflow check.

`NativeCheckedIntOps.lean` proves the wide results fit the 64-bit
intermediate, the exact checked result or fault for all pairs of
signed 32-bit operands, prefix/postfix update semantics, and
composition for nested arithmetic expressions. The native diagnostic
checks the emitted helper bodies and runs the generated C++ under
UBSan. The current proof does not connect every generated C++ handler
to that expression semantics or establish all concrete buffer bounds.

### Checked floating-to-integer conversion and empty storage

The generator checks explicit casts from `float` or `double` to
`byte`, `short`, or `int`. The helper compares against the
destination's minimum minus one and maximum plus one using open
bounds. This admits finite values whose truncation toward zero fits.
NaN, both infinities, and finite results outside the destination range
raise the integer overflow report. The generated ABI uses signed
8-bit byte, signed 16-bit short, signed 32-bit int, and IEEE binary32
and binary64.

`NativeCheckedFloatCast.lean` proves exact truncation and fault
agreement for all three widths. It also composes the conversion with
choice replay and an IEEE little-endian parameter decoded from a
restored queue row, given the saved row and an in-bounds field offset.

`NativeEmptyStorage.lean` proves usable address bounds for the physical
sentinel of an empty logical range. A zero-capacity queue is still
logically empty. The checker reports queue overflow before writing an
attempted message. Logical snapshot length and hashing ignore the
storage sentinel.

```sh
python3 tests/check_native_float_cast.py --output /path/to/cast-audit
python3 tests/check_native_initial_deadlock.py --output /path/to/queue-audit
```

### 32-bit message IDs

The runtime queues messages as 32-bit words and stores their four
little-endian bytes in snapshots. Zero is reserved for an empty slot.
The sender column follows the widened message column. Both the normal
and symmetry serializers, the selected-slot swaps, and the ARIA
metadata lookups use the full ID. Hashing uses the new snapshot length
computed by the generator. The queue format is internal to fresh
checker runs.

`NativeMessageIds.lean` proves the byte encoding round trip, offset
layout and snapshot recovery, preservation of distinct IDs, and
dispatch to the registered handler after slot promotion. The recovered
payload theorem also composes the widened layout with checked floating
point conversion.

```sh
python3 tests/check_native_message_ids.py --output /path/to/id-audit
```

To exercise the JSON importer on the same model, pass `--erdg-jar`.
### 32-bit actor IDs

The checker uses the full registry index for `self`, known rebecs,
queued senders and symmetry permutations. A sender occupies four
little-endian bytes per queue slot. The all-ones actor ID represents
a message supplied by the model and resolves to no sender. Actor 0
is a valid sender. Core DFS uses signed scheduler indices to represent
both actor indices and its internal −1 marker.

The Lean theorems cover every in-bounds registry index, the initial
sender marker, the two ID columns and sender recovery after interning
and slot promotion. The native check sends messages between actors 255
and 256 and checks the final handler and the counterexample's senders.

```sh
python3 tests/check_native_actor_ids.py --output /path/to/actor-id-audit
```

The universal refinement still requires a connection between the
generated Java/C++ code and the reference semantics for all supported
handler bodies, memory accesses and inputs.

### From native expansion to a checked journal verdict

`JournalProofChain.lean` puts nonreturning dispatches and drained queues
on explicit terminal edges. Its observations cover assertion failures,
queue overflows and empty-queue deadlocks in the untimed reference. The
closed-worklist theorem requires the checked policy to preserve the error
category being reported. Traversal order and the identity of the first
reported fault may differ between full and reduced exploration.

`native_journal_observations_exact` composes checked slot expansion,
snapshot restoration and capacity bounds with the reduction theorem.
`finite_certificate_observations_exact` uses the finite decision
checker. It additionally requires a graph correspondence that includes
and reflects every native outgoing edge at reachable states and preserves
the observation labels. A decision checker alone cannot detect an omitted
native outcome. `JournalProofChainFixture.lean` exercises all three
observations and checks this composition on a finite initial-deadlock
certificate.

To build and run the fixture after the existing reference dependencies
are compiled into `$proof_cache`:

```sh
cd tests/lean
LEAN_PATH="$proof_cache" lean -o "$proof_cache/PorActionSets.olean" PorActionSets.lean
LEAN_PATH="$proof_cache" lean -o "$proof_cache/FinitePorPolicy.olean" FinitePorPolicy.lean
LEAN_PATH="$proof_cache" lean -o "$proof_cache/JournalProofChain.olean" JournalProofChain.lean
LEAN_PATH="$proof_cache" lean JournalProofChainFixture.lean
```

The remaining implementation obligations are refinement of the actual
Java compiler/exporter and all emitted C++ handlers, and an implementation
proof that native graph export and every journal decision establish the
correspondence and policy premises. Native certificate tests exercise
specific models. The timed composition below adds integer and clock faults to the observation graph.


### Fault-aware FTTS dispatch and journal observations

`TimedJournalProof.lean` lifts checked signed arithmetic and floating-point
casts, checked sends, and the deadline test into one graph. The graph
distinguishes arithmetic overflow, clock overflow when computing a send
arrival or deadline, an expired deadline at dispatch, and the previously
modeled assertion, queue and deadlock observations. Dispatch exactly at
the deadline is permitted. The native XML currently reports clock
arithmetic overflow using the same result string as integer overflow.

`checked_journal_observations_exact` composes the checked full rows and
a reduction policy with reference fault reachability. It needs the
initial state in the listed rows, closure under successful dispatches,
and equality of all row entries including faults. The scheduler
candidates are supplied to this model. Universal correspondence of
Java AST extraction and generated C++ scheduling, memory, full rows,
and journal decisions remains an implementation proof obligation.
The native verifier stops at the first fault. Its ordinary report
therefore does not provide complete rows on faulting inputs.

After compiling the imports into the Lean proof cache, compile
`TimedJournalProof.lean` and run `TimedJournalProofFixture.lean`.
The fixture checks the deadline boundary and rejects rows missing a
numeric or deadline fault. To run the generated Java/C++ controls
with UBSan, build the ARIA and RMC JARs and run from the RMC directory:

```sh
python3 tests/check_native_timed_faults.py --output /path/to/timed-fault-audit
```


### Complete FTTS fault audit

Generate the separate audit checker with the normal RMC JAR:

```sh
java -jar target/rmc-2.14.jar -s model.rebeca -e TIMED_REBECA -v 2.3   --aria-fault-audit -o audit-output
cd audit-output
c++ -std=c++11 -pthread -O2 *.cpp -o audit
./audit > report.xml 2> audit.log
```

The audit uses full expansion with safety checks and original actor IDs.
FTTS records absolute time in state identity because shifting a clock
can change whether a subsequent int32 addition overflows. A queued
message arriving at `MAX_TIME` is still a real dispatch. The regression
checks these boundaries in ordinary full search and with ARIA as well. It emits queue
slot identities, all handler attempts and their outcomes, startup
faults and drained-queue deadlocks. It restores the source state before
the next attempt. An exception in a nondeterministic handler ends one
attempt and advances the choice prefix reached by that attempt.
`FTTS_AUDIT COMPLETE` and the XML result `audit completed` indicate
that the worklist drained. Model faults are reported as separate log
entries. The audit does not produce a satisfaction verdict.

Run the native regression from the RMC directory:

```sh
python3 tests/check_native_fault_audit.py --output /path/to/audit-regression
```

With the preceding imports built in `$proof_cache`, check the Lean
certificate and the runtime evidence for the independently modeled fixtures:

```sh
cd tests/lean
export LEAN_PATH="$proof_cache"
lean -o "$proof_cache/FaultAuditCertificate.olean" FaultAuditCertificate.lean
lean -o "$proof_cache/FaultAuditCertificateFixture.olean" FaultAuditCertificateFixture.lean
lean -o "$proof_cache/VerifiedJournalResult.olean" VerifiedJournalResult.lean
lean /path/to/audit-regression/late/Audit.lean
lean /path/to/audit-regression/siblings/Audit.lean
lean /path/to/audit-regression/delay/Audit.lean
lean /path/to/audit-regression/waiting-time/Audit.lean
```

`checked_dispatch_audit` compares the finite audit rows, including
fault edges, against the reference dispatch model. Acceptance requires
the initial state and checks closure under successful dispatches. Lean
proves that paths from the initial state correspond in both directions
between the checked graph and the unrestricted reference transition
relation, with exact decoding of live vertices and terminal faults.
The finite POR checker then preserves the chosen observation.
`checked_audit_safe` additionally checks a completed reduced worklist:
if its visited set contains the initial state, is closed under retained
edges and contains no rejected observation, the reference cannot reach
that observation.
Fault observations are separate from live-state observations and from
each other. The fixture includes a partial policy that preserves a
reachable fault and negative checks that detect an omitted reference
fault or a reduction that drops it.

The reference schedule, state correspondence and handler representations
are inputs to the certificate. The native audit records full C++
expansion, and does not certify the production journal's online
decisions by itself. A universal implementation theorem still requires
refinement of the Java compiler to the reference schedule and handlers,
refinement of runtime snapshot and dispatch semantics, and an
implementation proof that the online decisions meet the policy
conditions. An accepted finite certificate concerns its supplied graph.


### Scheduling priority and checked clock operations

The strongest ready priority can be weaker than the strongest priority
in the generated model. An independent send can then activate a stronger
actor and make an omitted, previously legal error path unschedulable.
The regression reproduces this with both actor priorities and global
message priorities. The fault was lost by the previous journal selection.

Before trialing a partial FTTS row, the generated checker now requires the
ready priority to equal the strongest priority in the initialized
scheduler tables, including inactive actors or message servers. Otherwise
the worklist performs full expansion. The restriction can increase the
state count for priority-bearing models. Static JSON candidate ordering
still orders candidates that pass the runtime checks.

`SchedulingPriorityGate.lean` proves that a persistent set at the global
priority floor stays persistent under priority filtering. In particular,
commuting an omitted step across a selected one preserves eligibility.
The theorem takes persistence in the underlying transition system and
coverage of the priority table as premises. The composition also requires
retained-edge coverage and a cycle rank. It does not verify arbitrary
Java AST extraction, native execution, or those other premises for each
existing online candidate.

The translator widens and checks `delay` arithmetic, and dispatch checks
the difference used to prepare `currentMessageWaitingTime`. Both surface
clock overflow in the audit and integer overflow in the normal XML
report. `TimedJournalProof.lean` now includes both operations in its handler
equality theorem. The delay and waiting-time audits provide actual generated rows to the
Lean checker, including the expected terminal clock faults.

```sh
python3 tests/check_priority_floor.py --output /path/to/priority-regression
python3 tests/check_native_timed_faults.py --output /path/to/timed-regression
```


### Checking the emitted send handler and the native POR commit records

`NativeSendText.lean` checks the complete generated C++ definition for
the supported straight-line self-send handlers. It verifies the receiver,
sender ID expression, argument and timing order, and return sequence.
The original model text independently checks the Java AST projection.
The resulting theorem holds for any accepted definition in the fragment
and any state and clock values satisfying the reference model's premises.
The runtime audit checks the generated handler's sender, payload bytes,
and queue effect. Negative tests reject changes to the receiver, sender,
argument order, or handler body. The lexical proof concerns the emitted
definition. General C++ preprocessing, dispatch, and memory semantics
are outside this check.

When built with `POR_DIAGNOSTICS`, C++ now writes a `POR_COMMIT` record
after each accepted partial expansion. It records which actor and queue
slots were retained and all committed successor identifiers. The audit
decodes these records independently of the trial events and exported graph.
`OnlineCommitCertificate.lean` checks that both sources give the same
choices and targets. It verifies a strictly decreasing rank on committed
partial edges. The existing policy checker separately checks the
persistence and coverage conditions for the finite exported graph.
Missing commit records, missing targets and changed choices are rejected.

Rebuild the RMC JAR. With `$proof_cache` containing the compiled imports,
compile `NativeSendText.lean` and `OnlineCommitCertificate.lean` into that
cache, then run from the RMC directory:

```sh
export LEAN_PATH="$proof_cache"
python3 tests/check_send_ast_export.py --output /path/to/send-audit   --jar target/rmc-2.14.jar --lean "$(command -v lean)"
python3 tests/certify_native_por_policy.py --output /path/to/por-audit
lean /path/to/por-audit/localPolicy.lean
lean /path/to/por-audit/scalarsPolicy.lean
```

This checks concrete emitted artifacts and proves the consequences of
acceptance without assuming that all Java ASTs, generated C++ programs,
or production journal decisions admit those certificates.


### Selecting a verified result

`VerifiedJournalResult.lean` checks the emitted full rows against the
reference expansion before returning any graph. It accepts a proposed
journal graph only when its worklist is closed, its recorded commits
match the selected actions and retained targets, and its finite POR
policy passes. Unvisited rows are completed with full expansion inside
the policy proof and remain unreachable in the returned journal graph.
An invalid journal proposal returns the checked full graph. An
incomplete or inconsistent full expansion is rejected entirely.

`verified_dispatch_result_exact` proves observation preservation for
every graph returned by this checker. The checker is exercised against
real native fault-audit rows and by a separate partial-policy fixture.
Native graph capture and reference-model extraction remain inputs, and
the checker is not invoked by the production journal search.

### Journal benchmark source fragment

The opt-in `--journal-fragment` gate checks the typed compiler AST before
generating C++. Use Rebeca 2.3 and the timed extension's FTTS backend.
The source language in this mode has no explicit timing or clock reads.
Scheduling priorities and inline assertions are supported. External
properties require separate semantics.

```sh
java -jar target/rmc-2.14.jar -s ../ARIA/benchmarks/SlotGuard.rebeca \
  -e TIMED_REBECA -v 2.3 --aria --journal-fragment -o generated
python3 tests/check_journal_fragment.py --output /path/to/fragment-checks
```

The fragment permits a static set of concrete actors, positive-capacity
queues, statically bound known rebecs, constructors and message servers.
It includes Boolean and signed integral values, actor references,
fixed one-dimensional primitive arrays, local declarations, assignment,
conditionals, while loops, nondeterministic literal choices, and sends.
It permits scalar/reference casts and checks supported operators and
annotations on the typed AST. Inline assertions take one expression.
Assignments and int updates are standalone statements. A literal choice
may be the complete right-hand side of an assignment or initializer.
Nested effects and choice-cursor updates in guards, indices and send
arguments are rejected at admission, including forms whose evaluation
order is unspecified in generated C++.
Inheritance, synchronous methods, features, records, timed clauses,
trace generation and symmetry are outside this admission mode.

The regression covers all models in `ARIA/benchmarks`, including
`SlotGuard` with indexed updates and loops and `TicketService3` with
sender casts. It rejects timed and unsupported constructs before native
generation and tests signed overflow in indexed int updates and
arithmetic. The translator uses the element type for a fully indexed
term even when the compiler AST retains the entire array type.

`JournalZeroTime.lean` relates zero-stamped queue entries to the untimed
priority-prefix scan. It proves that the ready test, deadline dispatch and
waiting-time initialization agree at zero. This theorem uses zero-time
premises in the modeled scheduler. The AST gate enforces source
admission. Java lowering and C++ state updates still need an
implementation proof establishing the zero-time invariant, handler
semantics, and validity of each online reduction on every admitted
model.

### Runtime boundary in the journal fragment

When `--journal-fragment` is enabled, the generated FTTS checker checks
message arrival and deadline before enqueueing. It checks occupied
frames, queue density and actor clocks at initialization, after snapshot restoration,
and before storing successful successors. Snapshot offsets and the
worklist clock are checked separately. Draining the last queue leaves
the fragment's clock at zero. An invariant violation reports
`journal boundary mismatch`, distinct from a model fault or satisfaction.

`JournalRuntimeBoundary.lean` proves that a snapshot accepted by the
modeled check consists of the original zero-stamped messages, and
composes the packed-prefix invariant with the selector and deadline theorems.
Semantic correctness of restored fields, Java handler lowering,
and validity of arbitrary online POR decisions are separate obligations.
The native regression includes an ordinary deadlock and deliberately
incorrect send and restore timestamps and an invalid queue gap to exercise
the generated checks.

### Restored snapshots and partial-cycle checks

In the journal fragment the generated checker re-encodes a restored
actor and compares the whole canonical buffer against the saved buffer.
This checks the message IDs, sender IDs, payloads and field bytes
together. It catches silent changes to bytes that still have the right
width. A byte mismatch reports a journal boundary error.

Before committing any partial expansion in the fragment, the runtime
checks whether any retained successor can reach the current state in
the graph of earlier partial commits. A failed check falls back to
full expansion. The fragment enforces a single unshifted time bundle,
so this graph uses the interned state as its vertex identity.

`JournalRestoreProof.lean` proves exact restoration for the packed
layout model by injectivity, then passes the restored data to the
handler correspondence theorem. It also proves the incremental
acyclicity rule for a checked closed set of visited successors. The
finite instrumentation checks actual committed edges and decisions
for two runs in the fragment:

```sh
python3 tests/certify_native_por_policy.py --journal-fragment --output /path/to/commit-log
```

For each recorded row that passes this independent audit, Lean checks
that the native choice matches the checked row. The theorem covers
enabledness, backward commutation and preservation of the observation
along every prefix omitting the selected actions. It also checks that
the actual retained graph includes every selected successor at the
committed source. This audit uses the fully explored graph of the tested
model. It does not establish that the C++ scheduler always produces valid
choices or that native graph capture agrees with the reference semantics
for every admitted Java AST.


### Ordered evaluation and JSON dependency admission

In the journal fragment, a comparison with two potentially faulting
operands evaluates the left operand in a separate C++ declaration
before the right operand. Indexed assignment binds and checks the
destination before evaluating the right-hand side. The logical
operators still short-circuit. `JournalOrderedEvaluation.lean`
states the corresponding reference rules, proves exact agreement for
these modeled forms, and connects them to the handler continuation.

The fragment also preserves the Java AST analyzer's dependencies when
loading an external JSON table. A pair explicitly declared independent
can enter the merged table as independent only if both AST directions
agree. Unlisted real pairs remain dependent at import, and the existing
reachability and conditional rules run afterward. The same JSON can
still supply candidate priorities and conditional-action metadata.
`JournalDependencyMerge.lean` proves the no-override property of the
merge. This establishes that importing JSON cannot by itself discharge
an AST blocker. A universal proof of the underlying AST analysis,
other candidate rules, and complete native handler execution is still
needed. The native regression checks a misleading JSON claim for two
senders. Their destination handlers use an indexed read in a cast and
initializer, and a postfix update on that index. The analysis retains
the conflict and the generated verifier reports the assertion violation.


### Ready priorities and publication of fault results

The journal runtime checks registered message IDs and nondecreasing
priority in every packed pending queue. After a successful handler
attempt, the promoted head stays pinned until snapshot storage, so the
ordering check starts at its pending suffix. At initialization and
restoration it checks the entire queue. `JournalPriorityAdmission.lean`
proves that, under the checked queue invariants, the FTTS alternative
scan counts every occurrence with minimum priority in the actor.

`publishWithTranscript` in `VerifiedJournalResult.lean` checks a full
reference expansion before publishing any result. It publishes the
reduced edges with their audited commit rows, or the checked full
edges with an empty transcript. One theorem proves preservation and
reflection of each explicit fault category and validity of every
published decision. The fault-audit regressions instantiate it with
generated C++ traces and independently modeled handler schedules.

This publication checker operates on audit artifacts. The normal C++
journal search still needs a universal implementation proof, including
the construction of the reference from the real Java AST and validity
of every online candidate rule.

### Self-send normalization and action identity

The typed journal admission pass rewrites an unqualified message send
into an explicit send to `self`. It keeps the original message and its
argument AST and handles statements in constructors, blocks, branches,
and loops. The normalized AST feeds both code generation and dependency
analysis. This closes a path where Java admitted an unqualified send
and C++ generation left the receiver placeholder unresolved.

The Java ERDG send graph, capacity analysis, and passive-send metadata
use an actor/message pair as the action key. The former decimal
packing could equate actor 0's message 1001 with actor 1's message 1.
The regression exercises the actual typed AST analyzer and checks that
an empty handler cannot supply the passive-send metadata of an
asserting handler on another actor.

`JournalSelfSend.lean` proves that normalization preserves the action
inventory and every finite execution outcome, including faults, for
the modeled recursive statement forms. It also proves that the
publication check and its fault verdict are invariant under this
rewrite. The model takes leaf evaluation, guard evaluation, and
dispatch schedules as inputs. Universal correspondence of those
inputs to the rest of Java/C++ and validity of all online candidate
rules remain open.

### Native checks for inactive trials

Before a partial false-guard dispatch is interned, the journal compares
the successful C++ result with the expected packed configuration after
removing the promoted frame. The comparison covers every actor,
including fields, pending message IDs, sender IDs and payload bytes.
The ordinary journal boundary checks the zero-time bundles. A
deterministic trial with different bytes is discarded before creating
an edge, the saved state is restored, and this source is fully expanded.
An unexpected replay cursor result reports a boundary failure.

`JournalInactiveTrial.lean` proves exactness of equal native actor
buffers under the layout contract and gives the isolated-queue error
preservation theorem for policies with matching outcomes at every
omitted prefix. The production check directly covers the current
trial. Universal coverage of the omitted prefixes still depends on
the typed handler and dependency analyses. The mutation test inserts
a write in the generated inactive handler and checks equality of the
initial fallback expansion against unreduced exploration.

### Dispatch names and candidate identity

The journal backend emits case-sensitive, prefixed C++ symbols for
message IDs. Those symbols are shared by enqueue, dispatch, argument
decoding, payload comparison and return labels. The exported trace
keeps the existing uppercase label when it is unique within the
actor, and uses the original spelling when a case-folded label would
identify multiple handlers. Actor declarations that would alias a
generated filename are rejected before creating C++ files.

A journal candidate must refer to the current actor and to increasing
slot indices in the actual eligible prefix. The selected frames of a
named candidate must have its declared message ID. An actor union
covers the entire eligible actor prefix. A mismatch falls back to full
expansion before executing the candidate.

`JournalDispatchSymbols.lean` proves that the internal symbols are
injective, restored message IDs select the intended registration, and
a checked named candidate resolves the declaration associated with
its real queue occurrence. It connects the modeled dispatch table to
the audited-publication fault theorem. Handler body semantics and the
online independence and visibility obligations remain separate
premises. Native regressions exercise `run` and `RUN` with different
arguments, a handler called `max_time`, and an injected candidate
message ID mismatch.

### Transactional trials and finite handler control flow

In the journal fragment, a successful normal partial attempt prepares a
zero-time snapshot in actor-local storage. The global search does not
publish its state, edge, or worklist entry until the entire candidate
passes. If a later outcome fails, the whole batch is discarded. Legal
faults and terminal deadlocks keep the normal first-error behavior.
The two-choice regression stages a fresh successor before rejecting a
self-loop and checks the resulting graph against complete expansion.

`JournalTrialCommit.lean` proves that rejected batches contribute only
the full reference expansion. For accepted batches the theorem uses
complete selected successor coverage, an independently justified
persistent set, and a decreasing rank to preserve errors.

`JournalHandlerControl.lean` models sequencing, branching, loops, guard
faults, and fault propagation. It proves exactness against finite
reference derivations, with no fixed global loop bound. Its publication
theorem uses the budget checked for the supplied graph. The native
loop regression compares the exact order of four C++ branch attempts,
including an assertion, two successful outcomes, and numeric overflow,
against an independent Lean program.

These results still take primitive handler and guard interpretations,
and accepted candidate independence and visibility, as proof inputs.
They do not give a universal Java/C++ whole-handler implementation
theorem or establish the validity of every scheduler decision.

### Scalar guards and disjoint fault witnesses

Explicit signed byte and short casts in the journal fragment compute
the fixed-width wrapped value before converting to the C++ destination
type. The final conversion receives an in-range integer. The native
regression checks both ends of each range and short-circuit guards
whose skipped operands would divide by zero.

`JournalScalarGuards.lean` proves agreement for modeled scalar
arithmetic, signed casts, comparisons, and short-circuit Boolean
operators. It incorporates these expressions into the checked handler
control flow and the publication theorem. Reading actual stores and
extracting all Java and C++ expressions still require a correspondence
proof.

`JournalDisjointActions.lean` derives commutation and preservation of
observations of the other region for disjoint local steps. Its fault
theorem also handles an omitted transition that goes directly to an
error: a normal selected move can be replayed before that same fault.
It does not require the terminal fault state to have any outgoing
move. A concrete Lean example and a generated C++ regression check an
independent actor writing a field before a second actor's assertion
violation. The theorem requires a verified partition and a complete
set of selected outcomes; a proof connecting all journal policies to
these premises is still open.

### Fault-aware verification of a finite journal transcript

`JournalFaultAwareAudit.lean` checks the reduced proposal and its commit
transcript against an independently supplied complete reference graph.
An omitted faulting transition can pass the independence test when
moving the selected action before it preserves the same fault. The
checker introduces auxiliary self-loops at terminal fault vertices for
this test. The proof removes them from the reachability result, and
published edges never include those auxiliary loops. Successful
publication gives an iff for reachability of each exact fault category
and a proof of commutation, visibility and retained-outcome coverage
for every published commit. An invalid proposal falls back to the
checked full graph with an empty transcript.

`JournalArrayArgument.lean` connects decoding a queued integer array,
checked indexed reads and fault propagation to the handler continuation.
The generated C++ array fixture checks by-value copying, an indexed
update before the send, mutation after the send and the actual bytes
received by the second handler.

With the checker jar built and the Lean dependencies compiled on
`LEAN_PATH`, run the native audit and check its emitted proof.

```sh
python3 tests/check_fault_aware_journal.py --output /tmp/aria-fault-aware
lean -o "$proof_cache/JournalFaultAwareAudit.olean" tests/lean/JournalFaultAwareAudit.lean
lean -o "$proof_cache/JournalArrayArgument.olean" tests/lean/JournalArrayArgument.lean
lean -o "$proof_cache/JournalFaultAwareAuditFixture.olean" tests/lean/JournalFaultAwareAuditFixture.lean
lean -o "$proof_cache/JournalTranscriptProducer.olean" tests/lean/JournalTranscriptProducer.lean
lean -o "$proof_cache/JournalCycleWitness.olean" tests/lean/JournalCycleWitness.lean
lean -o "$proof_cache/JournalFaultRollback.olean" tests/lean/JournalFaultRollback.lean
lean /tmp/aria-fault-aware/NativeFaultAwareJournal.lean
```

`JournalTranscriptProducer.lean` derives the omitted-step closure and rank
from the full graph and raw commit records. When the complete reference
audit succeeds, the producer returns the independently checked reduced
graph and records or the checked full graph with an empty transcript.
Its theorem covers each exact fault and each committed reduction in the
returned result. The native regression passes the C++ decision and
edges directly to the producer, and checks rejection of an observation
change and a tampered target.

The scalar guard model includes recursively indexed integer and Boolean
arrays and checked integer negation. Its fault-aware publication theorem
composes these expression rules, handler execution, and the decision and
fault checks. Array values and dispatch schedules are supplied as inputs.

The publication theorem applies to each accepted finite input. The
ordinary C++ journal runner does not call this independent checker.
The link from all admitted real Java ASTs and C++ expressions to the
reference, and universal validity of the ordinary online policy, remain
separate obligations.

### Default local values and native policy transcripts

In journal mode, a local declaration without an initializer emits C++
value initialization. Integral locals start at zero, Boolean locals
start false, and fixed arrays receive the corresponding default in
each element. The native fault audit checks these values in a handler
before any explicit writes to them and checks the emitted declaration
syntax. `default_array_read_exact` proves the value and bounds behavior
for every array length and index in the reference model.

`certified_scalar_transcript` connects the modeled handler expression
evaluator and the transcript producer to exact fault reachability.
For the conditional local and scalar integration fixtures,
`certify_native_por_policy.py --journal-fragment` also emits
`allNativeCommitsPublished`, a check that all recorded native commits
are accepted without a fallback against the complete native baseline.
The independent reference for a source program still comes from its
modeled expansion.

### Constructor arguments and actor candidate coverage

In journal mode, the FTTS generator binds main constructor arguments to
temporaries in source order before calling the constructor.
`constructor_arguments_and_body_exact` proves agreement of the ordered
argument evaluator and the reference relation, including first-fault
propagation. `certified_constructor_arguments` connects it to transcript
publication. The native audit checks that arithmetic overflow while
building an argument is an initialization fault, before the constructor
body can fail an assertion.

Whole-actor candidates must carry the complete eligible queue prefix
even if all slots have the same message ID. The journal guard checks
this invariant before attempting the reduction. The singleton rules
require one slot with the correct nonzero message ID.
`whole_actor_covers_each_slot` and `singleton_choice_resolves` give the
corresponding Lean properties. A native regression truncates a generated
whole-actor candidate with two different payloads, then checks that
full expansion recovers the omitted assertion failure.
`certified_switch_transcript` connects modeled dispatch by handler
identity to the fault and decision guarantees for an accepted transcript.

### Online cycle witnesses

With diagnostics enabled, a journal partial commit emits a
`POR_CYCLE_COVER` row. It contains all of its retained targets and each
vertex visited by the search for a path back to the committing state.
`JournalCycleWitness.lean` checks that the set excludes the committing
state and is forward-closed in the graph of earlier commits. Lean
proves that adding the recorded targets therefore preserves
acyclicity. `certified_cycle_and_faults` combines this chronological
cycle check with the transcript producer's fault and decision
theorem. The native policy and fault regressions pass the emitted
covers to Lean.

The scalar guard model also covers indexed updates. It evaluates the
subscript and checked read before arithmetic, propagates either fault,
and changes the array only after success. The native snapshot fixture
uses prefix and postfix increments around a send.

### Running the journal auditor on JSON

`JournalAuditCLI.lean` checks a native artifact against an independently
supplied finite reference. It outputs the accepted graph, its published
commits, and the reachable fault categories. The theorem
`accepted_files_preserve_faults` is about the same input text consumed
by the command. An invalid audit exits with a nonzero status, and a
valid full fallback is marked `full`.

With the Lean dependencies compiled on `LEAN_PATH`, run:

```sh
lean --run tests/lean/JournalAuditCLI.lean reference.json native.json
```

The reference file has `initial`, `observations`, and `rows`. Row
indices are consecutive live-state indices starting at zero. Each row
contains ordered pairs of action label and encoded target. The
observation list has one entry for each row.

The native file has `full`, `online`, `seen`, `commits`, `covers`, and
`faulted`. Each edge has `source`, `action`, and `target`. Each commit
has `source`, `chosen`, and `targets`. Covers follow the commit order.
Live node IDs are twice their state indices. The fault IDs are 1 for
assertion, 3 for queue overflow, 5 for numeric overflow, 7 for division
by zero, 9 for an invalid shift, 11 for clock overflow, 13 for a missed
deadline, 15 for deadlock, and 17 for an array bounds fault. The
`initial` field uses a state index. The current checker expects the
full edge list in reference row and outcome order.

The test harness exports JSON from real C++ runs and can run a compiled
checker directly.

```sh
python3 tests/check_fault_aware_journal.py --output /tmp/aria-json-audit \
  --checker /path/to/aria-journal-check
```

The finite reference is a separate input. Source-to-reference
correspondence for the whole Java/C++ fragment remains a separate
proof obligation.

### Faults during a speculative partial expansion

When a journal partial attempt raises a modeled handler fault, the
analyzer discards the staged row, restores the source, and expands it
fully. Journal message-server choice cursors reset on exception. The
full expansion can replay the successful choices that preceded the
failed attempt. Fault-audit choice cursors continue advancing after
faults so the audit can enumerate all outcomes.

`JournalFaultRollback.lean` proves that a fault in an attempted batch
selects the complete row and that the fault-safe certificate rejects
a partial commit at a source with a recorded trial fault. The theorem
connects an accepted publication to fault reachability and validity
of the published decisions. The native regression compares ordinary
full and journal runs on a handler that succeeds on its first choice
and overflows on its second. The separate complete fault audit supplies
the reference check for both the overflow and the sibling assertion.

Compile the rollback module after the ordered evaluation, cycle witness
and trial commit modules before checking `NativeFaultAwareJournal.lean`.

### Strict certification and checked dispatch rows

Use `aria-journal-check --require-commits reference.json native.json`
to require the supplied online graph and entire commit transcript to
survive certification. A baseline fallback is a rejection in this mode
whenever it changes the proposed graph or commits.

`JournalScalarText.lean` checks the supported scalar handler grammar
against the full function body emitted by the journal backend, including
its case-sensitive return symbol. For accepted handlers, the modeled
C++ evaluation agrees with the independently parsed source for every
scalar store. The checker verifies dynamic choice widths, declarations, and the replay tail within this grammar.

`modeled_online_run_exact` composes checked dispatch rows, the reference
handler evaluator, and strict publication. It proves exact reachable
faults and validity of every original commit under the supplied row
correspondence. The native integration test emits
`NativeStrictDispatch.lean`. It reads the actual source, C++ functions
and JSON files from the same execution and checks the full chain for
the disjoint-actor fixture.

With the Lean dependencies compiled on `LEAN_PATH`, compile the CLI and
scalar-text modules to the proof cache before checking the emitted
`NativeStrictDispatch.lean`. The unmodeled handler grammar and arbitrary
runtime schedule extraction still need a separate correspondence proof.

`certifyReady` checks that all supplied ready occurrences resolve through
the handler table and that drained rows have empty ready lists.
`certified_ready_preserves_faults` combines this check with fault preservation
and the published decision obligations. The disjoint native fixture checks
this interface. Extraction of all ready occurrences from arbitrary executions
remains a separate obligation.

Journal diagnostics also emit `POR_READY_SLOT` for each occurrence in
the scheduler's eligible prefix. The single-priority native policy
fixtures compare these records against the exported queue snapshots
and require every committed slot to occur in the scheduler records.
Their generated Lean certificates check equality of the occurrence
lists alongside the existing fault-preserving publication check.

`priority_ready_exact` characterizes the minimum-priority filter for
any supplied list of ready occurrences and signed priorities within the
native sentinel bound. `certified_priority_dispatch` connects a checked
priority trace to dispatch coverage, fault preservation, and commit
validity. The NativePrioritySelection fixture compares the C++ trace
with an independently specified queue sequence and rejects a row that
selects a weaker message.

`scan_actor_queues_exact` composes the local prefix scans into the global
minimum filter for checked, zero-time queue snapshots. The equality is
on lists, preserving every tied occurrence and its order. The
NativePriorityTies fixture checks the emitted C++ ready list for two
distinct payloads at the strongest priority and a deferred actor.

`POR_READY_FRAME` records the message ID, sender, timing metadata and
payload bytes at each eligible slot. `JournalReadyFrames.lean` checks
whole ready-frame rows and connects their acceptance to dispatch and
fault preservation. NativePriorityTies verifies distinct payloads
and rejects swapped frame records. Reference frame construction and
handler-body correspondence are separate inputs to this check.

The complete fault audit pairs every attempt with a `PROMOTED` record
from the actual queue head after rotation. The parser rejects attempts
with missing or changed head records. `JournalAttemptRows.lean`
compares each complete batch against modeled reference dispatch and
composes that check with the fault and decision theorem. The native
rollback fixture checks both the normal and faulting alternatives.

`NativeDynamicText.lean` checks the actual C++ generated from a scalar
handler with two literal choices. It rejects a mutated choice width and
compares both emitted dispatch outcomes against the parsed source
before applying fault preservation.

The dynamic scalar fixture also checks the generated left-then-right
comparison lambda. The native audit covers both choices under that
comparison. The proof rejects a reversed comparison.

The dynamic scalar fixture checks the emitted `Types.h` definitions for
checked integer arithmetic, narrowing, shifts, and updates before accepting
the handler. Lean checks the normalized token sequences and pairs acceptance
with the arithmetic correctness theorems for signed 32-bit operands.
Mutations of addition, the shift boundary, and the postfix result invalidate
the check. The token comparison covers these definitions in the fixture.
Other runtime helpers and preprocessing behavior require separate validation.

`JournalBatchAudit` checks a list of scalar handler bodies against an
independently supplied ordered dispatch inventory, along with a nonempty
list of generated arithmetic headers. Acceptance gives the modeled
run equality for each inventory key, fault reachability equivalence,
and validity of each published commit. The native disjoint-fault fixture
exercises two bodies and rejects an omitted or duplicated dispatch key.
The inventory and reference expansion remain supplied inputs. The theorem
does not establish their completeness for every Java/C++ model or acceptance
of every attempted native reduction.

For exact online auditing, `checkOnlineBatch` requires the certified graph
and the entire certified commit list to equal the submitted online graph and
commit list. On acceptance, `accepted_online_batch_exact` applies fault
reachability equivalence to the submitted graph and validates every submitted
commit. The disjoint-fault test also checks that removing the commit or
clearing its selected actions fails exact auditing.

The array/send model exercised by the native fault audit is admitted by
`--journal-fragment`. The generated proof shows that no scalar batch for
its two handlers can pass `checkHandlers`. Its separately modeled array
expansion still has an accepted fault-preservation certificate. This is
a testable boundary between the Java admission rule and this Lean checker.

`checked_online_handler_faults_and_commits` connects strict transcript
acceptance to source-model fault reachability for arbitrary modeled
`Code` schedules, including indexed guards and certified send primitives.
It validates every row of the submitted transcript. The array fixture
checks the captured payload separately, checks its native expansion
against the modeled schedule, and rejects an online graph with its
last transition removed. The fixture supplies the schedule explicitly.

`JournalAttemptRows.checkOnline` requires occurrence-level queue equality,
all replay outcomes per occurrence, and preservation of the exact online
graph and commit list. Its theorem gives frame and outcome equality for
each audited state plus fault equivalence and validity for every submitted
commit. The rollback audit rejects a transcript missing only the numeric
overflow result and a transcript with a fabricated reduction commit.
The independent frame schedule and handler declarations are provided inputs.

`JournalDivergentChoice` records a limitation of a total extraction theorem.
Before the counted-loop restriction, the Java fragment admitted a handler
with a nondeterministic choice between a divergent arm and an assertion.
Lean proves that the modeled divergent arm has no finite result and that
the sibling has a finite assertion outcome. In the native reproduction
at `-O0`, the fault audit entered the handler and timed out before completing
a transition. The regression now checks rejection at the Java boundary.

The Java journal fragment now admits counted `while` loops of the form
`while (i < L) { ...; i++; }` (also `++i`), where `i` is an `int` and
`L` is a canonical signed integer literal. The prefix may contain nested
counted loops, but cannot write or shadow the enclosing counter. The
divergent-choice fixture and loops with a reset or a conditional increment
are rejected before C++ generation.

`JournalCountedLoop` proves that every normal iteration decreases the
remaining distance, that the increment fits signed 32-bit arithmetic,
and that an infinite sequence of normal iterations is impossible. A
modeled body with a finite result and the required increment has a finite
loop result and a native replay budget. Fault preservation for checked
schedules still uses `checked_online_handler_faults_and_commits`; linking
Java's acceptance and the actual generated C++ to the model for every
accepted source remains a separate proof obligation.

For a modeled counted loop, `counted_loop_outcomes_exact` gives one
budget for all finite outcomes, including faults at any iteration:
the body budget plus the remaining counter distance plus one. It
requires a common budget for the body and an increment on every
successful body outcome. The native fault audit now generates
`JournalCountedAssertion` and checks its captured C++ transitions
against the modeled loop. Removing its assertion edge fails the check.
The modeled body is supplied explicitly for that fixture.

The test adapter's `--scalar-batch` mode walks all message-server
declarations in the Java typed AST. `JournalJavaScalarBatch` decodes
the export inside Lean, checks field and parameter names against the
independent source parser, and submits the resulting bodies to the exact
C++ and online transcript audit. The disjoint-fault fixture now builds
both modeled bodies from this export, rather than spelling their
statements in Lean. An empty export or a modified field name is rejected.
The supported syntax is the scalar text checker's subset; a source with
unsupported syntax fails the export or the audit. State and dispatch
schedules beyond the handler bodies still require independent evidence.

`HandlerAstAudit --journal-syntax` projects typed handler syntax, including
counted loops, array dimensions and indices, and send receiver/argument
expressions. It also exports the per-class message IDs and the instance
order. `JournalJavaDispatch` builds declaration tables in that instance
order and checks the actual C++ dispatch switch and message-ID definitions
for nullary, single-int, and single fixed-int-array signatures. It rejects
unresolved handlers or unsupported dispatch signatures. The native tests
check the array dispatch and use the AST-built table to certify the
disjoint-fault online graph and its commit. Mutating a message ID or the
C++ dispatch call invalidates the certificate. For the wider syntax, the
projection retains structure but does not yet lower every body to the
reference interpreter. The ready occurrences and resolved handler
semantics are still supplied separately.

`JournalJavaCountedBody` lowers an exported nullary handler with one
local int, comparisons, control flow, checked increments, and assertions
to executable Lean code. In the native counted-assertion test, that
lowering supplies the handler body. The audit checks the generated
dispatcher, the captured ready occurrence against an independent expected
queue, and the captured transitions against the executable model.
Deleting the ready occurrence or the assertion edge, or altering the
loop tag, fails the audit. The proof covers accepted frames and commits
against this bounded model. The schedule, execution budget, and queue
reference for this test are supplied separately.

`JournalJavaArraySend` executes typed constructors, state declarations,
and straight-line message handlers exported by Java. It resolves known
actor references using the AST instance bindings, maintains an ordered
mailbox for each actor, and expands every ready slot. Action identities
include the recipient, message tag, sender and binary payload. The
worklist registers a world once and accepts only when every registered
world has an expansion row. The theorem supplies exact full transitions,
ready-occurrence equality, validity of submitted reduction decisions,
and fault reachability equivalence for accepted certificates.

In `JournalMultiActorArraySend`, the sender and receiver can both be ready
while the receiver holds two messages targeting the same handler with
different array arguments. The regression matches the full C++ audit to
Lean and checks the native reduction commit. Online state IDs are mapped
using the ordered queue snapshots because the fixture has no persistent
state fields. The counterexample report uses a separate ID space. Strict
checking rejects the native first-error prefix. The test completes only
the discovered, unexpanded frontier with its audited full rows, and
checks the resulting graph and the original commit. Mutations that erase
an alternative, actor or transition, or give a commit an invalid target,
are rejected.

The interpreter handles the supported scalar and array syntax and
untimed sends in finite models with local or global priorities. This proves
soundness of accepted traces against the executable reference, while
universal completeness of Java/C++ extraction and acceptance for all
`--journal-fragment` models remain separate obligations.

`completeFrontier` rejects any frontier state with a recorded outgoing
edge or commit. It appends only independently audited full rows, and the
strict checker still checks the resulting graph and original commits.
Lean proves that the resulting accepted graph preserves every edge of
the native prefix and exactly preserves reference fault reachability.
The multi-actor fixture demonstrates rejection of the raw first-error
prefix and acceptance after guarded frontier completion.

The typed AST projection exports literal priority annotations. The executable
reference orders mailboxes by message priority and enumerates the contiguous
equal-priority prefix. In global mode it selects the best head priority
across actors; in local mode it selects by instance priority. The native
`PriorityArraySend` audit and Lean agree on the initial `tick` dispatch
and the subsequent graph including the assertion. This test exercises the
full graph certificate with no reduction commits. The default-priority
multi-actor test still checks a native reduction commit.

The multi-actor regression also generates `PriorityArrayReduction` with
explicit `@globalPriority(1)` on all three handlers. These equal priorities
exercise global scheduling with a tied ready set. The test requires an
actual `POR_COMMIT` from the generated C++, checks it against the audited
full graph and AST-derived reference, and proves fault preservation for
the strictly checked graph after guarded first-error frontier completion.

The executable scheduler uses `strongest` for both priority modes.
`strongest_exact` proves that every candidate with a minimum admissible
priority is retained, including all ties, and every retained candidate
has minimum priority. `LocalPriorityArraySend` audits native local
instance priorities, alongside the global unequal-priority and
tied-priority cases. The native commit and fault-preservation tests run
against the same scheduler.

The array/send interpreter also lowers explicit conditional statements.
The condition is evaluated first and only the selected branch executes.
Block exit discards locals declared inside that block and preserves
updates to existing storage and queues. The native unequal-priority
array fixture uses a conditional to reach the assertion for one payload
and complete normally for the other. Boundaries of the executable
interpreter, including unsupported syntax, still apply.

The array-handler reference evaluates logical conjunction and disjunction
with short-circuit semantics and models checked integer arithmetic and
scalar comparisons. The unequal-priority fixture now places an invalid
array index on the right of a true disjunction. The audited normal edge
for payload 7 verifies it is skipped; payload 9 still reaches assertion.

## Local evidence and limits of journal audit reports

`JournalLocalEvidence.lean` builds a dependent certificate for a captured
AST and two native traces. `AriaLocalEvidence.evidence` derives the global
edge permutations and fault-aware obligations from per-source comparisons,
the synthesized frame conditions and rank descent. The comparisons include
every occurrence of a repeated transition. `certify` also checks row delimiters
and each published slot against the grouped commitment. `certified_sound`
applies `reference_sound` to the result. A rejected capture yields no claim.
The fixtures use a constant observation on live states and distinguish
terminal fault categories.

This is a conditional correctness theorem. It does not establish that every
Java extraction or native execution produces a passing capture. In particular,
`--journal-fragment` checks source restrictions and cannot guarantee enough
state IDs for an entire run.

The generation-only fixture `tests/fixtures/JournalIdCapacity.rebeca.in`
stores 64 independent binary choices. The Lean model of the loop enumerates
each bit vector once. `AriaIdCapacity.replay_exceeds_ids` proves that no list
of distinct positive signed 64-bit IDs can represent all those outcomes.
The argument is about the modeled loop and the size of the ID space.
Matching the compiled program to that loop still requires a refinement proof.
Do not execute the 64-cell graph. Replace all three 64s with 4 in a temporary
copy for a small replay with 16 distinct post-choice states.

Journal audit builds use decimal transition and attempt counters. State IDs
remain bounded by C++ `long`. Exhaustion must terminate the audit without a
completion record. The Lean increment proof assumes successful allocation.
From the RMC directory, with JDK 17, Clang and Lean 4.19 on PATH, run

```sh
mvn -Pexecutable package
python3 tests/check_audit_counters.py
python3 tests/check_automatic_frames.py ~/Desktop/ARIA-Lean-Proofs
```

The counter test seeds temporary generated sources near the boundaries.
The normal audit runs use unmodified generated sources. The Lean project
must contain the mirrored modules, including `AriaProofs.JournalLocalEvidence`.

## Deriving the rank check from the partial graph

`JournalCommitRank.lean` connects the stack traversal in
`JournalCycleProducer` to the actual `commitRank` table. For any list of
commit rows, `replay_exact` proves that replay succeeds exactly when the
recorded partial graph is acyclic. Each scan needs at most one initial pop
plus one pop per earlier arc, including duplicate targets. For listed
vertices, `scan_decreases` derives strict descent of the computed rank.
A full expansion has no outgoing partial arcs.

`Projection.lean` uses `scans_certify` to derive acceptance from projection,
publication, replay and local comparisons. `scans_preserve` connects the
result to commit validity and fault preservation. The comparisons still
check the full transitions, the selected occurrences, frame independence,
observations and target alignment. This proves a property of the recorded
graph. Even with adequate memory and state IDs, proving that arbitrary native
runs satisfy those comparisons and emit complete records remains open.

The replay interpreter evaluates a send receiver before any arguments.
`JournalCastSend` exercises a successful sender cast. `JournalCastSendFault`
uses a failed cast with a division by zero in the first argument.
`CastReceiverFault.lean` checks the C++ lambda tokens in both builds and
rejects changing the fault in both reports. `JournalCastCommit` adds two
independent messages. `CastCommit.lean` checks three reduction decisions,
a two-step assertion path in the full graph and a four-step path to the same
fault after reduction. The audit records 16 versus 13 attempts, including
faults. Both executions visit eight live states.

Run the receiver tests with the executable jar and the synchronized Lean
project, including `AriaProofs.JournalCommitRank` and `AriaProofs.ScalarCppText`.

```sh
python3 tests/check_automatic_frames.py ~/Desktop/ARIA-Lean-Proofs \
  tests/fixtures/JournalCastSend.rebeca tests/fixtures/JournalCastSendFault.rebeca \
  tests/fixtures/JournalCastCommit.rebeca
```

## Worklist coverage and reordering on native reports

Use `AriaReport.audit methods ast full online` in `JournalReport.lean`. The
inputs are the projected method listings, the exported model and the two
scoped audit logs. A successful result contains a `Witness`. The proof of
`Witness.guarantee` derives all of the following facts.

* The reported visit order covers exactly the reachable live reference states.
  The full edge list matches the reference up to permutation, with duplicates.
* Every recorded partial decision satisfies `CommitValid`. The observation
  treats live states uniformly and distinguishes all nine failure categories.
* Each failure is reachable in the reference exactly when it is reachable
  in the recorded online graph. No missing online edges are filled in.

`region_exact` proves both directions of the bounded omitted closure for
arbitrary finite edge lists. The table checks compare dispatch outcomes at
each state and the result of moving an omitted edge across a selected branch.
`silent` derives invisibility from successful trial targets and preservation
of the outcome of the last omitted edge. `Witness.reorder` moves a later
chosen step to the front, keeping the entire omitted action sequence,
the observations and the exact final state. Both paths use actual edges,
without stationary fault loops. This is the directional independence
condition needed for the reduction. It does not imply unrestricted pairwise
commutativity or invisibility for arbitrary state predicates.

The theorem concerns decoded reports. Its scope depends on projection,
worklist replay, publication, acyclicity and local transition checks.
An unconditional generator proof still requires a refinement from Java
compilation and native execution to those facts for every admitted model.
Adequate resources and ID capacity alone do not supply that refinement.

The regression uses a shadowed local with two nondeterministic values.
Leaving the block restores the outer binding and preserves the assignment
to a different outer variable. The two branches produce an assertion and
a drained queue, respectively. The generated full and online runs have
4 and 3 live states, 5 and 3 native transitions, and 7 and 4 audit edges
including terminal failures. The test rejects a missing fault, an invalid
trial target, a missing commit and a broken commutation square.

```sh
python3 tests/check_automatic_frames.py ~/Desktop/ARIA-Lean-Proofs \
  tests/fixtures/JournalScopedChoice.rebeca tests/fixtures/JournalChoiceCommit.rebeca
python3 tests/check_deep_projection.py ~/Desktop/ARIA-Lean-Proofs
```

### Local names in journal initializers

In a nested block, `int x = x + 1;` reads the enclosing binding in the
reference interpreter. In the old output the C++ declaration introduced
`_ref_x` before reading the RHS. The journal emitter now stages a possibly
captured initializer once in a typed temporary, then copies the value.
This also works for a fixed array and an actor pointer. A prefix match can
cause a redundant copy. Source locals and temporaries have disjoint prefixes.

* `JournalInitializer.lean` interprets the normalized JDK 17 instructions
  of `journalInitializer`. The translation and capture lemmas quantify over
  all input strings. The regression extracts the listing from the executable
  jar and checks both concat recipes and branch destinations.
* `JournalJavaArraySend.lean` passes the declaration semantics through the
  recursive statement decoder, constructors, dispatch and graph expansion.
  `staged_program_exact` proves equality of the two Lean functions for
  arbitrary renderings, including the order of nondeterministic outcomes.
  The RHS evaluator and storage conversion are shared by the two semantics.
* `JournalReport.lean` uses this equality in `Witness.staged` for an audited
  pair of traces. `OuterInitializer.lean` checks the emitted token sequence
  in both actor sources and instantiates the theorem on those reports.
  The test also checks detection of an altered listing and a damaged copy.

The trusted boundary includes the javap normalization, string operations,
the association of initializer text with its source expression, and the
native semantics of typed copies. The text check covers the fixture.
The general theorem does not certify arbitrary RHS generation or require
the report reader to succeed for every admitted program.

Run from the checker directory after building the executable jar with JDK 17.

```sh
python3 tests/check_automatic_frames.py ~/Desktop/ARIA-Lean-Proofs \
  tests/fixtures/JournalOuterInitializer.rebeca
```

### From local publications to worklist completion

`JournalQueueProducer.lean` separates two questions. Does a finite
worklist finish with the right paths when expansion of each state is
correct? Do the actual Java and C++ programs always supply those rows?

* `worklist_total` answers the first question for every successfully
  constructed reference graph. Its inputs include a function giving
  the emitted row at each state. Each row must be a permutation of the
  reference row, including duplicate occurrences and all fault edges.
  The scheduler may prefer any pending ID at each step. Removing the
  expanded ID from a finite inventory bounds the number of pops by the
  number of live IDs. The theorem produces a terminating run, a list
  without duplicate visits, and equivalence of finite labeled paths.
  It needs no successful certificate or registered-state coverage.
* `full_report` connects the decoded ID registry and visit log to this
  argument. Registry coverage and the length check in reconstruction
  bound the number of visits from below. Freshness and closure bound
  it from above. This derives the permutation, the grouping of rows,
  acceptance by `checkOrder` and the permutation of full transitions.
* `accepted` derives report acceptance and preservation of every fault
  from `LocalRun`. The remaining obligations include AST and log decoding,
  coverage of the ID registry, the row correspondence, scheduling and
  publication facts, the transition tables of online decisions and the
  cycle scans. The modeled queue operates on decoded identifiers.
  Universal production of these facts by the native programs remains open.

The generic `QueueProducer.lean` fixture gets rows from the two native logs.
It does not use the verdict of `audit` or `checkOrder` to construct
`LocalRun`. The separate `QueueFaults.lean` regression keeps two equal
successors, a self-loop, an assertion, queue overflow and deadlock.
One real partial decision leaves 7 of 13 audit edges. These counts
include faults and omit the initial state insertion. The native counters
are 5 and 9, including that insertion and excluding terminal failures.
The mutation tests remove one record at a time and check rejection.

```sh
python3 tests/check_automatic_frames.py ~/Desktop/ARIA-Lean-Proofs \
  tests/fixtures/JournalQueueProducer.rebeca
```

### From decoded native rows to LocalRun

`JournalQueueProducer.scanRows` consumes the decoded baseline in visit
order. At each pop it checks pending membership and splits off exactly
the reference arity. The block must be a permutation of the reference
row. Only live targets enter the queue. An extra edge at the end fails.

* `scan_iff` characterizes the check for any safe starting queue and
  closed reference graph. A prefix can pass, so a separate lower bound
  on the number of visits is essential.
* `produced_scan` proves acceptance of the row scan and equality of
  finite event paths for the modeled worklist with arbitrary scheduling,
  assuming successful reference construction and correct local rows.
* `stream_exact` uses the visit count bound, decoded visit names and
  the scan to derive ID coverage, grouping, row permutations and exact
  replay of the scheduled pops. The generic `QueueProducer.lean` proof
  uses these conclusions to construct `LocalRun` and obtain `accepted`.
* `JournalJavaArraySend.widths_total` derives the existence of branch
  widths directly from model construction, including multiple initial
  alternatives and a constructor fault.

The native boundary still includes Java projection, the relation of
generated C++ to each reference row, report publication and the validity
of online decisions. Neither a passing fixture nor the existence of a
valid worklist proves these facts for every native execution.

### Fixed-size array conversions

The previous generator accepted `int[2] b = (int[2])a;` but emitted an
invalid C-style cast on a C++ std::array. Journal generation now uses
the same element-wise copy for explicit casts and implicit widening in
local initializers, assignments and sends. The source is evaluated once.
`JournalPrimitives.array_copy_exact` proves equality to a left-to-right
checked map for every length. The primitive substitution theorem carries
this result through the handler and model interpreters.

`JournalArrayCasts.rebeca` exercises signed boundaries, boolean snapshots,
nested conversions, nondeterministic input and an independent peer.
Its normal counters in audit mode are 8 states / 11 transitions (full)
and 5 / 5 (online). Counting fault and deadlock records and omitting the
initial insertion gives 13 and 6 audit edges. The test checks the helper,
argument tokens, a real partial decision, and rejection after deleting
either the assertion or the deadlock. The separate normal-mode test
`check_array_casts` runs all ten allowed element-type pairs under UBSan.

```sh
python3 tests/check_automatic_frames.py ~/Desktop/ARIA-Lean-Proofs \
  tests/fixtures/JournalArrayCasts.rebeca tests/fixtures/JournalQueueProducer.rebeca
```
