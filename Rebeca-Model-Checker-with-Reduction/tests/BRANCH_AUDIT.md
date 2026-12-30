# Journal branch audit

Generate FTTS with `--journal-fragment --aria`. Compile the generated C++
with `-DARIA_JOURNAL_BRANCH_AUDIT -DPOR_DIAGNOSTICS -DEXPORT_STATE_SPACE`.
Use the same flags for every translation unit. Keep the ordinary binary
separate. Without the audit define it still stops at the first fault.

The audit binary runs the online scheduler. Partial proposals still use
speculative execution. An exception in a trial clears the choice path before
the scheduler retries the source. Full expansions use FTTS fault replay,
restoring the source after each outcome. Read both POR_COMMIT and FTTS_AUDIT
records. A partial source is represented by its commit, not a full row.
The report status "audit completed" indicates completion only. Check the
attempts and quiescent rows for faults before interpreting the result.

After rebuilding the generator jar, run from the model checker directory:

```sh
python3 tests/check_first_fault.py /tmp/first-fault
python3 tests/check_branch_reduction.py /tmp/branch-reduction
```

Use fresh output directories. With the test Lean modules on LEAN_PATH, run
`lean /tmp/first-fault/FirstFault.lean` and
`lean /tmp/branch-reduction/BranchMulti.lean`. The latter test uses the
fixture's unique queues to match state IDs and checks the recorded reduction
against the ordinary run. Both positive checks pass an empty frontier.
The ordinary first-fault trace is retained as a negative control.
These are per-run certificates. They do not prove compiler correctness.

## Replay of native attempt records in Lean

Build JournalNativeAttempts after JournalJavaArraySend. Run
`python3 tests/check_sender_choice.py /tmp/sender-choice` and the
branch-reduction command above. Keep each generated .trace and .json
beside its .lean file. Run Lean on SenderChoice.lean and BranchMulti.lean.

The decoder checks zero-based contiguous attempts, continuation flags,
quiescent rows, commits with one target per slot and the completion marker. It ignores
diagnostics and does not validate frame text or reconstruct state identity.
The fixture maps native names to reference labels and supplies commit rows,
frames, observations and the full graph separately. The acceptance theorem
requires a successful decode, correct bindings and frames, reference
construction, matching attempts and a valid proposal. It does not derive
these premises from fragment membership or verify the logging implementation.

## Automatic reconstruction (JournalNativeReplay)

Build JournalNativeReplay with its imports and use fresh output directories:

```sh
out=$(mktemp -d)
for model in EqualQueues SenderChoice MultiActorArraySend Many Pair LongChain RepeatedChoice ChoiceCommit PrimitiveFlow; do
  python3 tests/check_native_replay.py tests/fixtures/Journal$model.rebeca "$out/$model"
  lean "$out/$model/Replay.lean"
  lean "$out/$model/WideDispatch.lean"
done
cp tests/fixtures/ReplayCorruption.lean "$out/"
lean "$out/ReplayCorruption.lean"
```

The same Replay.lean consumes the exported AST, exhaustive log and online
log for each model, with a budget derived from the exhaustive row count and constant
observation for fault reachability. It needs no fixture-specific state IDs,
ready lists, commit rows, action labels or target lists. Each run has its
own injective ID map rooted at the first state. Propagate it along reference
outcomes using the logged owner, ready frame, slot and attempt index. Check
revisits and reject aliases. A queue alone cannot identify a world.
EqualQueues checks this with two identical queues and different field values.

This checks consistency of observable transitions, not native memory equality.
The format assumes a single initial root, zero time bundle, reference order
within each actor, adjacent ready slot/frame records, and ordered commit targets.
It does not prove that the compiler emits these records for every input.
The full log must contain instrumented actor bindings. The exhaustive run is
separate evidence, never a repair of missing online transitions.

Many selects two distinct handlers in one native decision. Pair selects
two parameter values of one handler. The checker preserves slot order and
target multiplicity, refusing duplicate slot numbers and unmatched counts.
It derives the partition for a committed slot from the reference dispatch.
LongChain requires 257 state expansions. The full log supplies a budget,
not a completeness assumption: the reference must still close and all
logged edges must match it. These tests use no online frontier repair.

The Java 2.3 compiler rejects nondeterministic expressions in constructors
before journal generation. JournalConstructorChoice.rebeca.in is a template
for a synthetic Lean test, not evidence of an admitted multi-root input.

## Repeated selected messages

With JournalCommitLoop built, run `python3 tests/check_commit_loop.py /tmp/duplicate-run`
in a fresh directory, then run Lean on Replay.lean and CommitLoop.lean there.
The new fixture selects two identical adjacent messages. Ordinary exploration
can execute one representative. Audit mode must record a target for both
slots, including when both targets are the same state.

The prefix checker recognizes two exact forms of the preprocessed C++ loop
up to changeOrder. Its theorem covers arbitrary slot lists for successful
single-result bodies under the small interpreter in JournalCommitLoop.
It does not prove equivalence of the entire generated method, Java compiler,
or C++ runtime. The paired native traces are checked separately by replay.

## Repeated nondeterministic frames

RepeatedChoice schedules two identical tick messages. Each has a failing
first choice and a successful second choice. The reference saves each
dispatch result count in ready order before flattening outcomes. Replay
uses those counts to check the native attempt number and continuation bit
and to find the corresponding outcome. Reassigning both pairs of attempts
to one slot is rejected even when the edge multiset is unchanged.

branchIndex_complete and branchIndex_lookup cover arbitrary finite lists
of branch lists. They do not prove that native dispatch generates those
lists. The full and online FTTS_AUDIT ATTEMPT paths support repeated
nondeterministic frames.
Computing the branch counts currently repeats the reference exploration.

## Multiple successful branches in a partial commit

ChoiceCommit has two identical ready slots with two successful outcomes
each. The producer emits the two slot numbers once and four target IDs.
The replay checker groups the IDs using the independently evaluated branch
counts, preserving order and duplicates. The standalone Names decoder
defaults to one outcome for older callers without reference widths.

publish_roundtrip and unpack_exact prove the two directions of the list
encoding. commitGroups_complete lifts this result to parsed slot names
given valid distinct numeric slots, nonempty groups, and agreement between
the number of successful trials and reference widths. This last condition
is checked on the replayed executions. A proof that every native execution
meets it still requires a semantic link from the emitted handler to dispatch.

## Identity casts and ordered block replay

Build JournalOrderedHandler before JournalJavaArraySend, then build
JournalNativeGuardText and JournalNativeReplay. Run the following in a fresh
directory with the test Lean modules on LEAN_PATH.

```sh
python3 tests/check_identity_cast.py /tmp/identity-cast
lean /tmp/identity-cast/IdentityCast.lean
```

The test checks the generated assertion handler against the exported Java AST,
rejects altered Boolean and actor cast tokens, and checks both native traces.
The interpreter supports Boolean identity casts and casts of scalar actor
terms whose declared type is exactly the target. Cross-class casts are outside
this rule.

AriaOrderedHandler.emitted_block equates depth-first cursor replay and
ordered block execution for arbitrary lists of semantic steps. Its application
to sequenceCommands retains the exact list of outcomes, including duplicate
successes and errors. The two sides share primitive step semantics. The
theorem does not show that arbitrary generated C++ primitives implement those
steps, or that Java always exports the correct source AST.

## Primitive equation refinement

Build JournalPrimitives before JournalJavaArraySend, then JournalWideDispatch
after JournalNativeReplay. The exported AST interpreter takes an Ops instance.
The reference and checked-operation instances give the same graph and branch
width functions for every AST string and exploration budget, including failed
interpretations. This equality does not imply successful interpretation.
Replay.lean evaluates both instances against the captured logs.

WideDispatch.lean checks the nested conditional of ariaWideInt in both
generated Types.h files. The recognizer handles the exact emitted grammar.
It evaluates the dispatch for all operation tags and rejects unknown branches.
The theorem extracted_replay_sound combines that check with accepted replay.
The helper calls inside the conditional are modeled in Lean. Their compiled
instructions, macro expansion, Java AST extraction, C++ lvalues, reference
allocation, queue storage, and execution of entire native bodies have not
been verified by this theorem. The implementations still share control,
storage and message encoding logic. PrimitiveFlow exercises successful
delivery, signed byte narrowing, short-circuit division, invalid indexing,
an assertion violation and a quiescent state.

## Array operations and native queue promotion

Build JournalQueueMemory and run the paired capture in a fresh directory.

```sh
python3 tests/check_queue_memory.py /tmp/queue-memory
lean /tmp/queue-memory/QueueMemory.lean
lean /tmp/queue-memory/Replay.lean
```

The two preprocessed changeOrder definitions are checked against the
descending loop and all five expanded swaps. The recognized loop is modeled
by descending through the prefix and swapping on return. For every in-range
index and every projection of the frame, column_exact identifies the new
head and all remaining entries. The AST interpreter uses this operation
for consumption and Lean Array indexing and updates for actor and element
access. primitives_exact transfers these operations to the reference list
model, including out-of-range behavior of the total Lean helpers. Actual
native access requires the index guards to run before dereferencing.

The checker assumes valid nonaliasing columns and live payload pointers.
It does not verify C++ allocation, pointer lifetimes, the preprocessor,
or extraction of the Java compiler's AST. Text recognition and the
per-execution evidence do not imply acceptance of every native trace.

## Payload allocation lifetime

Build JournalPayloadLifetime before running QueueMemory.lean. A pointer
is represented by an allocation identity and a byte offset within one
actor's payload buffers. The allocation loop models successful, fresh
allocations. During permits adjacent swaps and queue promotions. Each
prefix preserves a permutation of the original allocation IDs. Every
in-bounds live byte has an address, and equal addresses imply equal
slot and byte indices. Zero-width and released storage cannot be read
through the modeled accessor.

The theorem does not establish that the native program only performs
these operations. Liveness is an explicit input, not a proof of native
allocation success or destruction. AbstractActor's empty destructor is
not evidence of memory reclamation. The result covers neither allocator
reuse across epochs nor Java AST extraction.
