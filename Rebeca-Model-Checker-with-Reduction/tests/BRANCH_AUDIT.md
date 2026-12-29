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
quiescent rows, singleton commits and the completion marker. It ignores
diagnostics and does not validate frame text or reconstruct state identity.
The fixture maps native names to reference labels and supplies commit rows,
frames, observations and the full graph separately. The acceptance theorem
requires a successful decode, correct bindings and frames, reference
construction, matching attempts and a valid proposal. It does not derive
these premises from fragment membership or verify the logging implementation.
