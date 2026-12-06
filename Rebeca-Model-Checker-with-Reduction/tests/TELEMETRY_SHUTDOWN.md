# TelemetryShutdown

Each sensor begins with `sample(1)`, which sends one report to the shared
monitor and queues `shutdown()`. Shutdown queues `sample(0)`, so the same
handler on the same actor sees its guard become false. Shutdown also has a
disabled retry send. The monitor updates a shared counter and keeps the model
live once its work is drained. Adding or removing sensor instances scales the
number of interleavings. Use a monitor queue with room for all sensor reports
and its keep-alive message, allowing space for enqueue before dequeue.

## Four sensors

| Run | States | Transitions | Result |
|---|---:|---:|---|
| Full, original model | 2401 | 13378 | satisfied |
| Journal, runtime COND candidate disabled | 204 | 358 | satisfied |
| Journal, runtime COND candidate enabled | 95 | 130 | satisfied |

The result in these runs is for deadlock and missed deadlines. The journal
diagnostics recorded both guard outcomes and 28 accepted partial expansions
using the false-guard rule. The two journal runs use the same JSON, imported
static ranks, and remaining POR checks. The difference between those two
rows isolates the runtime COND candidate. The diff against the full run
also includes the scheduling and other POR changes.

## Reproduce

Build the ARIA and executable RMC jars. Export the original model from
ARIA with `ARIA_PRUNE=1 ARIA_EXPORT=1 ARIA_DEBUG=1`. The analysis log should
classify the sample sends as COND and the shutdown retry as NEVER. Run
RMC for this model with `-e TIMED_REBECA -v 2.3` and either no reduction
option or `--aria --aria-json <export>`.

Copy the generated journal C++ to a second output directory. In that copy,
inside `collectPorCandidates`, disable the insertion of the candidate
whose proof is "`cond_inactive_closed_region`" by changing the enclosing
`if (!active)` to `if (false && !active)`. Compile all three outputs with
`g++ -std=c++11 -pthread -O1 -DPOR_DIAGNOSTICS *.cpp -o execute`.
Compare the report fields and inspect `POR_COND_GUARD` and accepted
`POR_TRIAL` entries. The disabled copy still logs guard evaluations.
