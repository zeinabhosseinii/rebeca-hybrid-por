# Limits on unconditional journal replay

The Java fragment accepts JournalLocalCapacity.rebeca. Its only actor starts
with n = 0 and one tick. Each successful tick increments n and replaces
itself. At n = 16777216 the assertion fails. No priority or interleaving
choice is needed to reach the error.

The default Main.cpp uses 24 hash bits. CounterActor.cpp serializes n and
allocates a table of 2^24 pointers. AbstractActor::storeLocalState uses
linear probing, keeps previous entries and throws after a full circuit.
A complete run requires at least 2^24 + 1 distinct entries in this table.
Increasing the hash size can move this boundary but cannot prove totality
for arbitrary inputs.

JournalLocalCapacity.lean proves reachability and a lower bound on retained
slots for a complete worklist replay of the projected counter. The proof
assumes one decoded n per slot and retention of visited states. The
projection from generated C++ to this graph is based on code inspection,
not a mechanized semantics of C++.

With the executable jar built and the Lean modules mirrored in the standalone
project, run the test from the model checker directory.

    python3 tests/check_local_capacity.py ~/Desktop/ARIA-Lean-Proofs

Both modes generate the default model. To avoid huge traces the execution
test scales the guard to 16 and sets the generated default hash exponent to
4. It reruns the same binary with -s 5. The smaller table must report an
incomplete search and the larger table must expose the assertion. Lean
checks both combinations of truncated and complete traces and checks
coverage of the complete run. The example has no competing actions and
cannot establish the validity of nontrivial reductions.
