#!/usr/bin/env python3
"""Check complete generated FTTS audit rows after faulting attempts."""

import argparse
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


AUDIT = "FTTS_AUDIT "
CASES = (
    ("siblings", "self.start(); self.other();", """
        statevars { int scratch; }
        msgsrv start() {
            int x = ?(0, 1, 2);
            if (x == 0) { scratch = 99; assertion(false); }
            int y = ?(0, 1);
            if (y == 0) { int high = 2147483647; high += 1; }
            assertion(scratch == 0);
        }
        msgsrv other() { assertion(scratch == 0); }
        """, {"assertion": 2, "numericOverflow": 4, "deadlock": 1}),
    ("loop-control", "self.start();", """
        msgsrv start() {
            int i = 0;
            int sum = 0;
            while (i < 2) {
                int choice = ?(0, 1);
                sum = sum + choice;
                i = i + 1;
            }
            if (sum == 0) { assertion(false); }
            if (sum == 2) { int high = 2147483647; high = high + 1; }
        }
        """, {"assertion": 1, "numericOverflow": 1, "deadlock": 1}),
    ("cast-guards", "self.start();", """
        msgsrv start() {
            int choice = ?(0, 1, 2);
            int value = 128;
            if (choice == 1) value = -129;
            if (choice == 2) value = 32768;
            int divisor = 0;
            if (value == 128) {
                assertion((byte) value == -128);
            } else if (value == -129) {
                assertion(!((byte) value == 127 && (1 / divisor == 0)));
            } else {
                assertion((short) value != -32768);
            }
        }
        """, {"assertion": 1, "zeroDivisor": 1, "deadlock": 1}),
    ("late", "self.start() after(2) deadline(1);", """
        msgsrv start() { assertion(false); }
        """, {"deadlineMissed": 1}),
    ("clock", "self.start() after(2147483646);", """
        msgsrv start() { self.start() after(1); }
        """, {"clockOverflow": 1}),
    ("delay", "self.start() after(1);", """
        msgsrv start() { delay(2147483647); assertion(false); }
        """, {"clockOverflow": 1}),
    ("waiting-time", "self.start() after(-2); self.target() after(-1);", """
        msgsrv start() { delay(2147483647); delay(2); }
        msgsrv target() { assertion(false); }
        """, {"clockOverflow": 1}),
    ("queue", "self.start();", """
        msgsrv start() {
            self.other(); self.other(); self.other(); self.other();
            assertion(false);
        }
        msgsrv other() {}
        """, {"queueOverflow": 1}),
    ("idle", "", "msgsrv start() {}", {"deadlock": 1}),
    ("constructor", "int high = 2147483647; high += 1;",
     "msgsrv start() {}", {"numericOverflow": 1}),
)


def parse(log):
    """Read the ordered trace, rejecting incomplete rows and attempts."""
    rows, slots, frames, attempts = {}, {}, {}, defaultdict(list)
    source, complete = None, False
    promoted = None
    for line in log.splitlines():
        if not line.startswith(AUDIT):
            continue
        kind, *fields = line[len(AUDIT):].split()
        if promoted is not None and kind != "ATTEMPT":
            raise ValueError("Promoted frame has no corresponding attempt")
        if complete:
            raise ValueError("Audit event after completion")
        if kind == "COMPLETE":
            if source is not None:
                raise ValueError("Audit completed with an open row")
            complete = True
            continue
        state, *data = fields
        if kind == "ROW" and source is None and state not in rows:
            source = state
            rows[source] = []
        elif source != state:
            raise ValueError(("Unexpected row", kind, state, source))
        elif kind == "SLOTS":
            actor, total = map(int, data)
            if (state, actor) in slots or total < 1:
                raise ValueError(("Invalid slot coverage", fields))
            slots[state, actor] = total
        elif kind == "FRAME":
            actor, slot, *frame = data
            key = (state, int(actor), int(slot))
            if key in frames or len(frame) != 5:
                raise ValueError(("Invalid promoted frame", fields))
            frames[key] = (int(actor), *frame)
        elif kind == "PROMOTED":
            actor, slot, index, *frame = data
            key = (state, int(actor), int(slot))
            if frames.get(key) != (int(actor), *frame) or int(index) != len(attempts[key]):
                raise ValueError(("Wrong promoted frame", fields))
            promoted = key, int(index)
        elif kind == "ATTEMPT":
            actor, slot, index, more, outcome, value = data
            key = (state, int(actor), int(slot))
            if promoted != (key, int(index)):
                raise ValueError(("Attempt has no matching promoted frame", fields))
            promoted = None
            batch = attempts[key]
            if key not in frames or int(index) != len(batch) or (batch and not batch[-1]):
                raise ValueError(("Invalid attempt sequence", fields))
            if more not in ("0", "1") or outcome not in ("advance", "fault"):
                raise ValueError(("Invalid attempt outcome", fields))
            batch.append(more == "1")
            rows[state].append((int(actor), int(slot), outcome, value))
        elif kind == "INITIAL_FAULT" and state == "1_0" and not rows[state] and len(data) == 1:
            rows[state].append((-1, -1, "fault", data[0]))
        elif kind == "QUIESCENT" and not rows[state]:
            rows[state].append((-1, -1, "fault", "deadlock"))
        elif kind == "END_ROW" and rows[state]:
            source = None
        else:
            raise ValueError(("Unexpected audit event", line))
    if not complete or "1_0" not in rows:
        raise ValueError("Missing complete audit")
    required = {(state, actor, slot)
                for (state, actor), count in slots.items() for slot in range(count)}
    if attempts.keys() != required or frames.keys() != required or any(batch[-1] for batch in attempts.values()):
        raise ValueError("Missing queue slot or final attempt")
    if any(target not in rows for row in rows.values()
           for _, _, outcome, target in row if outcome == "advance"):
        raise ValueError("A successful target was not expanded")
    seen = {"1_0"}
    pending = deque(seen)
    while pending:
        for _, _, outcome, target in rows[pending.popleft()]:
            if outcome == "advance" and target not in seen:
                seen.add(target)
                pending.append(target)
    if seen != rows.keys():
        raise ValueError("Audit emitted an unreachable row")
    return rows, frames


def emit_lean(path, rows, frames, case):
    numbered = {state: i for i, state in enumerate(rows)}
    labels = {}
    edges = []
    for state, row in rows.items():
        for actor, slot, outcome, value in row:
            action = 0
            if actor != -1:
                action = labels.setdefault(frames[state, actor, slot], len(labels) + 1)
            target = f"live {numbered[value]}" if outcome == "advance" else f"fault .{value}"
            edges.append(f"(live {numbered[state]}, {action}, {target})")
    reference_name = {"late": "late", "siblings": "siblings", "delay": "delay",
                      "waiting-time": "waiting"}.get(case)
    reference_check = f"""
theorem accepted :
    checkAudit 0 states {reference_name}Reference emitted emitted (fun _ => 0) (fun _ => 0)
      (fun _ => .full) 0 = true := by decide

example (bad : Nat → Prop) :=
  checked_dispatch_audit {reference_name}Schedule {reference_name}Drained noLayout accepted bad

def incompleteProposal : Proposal :=
  ⟨[], [], [], fun _ => 0, fun _ => .full, 0⟩

theorem verifiedFallback :
    selectVerified 0 states {reference_name}Reference emitted (fun _ => 0)
      incompleteProposal = some emitted := by decide

example : selectVerified 0 states {reference_name}Reference emitted.dropLast (fun _ => 0)
      incompleteProposal = none := by decide

example (bad : Nat → Prop) :=
  verified_dispatch_result_exact {reference_name}Schedule {reference_name}Drained
    noLayout verifiedFallback bad

theorem publishedWithNoCommits :
    publishWithTranscript 0 states {reference_name}Reference emitted (fun _ => 0)
      incompleteProposal = some ⟨emitted, []⟩ := by decide

example (reason : AriaTimedJournalProof.Failure) :=
  publication_dispatch_faults_exact {reference_name}Schedule {reference_name}Drained
    noLayout publishedWithNoCommits reason
""" if reference_name else ""
    extra_import = ""
    if case == "loop-control":
        extra_import = "import JournalHandlerControlFixture"
        reference_check = """
open AriaJournalHandlerControl AriaJournalHandlerControlFixture

def rejectedProposal : Proposal := ⟨[], [], [], fun _ => 0, fun _ => .full, 0⟩

theorem loopAuditAccepted :
    publishWithTranscript 0 states controlNative emitted (fun _ => 0)
      rejectedProposal = some ⟨emitted, []⟩ := by decide

example (reason : AriaTimedJournalProof.Failure) :=
  publication_control_fault_exact AriaJournalHandlerControlFixture.noLayout
    controlSchedule controlDrained loopAuditAccepted reason
"""
    if case == "cast-guards":
        extra_import = "import JournalScalarGuardsFixture"
        reference_check = """
open AriaJournalScalarGuards

def failedProposal : Proposal := ⟨[], [], [], fun _ => 0, fun _ => .full, 0⟩

theorem castGuardAuditAccepted :
    publishWithTranscript 0 states AriaJournalScalarGuardsFixture.castGuardNative emitted
      (fun _ => 0) failedProposal = some ⟨emitted, []⟩ := by decide

example (reason : AriaTimedJournalProof.Failure) :=
  published_scalar_guard_faults AriaJournalScalarGuardsFixture.noLayout
    AriaJournalScalarGuardsFixture.schedule AriaJournalScalarGuardsFixture.drained
    castGuardAuditAccepted reason
"""
    path.write_text(f"""import FaultAuditCertificateFixture
import VerifiedJournalResult
{extra_import}

open AriaFinitePor AriaFaultAuditCertificate AriaFaultAuditCertificateFixture AriaVerifiedJournalResult

def states : List Nat := {list(numbered.values())}
def emitted : List Edge := [{", ".join(edges)}]
{reference_check}""")

def run_case(directory, rmc, case):
    name, initial, handlers, expected = case
    path = directory / name
    path.mkdir()
    source = path / "Probe.rebeca"
    source.write_text(f"""
        reactiveclass Probe(4) {{
            Probe() {{ {initial} }}
            {handlers}
        }}
        main {{ Probe probe():(); }}
    """)
    fragment = ["--journal-fragment"] if name in {"loop-control", "cast-guards"} else []
    run_tool(["java", "-jar", rmc, "-s", source, "-e", "TIMED_REBECA",
              "-v", "2.3", "--aria-fault-audit", *fragment, "-o", path], path, "generate.log")
    flags = ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    if name == "siblings":
        flags.append("-DEXPORT_STATE_SPACE")
    result = compile_run(path, flags)
    if result["result"] != "audit completed":
        raise ValueError((name, result))
    rows, frames = parse((path / "errors.log").read_text())
    faults = defaultdict(int)
    for row in rows.values():
        for _, _, outcome, value in row:
            if outcome == "fault":
                faults[value] += 1
    if faults != expected:
        raise ValueError((name, expected, dict(faults)))
    if name == "clock":
        if len(rows) != 2:
            raise ValueError(("Distinct absolute clocks must survive interning", rows))
        for label, args in (("ordinary-full", ()), ("ordinary-aria", ("--aria",))):
            control = path / label
            control.mkdir()
            run_tool(["java", "-jar", rmc, "-s", source, "-e", "TIMED_REBECA",
                      "-v", "2.3", "-o", control, *args], control, "generate.log")
            reported = compile_run(control, flags)
            if reported["result"] != "integer overflow":
                raise ValueError(("A real arrival at MAX_TIME must dispatch", label, reported))
    if name == "siblings":
        entries = [outcome + ":" + target if outcome == "fault" else outcome
                   for actor, slot, outcome, target in rows["1_0"] if (actor, slot) == (0, 0)]
        if entries != ["fault:assertion", "fault:numericOverflow", "advance",
                       "fault:numericOverflow", "advance"]:
            raise ValueError(("A fault lost a choice or corrupted the restored state", entries))
    if name == "loop-control":
        entries = [(outcome, value) for _, _, outcome, value in rows["1_0"]]
        if entries != [("fault", "assertion"), ("advance", "2_0"),
                       ("advance", "2_0"), ("fault", "numericOverflow")]:
            raise ValueError(("Loop choice replay disagrees with the reference", entries))
    if name == "cast-guards":
        entries = [(outcome, value) for _, _, outcome, value in rows["1_0"]]
        if entries != [("advance", "2_0"), ("fault", "zeroDivisor"), ("fault", "assertion")]:
            raise ValueError(("Scalar guard trace disagrees with the reference", entries))
    emit_lean(path / "Audit.lean", rows, frames, name)
    return name, len(rows), dict(faults)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    with ThreadPoolExecutor(max_workers=3) as pool:
        for result in pool.map(lambda case: run_case(output, args.rmc_jar.resolve(), case), CASES):
            print(*result, flush=True)


if __name__ == "__main__":
    main()
