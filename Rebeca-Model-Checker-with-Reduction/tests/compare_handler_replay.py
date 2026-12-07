#!/usr/bin/env python3
"""Compare actual nested-choice dispatch and rollback with the Lean replay model."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re

from compare_expansion_reference import chosen_rows, full_rows, native_run
from validate_local_svi_gate import ROOT, prepare_case


BODY = """value = value + payload;
        if (?(true, false)) {
            value = value + ?(0, 1);
        } else {
            value = value + ?(10, 20, 30);
        }"""


def make_model():
    fixture = ROOT / "tests/fixtures/ExpansionCoverage.rebeca"
    source = fixture.read_text()
    old_body = "value = payload + ?(0, 1);"
    repeated_frame = "        self.choose(7);\n"
    if source.count(old_body) != 1 or source.count(repeated_frame) != 2:
        raise ValueError("Unexpected source fixture")
    return source.replace(repeated_frame, "", 1).replace(old_body, BODY)


def observe_rollback(directory):
    path = directory / "TimedModelChecker.cpp"
    cpp = path.read_text()
    promote = "changeOrder(r, alternativesCounter);"
    rollback = r"(nonDetTrans = executeRebec\(r\);\s*unmarshalRebecs\(current\.state->rebsIndex, "                r"current\.state->shiftTimes\[current\.stateActiveBundleNumber\]\.shift\);)"
    if cpp.count(promote) != 2 or len(re.findall(rollback, cpp)) != 2:
        raise ValueError("Expected trial and full dispatch/rollback loops")
    cpp = "#include <sstream>\n#include <stdexcept>\n" + cpp
    cpp = cpp.replace(promote, """const auto replayState = [&]() {
                            std::ostringstream stream;
                            for (int i = 0; i < REBEC_COUNT; ++i)
                                rebecs[i]->exportStateInXML(stream, "");
                            return stream.str();
                        };
                        const std::string sourceBeforeReplay = replayState();
                        changeOrder(r, alternativesCounter);""")
    cpp = re.sub(rollback, r'''\1
                        if (replayState() != sourceBeforeReplay)
                            throw std::logic_error("handler replay changed its saved source");
                        std::cerr << "REPLAY_SOURCE_RESTORED" << std::endl;''', cpp)
    path.write_text(cpp)


def observe_cursors(directory):
    path = directory / "WorkerActor.cpp"
    source = path.read_text()
    tail = "if (nonDetUsed2) {"
    if source.count(tail) != 1:
        raise ValueError("Expected the last translated choice site to advance first")
    trace = '''std::cerr << "REPLAY_CURSORS " << (nonDetUsed0 ? nonDetIndex0 : -1)
        << " " << (nonDetUsed1 ? nonDetIndex1 : -1)
        << " " << (nonDetUsed2 ? nonDetIndex2 : -1) << std::endl;
    '''
    path.write_text("#include <iostream>\n" + source.replace(tail, trace + tail))


def verify_cursors(lines):
    expected = [(0, 0, -1), (0, 1, -1), (1, -1, 0), (1, -1, 1), (1, -1, 2)]
    actual = [tuple(map(int, row.split()[1:])) for row in lines if row.startswith("REPLAY_CURSORS ")]
    worker_runs = sum(row.startswith("EXP_STEP ") and " actor=worker " in row for row in lines)
    groups, leftover = divmod(len(actual), len(expected))
    if not groups or leftover or worker_runs != len(actual) or actual != expected * groups:
        raise ValueError(("native branch indices differ from depth-first order", actual[:20]))
    return groups


def measured_run(directory):
    observe_rollback(directory)
    observe_cursors(directory)
    report = native_run(directory)
    lines = (directory / "diagnostics.log").read_text().splitlines()
    attempts = sum(line.startswith("EXP_STEP ") for line in lines)
    restores = lines.count("REPLAY_SOURCE_RESTORED")
    if attempts == 0 or attempts != restores:
        raise ValueError((directory, "missing successful rollback", attempts, restores))
    return report, restores, verify_cursors(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    parser.add_argument("--module", choices=("UntimedReplayFixture", "AriaProofs.UntimedReplayFixture"),
                        default="UntimedReplayFixture")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    os.environ.update(ARIA_PRUNE="1", ARIA_EXPORT="1")
    journal, full = prepare_case(output / "fixture", make_model(), args.rmc_jar.resolve())
    with ThreadPoolExecutor(max_workers=2) as pool:
        full_result, journal_result = pool.map(measured_run, (full, journal))
    full_data = ",\n  ".join(full_rows(full))
    selected, _ = chosen_rows(journal)
    chosen_data = ",\n  ".join(selected)
    (output / "NestedReplayExecution.lean").write_text(f"""import {args.module}

open AriaExpansion AriaExpansionReference AriaUntimedReplayFixture

def nativeFull : List FullRow := [
  {full_data}
]

def journalChoices : List ChosenRow := [
  {chosen_data}
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem nativeFullMatches :
    nativeFull.all (fun row => sameOutcomeSet (expected row.state) (row.observed.map some)) = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem journalSelectedMatch :
    journalChoices.all (fun row =>
      sameOutcomeSet (expectedSelected row.state row.selected) (row.observed.map some)) = true := by
  decide

#print axioms nativeFullMatches
#print axioms journalSelectedMatch
""")
    print("full", full_result, "journal", journal_result, flush=True)


if __name__ == "__main__":
    main()
