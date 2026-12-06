#!/usr/bin/env python3
"""Exercise the native isolated SVI gate and the unchecked-arithmetic fallback."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess

from run_cycle_barriers import ROOT, compile_run, prepare_full_control


def run_tool(command, directory, log_name):
    with (directory / log_name).open("w") as log:
        subprocess.run(
            command, cwd=directory, stdout=log, stderr=subprocess.STDOUT,
            check=True, timeout=60,
        )


def prepare_case(case, program, rmc):
    case.mkdir()
    model = case / "ConditionalLocalSvi.rebeca"
    model.write_text(program)
    erdg = ROOT.parent / "ARIA/target/erdg-tool-0.1.0.jar"
    run_tool(["java", "-jar", erdg, "file", model], case, "export.log")
    dependency, = case.rglob("*_conditional.json")
    journal = case / "journal"
    journal.mkdir()
    run_tool([
        "java", "-jar", rmc, "-s", model, "-e", "TIMED_REBECA", "-v", "2.3",
        "-o", journal, "--aria", "--aria-json", dependency,
    ], case, "generate.log")
    full = case / "full"
    prepare_full_control(journal, full)
    return journal, full


def svi_choices(log):
    guard = {}
    selected = []
    for line in log.read_text().splitlines():
        if line.startswith("POR_COND_SVI "):
            row = dict(field.split("=", 1) for field in line.split()[1:])
            guard[row["state"], row["actor"]] = row["argument"], row["truth"]
        elif line.startswith("POR_TRIAL ") and "proof=cond_inactive_local_svi" in line:
            row = dict(field.split("=", 1) for field in line.split()[1:])
            if row["accepted"] == "1":
                selected.append((row["state"], *guard[row["state"], row["actor"]]))
    return selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    os.environ.update(ARIA_PRUNE="1", ARIA_EXPORT="1")
    source = (ROOT / "tests/fixtures/ConditionalLocalSvi.rebeca").read_text()
    variants = {
        "certified": source,
        # No overflow is needed for this control. The scanner must reject
        # an operation whose result is unchecked for arbitrary input.
        "unchecked_arithmetic": source.replace("x = 3;", "x = x + 1;"),
    }
    if variants["unchecked_arithmetic"] == source:
        raise ValueError("Arithmetic control did not modify the fixture")
    flags = ["-DEXPORT_STATE_SPACE", "-DPOR_DIAGNOSTICS"]
    for name, program in variants.items():
        journal, full = prepare_case(output / name, program, args.rmc_jar.resolve())
        with ThreadPoolExecutor(max_workers=2) as pool:
            reduced, complete = pool.map(lambda path: compile_run(path, flags), (journal, full))
        choices = svi_choices(journal / "errors.log")
        if reduced["result"] != "deadlock" or complete["result"] != "deadlock":
            raise ValueError((name, reduced, complete))
        if name == "certified" and ("1", "0", "false") not in choices:
            raise ValueError(("inactive candidate was not exercised", choices))
        if any((arg, truth) != ("0", "false") for _, arg, truth in choices):
            raise ValueError(("active frame admitted", choices))
        if name == "unchecked_arithmetic" and any(state == "1" for state, _, _ in choices):
            raise ValueError(("queue with unchecked arithmetic admitted", choices))
        print(name, "journal", reduced, "full", complete, "SVI choices", choices)


if __name__ == "__main__":
    main()
