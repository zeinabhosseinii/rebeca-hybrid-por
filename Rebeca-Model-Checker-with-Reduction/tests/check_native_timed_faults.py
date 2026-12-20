#!/usr/bin/env python3
"""Check numeric and FTTS faults with full search and the JSON journal."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import prepare_case


CASES = (
    ("late", "self.target() after(2) deadline(1);", "", "deadline missed"),
    ("at-deadline", "self.target() after(2) deadline(2);", "", "assertion failed"),
    ("arrival-overflow", "self.start() after(1);",
     "self.target() after(2147483647);", "integer overflow"),
    ("deadline-overflow", "self.start() after(1);",
     "self.target() deadline(2147483647);", "integer overflow"),
    ("delay-overflow", "self.start() after(1);",
     "delay(2147483647); assertion(false);", "integer overflow"),
    ("delay-boundary", "self.start() after(1);",
     "delay(2147483646); assertion(false);", "assertion failed"),
    ("handler-overflow", "self.start();",
     "int value = 2147483647; value *= 2;", "integer overflow"),
)


def run_case(output, rmc, case):
    name, constructor, start, expected = case
    model = f"""
reactiveclass Probe(4) {{
    Probe() {{ {constructor} }}
    msgsrv start() {{ {start} }}
    msgsrv target() {{ assertion(false); }}
}}
main {{ Probe probe():(); }}
"""
    journal, full = prepare_case(output / name, model, rmc)
    for mode, directory in (("journal", journal), ("full", full)):
        result = compile_run(directory, ["-DPOR_DIAGNOSTICS",
                                        "-fsanitize=undefined",
                                        "-fno-sanitize-recover=all"])
        if result["result"] != expected:
            raise ValueError((name, mode, expected, result))
    return name, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    rmc = args.rmc_jar.resolve()
    os.environ.update(ARIA_PRUNE="1", ARIA_EXPORT="1")
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name, result in pool.map(lambda case: run_case(output, rmc, case), CASES):
            print(name, result, "(full and JSON journal)", flush=True)


if __name__ == "__main__":
    main()
