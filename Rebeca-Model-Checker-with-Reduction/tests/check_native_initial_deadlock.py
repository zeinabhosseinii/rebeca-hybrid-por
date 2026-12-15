#!/usr/bin/env python3
"""Run generated checkers on empty, drained, and zero-capacity queues."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


def run_case(output, jar, case):
    name, slots, initial, handler, verdict = case
    case_dir = output / name
    case_dir.mkdir()
    source = case_dir / "Worker.rebeca"
    source.write_text(
        f"reactiveclass Worker({slots}) {{ Worker() {{ {initial} }} "
        f"msgsrv tick() {{ {handler} }} }}\nmain {{ Worker worker():(); }}\n"
    )
    run_tool(["java", "-jar", jar, "-s", source, "-e", "TIMED_REBECA", "-v", "2.3",
              "-o", case_dir], case_dir, "generate.log")
    actual = compile_run(case_dir, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    if actual["result"] != verdict:
        raise ValueError((name, actual, verdict))
    return name, actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    jar = args.rmc_jar.resolve()
    cases = [
        ("initial-idle", 2, "", "", "deadlock"),
        ("drained-by-handler", 2, "self.tick();", "", "deadlock"),
        ("keeps-running", 2, "self.tick();", "self.tick();", "satisfied"),
        ("zero-capacity-idle", 0, "", "", "deadlock"),
        ("zero-capacity-overflow", 0, "self.tick();", "", "queue overflow"),
    ]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name, verdict in pool.map(lambda case: run_case(output, jar, case), cases):
            print(name, verdict, flush=True)


if __name__ == "__main__":
    main()
