#!/usr/bin/env python3
"""Check that two visits to a binary choice remain independent without POR."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


def run_case(output, jar, name, choices):
    directory = output / name
    directory.mkdir()
    source = directory / "Worker.rebeca"
    source.write_text(
        "reactiveclass Worker(2) {\n"
        "    statevars { int result; }\n"
        "    Worker() { result = 0; self.tick(); }\n"
        "    msgsrv tick() {\n"
        f"        {choices}\n"
        "        assertion(result != 1 && result != 2);\n"
        "        self.idle();\n"
        "    }\n"
        "    msgsrv idle() { self.idle(); }\n"
        "}\n"
        "main { Worker worker():(); }\n"
    )
    run_tool(
        ["java", "-jar", jar, "-s", source, "-e", "TIMED_REBECA", "-v", "2.3", "-o", directory],
        directory,
        "generate.log",
    )
    return compile_run(directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    parser.add_argument("--expect-known-gap", action="store_true", help="Reproduce the current missed assertion")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    jar = args.rmc_jar.resolve()
    step = "result = result * 2 + ?(0, 1);"
    cases = [
        ("straight-line", f"{step} {step}", "assertion failed"),
        ("loop", f"int i = 0; while (i < 2) {{ {step} i = i + 1; }}",
         "satisfied" if args.expect_known_gap else "assertion failed"),
    ]
    with ThreadPoolExecutor(max_workers=len(cases)) as pool:
        results = [pool.submit(run_case, output, jar, name, choices) for name, choices, _ in cases]
        for (name, _, expected), result in zip(cases, results):
            actual = result.result()
            print(name, actual, flush=True)
            if actual["result"] != expected:
                raise ValueError((name, actual["result"], expected))


if __name__ == "__main__":
    main()
