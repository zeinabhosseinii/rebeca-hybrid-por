#!/usr/bin/env python3
"""Check that two visits to a binary choice remain independent without POR."""

import argparse
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


def run_case(output, jar, name, choices, outcomes, reduction):
    directory = output / name
    directory.mkdir()
    source = directory / "Worker.rebeca"
    check = "result != 1 && result != 2" if outcomes is None else "result >= 0"
    source.write_text(
        "reactiveclass Worker(2) {\n"
        "    statevars { int result; }\n"
        "    Worker() { result = 0; self.tick(); }\n"
        "    msgsrv tick() {\n"
        f"        {choices}\n"
        f"        assertion({check});\n"
        "        self.idle();\n"
        "    }\n"
        "    msgsrv idle() { self.idle(); }\n"
        "}\n"
        "main { Worker worker():(); }\n"
    )
    command = ["java", "-jar", jar, "-s", source, "-e", "TIMED_REBECA", "-v", "2.3", "-o", directory]
    if reduction:
        command.append("--aria")
    run_tool(command, directory, "generate.log")
    if outcomes is not None:
        worker = directory / "WorkerActor.cpp"
        code, count = re.subn(r"(?m)^(\s*)(assertion\(\(_ref_result>=0\)\);)",
                              lambda match: match[1] + 'fprintf(stderr, "CHOICE %d\\n", _ref_result); '
                              + match[2], worker.read_text())
        if count != 1:
            raise ValueError((name, "Cannot trace the generated handler", count))
        worker.write_text(code)
    result = compile_run(directory)
    expected_result = "assertion failed" if outcomes is None else "satisfied"
    if result["result"] != expected_result:
        raise ValueError((name, result["result"], expected_result))
    if outcomes is not None:
        actual = list(map(int, re.findall(r"^CHOICE (\d+)$", (directory / "errors.log").read_text(), re.M)))
        if actual != outcomes:
            raise ValueError((name, actual, outcomes))
        result["outcomes"] = actual
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    jar = args.rmc_jar.resolve()
    step = "result = result * 2 + ?(0, 1);"
    repeat = f"int i = 0; while (i < 2) {{ {step} i = i + 1; }}"
    branch = "int remaining = ?(1, 2); while (remaining > 0) { " + step + " remaining = remaining - 1; }"
    cases = [
        ("straight-line-failure", f"{step} {step}", None, False),
        ("repeated-site-failure", repeat, None, False),
        ("repeated-site-order", repeat, [0, 1, 2, 3], False),
        ("variable-depth-order", branch, [0, 1, 0, 1, 2, 3], False),
        ("variable-depth-aria", branch, [0, 1, 0, 1, 2, 3], True),
    ]
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = [pool.submit(run_case, output, jar, *case) for case in cases]
        for (name, *_), result in zip(cases, results):
            print(name, result.result(), flush=True)


if __name__ == "__main__":
    main()
