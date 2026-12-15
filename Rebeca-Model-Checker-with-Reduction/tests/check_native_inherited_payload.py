#!/usr/bin/env python3
"""Verify that inherited dispatch can load a wider payload than local handlers."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


MODEL = """reactiveclass Parent(3) {
    Parent() {}
    msgsrv receive(int first, int second) {
        assertion(first == 7 && second == 9);
    }
}
reactiveclass Child extends Parent(3) {
    Child() { self.receive(7, 9); self.idle(); }
    msgsrv idle() { self.idle(); }
}
main { Child child():(); }
"""


def verify(output, jar, extension):
    directory = output / extension
    directory.mkdir()
    source = directory / "Model.rebeca"
    source.write_text(MODEL)
    run_tool(["java", "-jar", jar, "-s", source, "-e", extension, "-v", "2.3", "-o", directory],
             directory, "generate.log")
    observed = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=undefined"])
    if observed["result"] != "satisfied" or observed["states"] < 2:
        raise ValueError((extension, observed))
    return extension, observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    with ThreadPoolExecutor(max_workers=2) as pool:
        for result in pool.map(lambda extension: verify(output, args.rmc_jar.resolve(), extension),
                               ("CORE_REBECA", "TIMED_REBECA")):
            print(*result, flush=True)


if __name__ == "__main__":
    main()
