#!/usr/bin/env python3
"""Run generated Core and FTTS checkers under UBSan at signed-int boundaries."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from xml.etree import ElementTree

from check_scalar_cpp_translation import verify_checked_int_add
from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


def verify(output, jar, name, extension, initial, handler, expected, flags=()):
    directory = output / name
    directory.mkdir()
    source = directory / "Worker.rebeca"
    source.write_text(f"""
reactiveclass Worker(2) {{
    statevars {{ int value; }}
    Worker() {{ {initial} self.tick(); }}
    msgsrv tick() {{ {handler} self.idle(); }}
    msgsrv idle() {{ self.idle(); }}
}}
main {{ Worker worker():(); }}
""")
    run_tool(["java", "-jar", jar, "-s", source, "-e", extension, "-v", "2.3", "-o", directory, *flags],
             directory, "generate.log")
    verify_checked_int_add(directory)
    actual = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=undefined"])
    if actual["result"] != expected:
        raise ValueError((name, actual, expected))
    if expected == "integer overflow":
        report = ElementTree.parse(directory / "report.xml")
        if not any("Signed 32-bit integer addition overflow" in (element.text or "")
                   for element in report.iter()):
            raise ValueError((name, "missing overflow diagnostic"))
    return name, actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    jar = args.rmc_jar.resolve()
    core, timed = "CORE_REBECA", "TIMED_REBECA"
    cases = [
        ("positive-core", core, "value = 2147483647;", "value = value + 1;", "integer overflow"),
        ("negative-ftts", timed, "value = -2147483647 + -1;", "value = value + -1;", "integer overflow"),
        ("in-range-ftts", timed, "value = 2147483646;", """
            value = value + 1;
            assertion(value == 2147483647);
            value = -2147483647 + -1;
            assertion(value == -2147483647 + -1);
        """, "satisfied"),
        ("choice-ftts", timed, "value = 2147483647;", """
            int delta = ?(0, 1);
            value = value + delta;
        """, "integer overflow", ("--aria",)),
        ("constructor-core", core, "value = 2147483647 + 1;", "", "integer overflow"),
    ]
    with ThreadPoolExecutor(max_workers=2) as pool:
        for name, report in pool.map(lambda case: verify(output, jar, *case), cases):
            print(name, report, flush=True)


if __name__ == "__main__":
    main()
