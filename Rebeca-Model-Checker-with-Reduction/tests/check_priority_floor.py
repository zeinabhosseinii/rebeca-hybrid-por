#!/usr/bin/env python3
"""Reproduce priority promotion against full and journal FTTS expansion."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


def model(global_priority):
    actors = "" if global_priority else "@priority(2) "
    high = "" if global_priority else "@priority(1) "
    actions = "@globalPriority(2) " if global_priority else ""
    spin = "@globalPriority(1) " if global_priority else ""
    return f"""
reactiveclass Trigger(4) {{
    knownrebecs {{ Spinner high; }}
    Trigger() {{ self.start(); }}
    {actions}msgsrv start() {{ high.spin(); }}
}}
reactiveclass Victim(4) {{
    Victim() {{ self.fail(); }}
    {actions}msgsrv fail() {{ assertion(false); }}
}}
reactiveclass Spinner(4) {{
    Spinner() {{}}
    {spin}msgsrv spin() {{ self.spin(); }}
}}
main {{
    {actors}Trigger trigger(high):();
    {actors}Victim victim():();
    {high}Spinner high():();
}}
"""


def run(output, jar, global_priority, journal):
    path = output / (
        ("message" if global_priority else "actor") + ("-journal" if journal else "-full"))
    path.mkdir()
    source = path / "PriorityPromotion.rebeca"
    source.write_text(model(global_priority))
    command = ["java", "-jar", jar, "-s", source, "-e", "TIMED_REBECA",
               "-v", "2.3", "-o", path]
    if journal:
        command.append("--aria")
    run_tool(command, path, "generate.log")
    result = compile_run(path, ["-DPOR_DIAGNOSTICS", "-fsanitize=undefined",
                                "-fno-sanitize-recover=all"])
    if result["result"] != "assertion failed":
        raise ValueError((path.name, result))
    if journal:
        log = (path / "errors.log").read_text().splitlines()
        if "POR_PRIORITY_REJECT state=1 actor=trigger ready=2 possible=1" not in log:
            raise ValueError((path.name, "The priority rule was not exercised"))
        if not any(line.startswith("POR_ALTERNATIVE state=1 phase=full actor=victim ")
                   for line in log):
            raise ValueError((path.name, "The initially eligible faulting actor was omitted"))
    return path.name, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    cases = [(g, por) for g in (False, True) for por in (False, True)]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name, result in pool.map(lambda case: run(output, args.rmc_jar.resolve(), *case), cases):
            print(name, result, flush=True)


if __name__ == "__main__":
    main()
