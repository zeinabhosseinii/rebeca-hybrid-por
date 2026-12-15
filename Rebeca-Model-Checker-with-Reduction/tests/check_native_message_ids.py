#!/usr/bin/env python3
"""Run handlers whose IDs require more than a byte in generated checkers."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from xml.etree import ElementTree

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


def verify(output, jar, name, extension, flags, erdg=None):
    directory = output / name
    directory.mkdir()
    source = directory / "Worker.rebeca"
    fillers = "\n".join(f"    msgsrv spare{i}() {{}}" for i in range(255))
    source.write_text(f"""
reactiveclass Worker(2) {{
    statevars {{ int seen; }}
    Worker() {{ self.wide(256); }}
{fillers}
    msgsrv wide(int expected) {{
        if (expected == 256) {{ seen = 256; self.finish(257); }}
    }}
    msgsrv finish(int expected) {{ assertion(seen != 256 || expected != 257); }}
}}
main {{ Worker worker():(); }}
""")
    if erdg is not None:
        run_tool(["java", "-jar", erdg, "file", source], directory, "export.log")
        dependency, = directory.rglob("*_conditional.json")
        flags = (*flags, "--aria-json", dependency)
    run_tool(["java", "-jar", jar, "-s", source, "-e", extension,
              "-v", "2.3", "-o", directory, *flags], directory, "generate.log")
    actor = (directory / "WorkerActor.cpp").read_text()
    if "#define WIDE 256\n" not in actor or "#define FINISH 257\n" not in actor:
        raise ValueError((name, "expected consecutive wide IDs"))
    result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    report = ElementTree.parse(directory / "report.xml").getroot()
    titles = [msg.get("title") for msg in report.findall(".//transition/messageserver")]
    if result["result"] != "assertion failed" or titles[-2:] != ["WIDE", "FINISH"]:
        raise ValueError((name, result, titles))
    return name, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    parser.add_argument("--erdg-jar", type=Path, help="also test ARIA with exported JSON dependencies")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    cases = (
        ("core", "CORE_REBECA", ()),
        ("ftts", "TIMED_REBECA", ()),
        ("ftts-aria", "TIMED_REBECA", ("--aria",)),
        ("ftts-symmetry", "TIMED_REBECA", ("--symm",)),
    )
    if args.erdg_jar:
        cases += (("ftts-aria-json", "TIMED_REBECA", ("--aria",), args.erdg_jar.resolve()),)
    with ThreadPoolExecutor(max_workers=2) as pool:
        for name, result in pool.map(lambda case: verify(output, args.rmc_jar.resolve(), *case), cases):
            print(name, result, flush=True)


if __name__ == "__main__":
    main()
