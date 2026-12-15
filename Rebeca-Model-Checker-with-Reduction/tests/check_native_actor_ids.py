#!/usr/bin/env python3
"""Exercise self, known actors and restored sender IDs above the byte limit."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from xml.etree import ElementTree

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


def verify(output, jar, name, extension, flags):
    directory = output / name
    directory.mkdir()
    source = directory / "WideActors.rebeca"
    fillers = "\n".join(f"    Idle idle{i}():();" for i in range(255))
    source.write_text(f"""
reactiveclass Idle(1) {{
    Idle() {{}}
}}
reactiveclass Relay(2) {{
    knownrebecs {{ Live live; }}
    Relay() {{}}
    msgsrv forward() {{
        assertion(sender == live, "incorrect Live sender");
        live.finish();
    }}
}}
reactiveclass Live(2) {{
    knownrebecs {{ Relay relay; }}
    Live() {{ self.start(); }}
    msgsrv start() {{
        assertion(sender == self, "incorrect self sender");
        relay.forward();
    }}
    msgsrv finish() {{
        assertion(sender == relay, "incorrect Relay sender");
        assertion(false, "wide actor handler reached");
    }}
}}
main {{
{fillers}
    Relay relay(live):();
    Live live(relay):();
}}
""")
    run_tool(["java", "-jar", jar, "-s", source, "-e", extension,
              "-v", "2.3", "-o", directory, *flags], directory, "generate.log")
    result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    report = ElementTree.parse(directory / "report.xml").getroot()
    messages = [m.text or "" for m in report.findall(".//message")]
    trace = [(edge.get("owner"), edge.get("sender"), edge.get("title"))
             for edge in report.findall(".//transition/messageserver")]
    expected = [("live", "live", "START"), ("relay", "live", "FORWARD"),
                ("live", "relay", "FINISH")]
    if (result["result"] != "assertion failed" or trace[-3:] != expected
            or not any("wide actor handler reached" in message for message in messages)):
        raise ValueError((name, result, trace, messages))
    return name, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    cases = (
        ("core", "CORE_REBECA", ()),
        ("ftts", "TIMED_REBECA", ()),
        ("ftts-aria", "TIMED_REBECA", ("--aria",)),
        ("ftts-symmetry", "TIMED_REBECA", ("--symm",)),
    )
    with ThreadPoolExecutor(max_workers=2) as pool:
        for name, result in pool.map(lambda case: verify(output, args.rmc_jar.resolve(), *case), cases):
            print(name, result, flush=True)


if __name__ == "__main__":
    main()
