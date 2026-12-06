#!/usr/bin/env python3
"""Check AST extraction and native COND comparisons end to end on signed ints."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes
import os
from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

CASES = (
    ("lt", "<", 1, -65537, 257),
    ("le", "<=", 3, 257, 65537),
    ("eq", "==", 2, 257, -65537),
    ("ne", "!=", 5, -65537, 257),
    ("ge", ">=", 6, 257, -65537),
    ("gt", ">", 4, 65537, 257),
)


def logged(command, directory, log, **kwargs):
    with (directory / log).open("w") as stream:
        subprocess.run(command, cwd=directory, stdout=stream, stderr=subprocess.STDOUT,
                       check=True, **kwargs)


def run(case, root, output):
    name, compare, mask, on, off = case
    folder = output / name
    folder.mkdir()
    original = (root / "tests/fixtures/DynamicCondProbe.rebeca").read_text()
    source = original.replace("requested > 0", f"requested {compare} 257")
    source = source.replace("self.check(0);", f"self.check({off});")
    # The certificate admits literal main arguments. Create any negative
    # initial message value inside the constructor instead.
    source = source.replace("sink):(1);", f"sink):({abs(on)});")
    if on < 0:
        source = source.replace("self.check(initial);", "self.check(0 - initial);")
    model = folder / "ArgumentProbe.rebeca"
    model.write_text(source)
    logged(["java", "-jar", root.parent / "ARIA/target/erdg-tool-0.1.0.jar",
            "file", model], folder, "aria.log",
           env=dict(os.environ, ARIA_PRUNE="1", ARIA_EXPORT="1"))
    dep = folder / "output/ArgumentProbe_pruned/ArgumentProbe_conditional.json"
    generated = folder / "native"
    logged(["java", "-jar", root / "target/rmc-2.14.jar", "-s", model,
            "-e", "TIMED_REBECA", "-v", "2.3", "--aria", "--aria-json", dep,
            "-o", generated], folder, "rmc.log")
    native = (generated / "TimedModelChecker.cpp").read_text()
    table = re.search(r"condGuards\[\]\[4\] = \{(.*?)\};", native, re.S)
    assert table is not None, f"{name}: no guard table"
    rows = {tuple(map(int, row)) for row in re.findall(
        r"\{(\d+),\s*(\d+),\s*(\d+),\s*(-?\d+)\}", table[1])}
    assert rows == {(1, 1, mask, 257), (2, 1, mask, 257)}, (name, rows)
    logged(["g++", "-std=c++11", "-pthread", "-O0", "-DPOR_DIAGNOSTICS",
            *sorted(generated.glob("*.cpp")), "-o", "execute"], generated, "build.log")
    result = subprocess.run(["./execute"], cwd=generated, capture_output=True,
                            text=True, timeout=60, check=True)
    (folder / "report.xml").write_text(result.stdout)
    (folder / "por.log").write_text(result.stderr)
    assert ET.fromstring(result.stdout).findtext("checked-property/result") == "satisfied"
    seen = set()
    evaluated = {}
    accepted = set()
    for line in result.stderr.splitlines():
        if line.startswith("POR_COND_GUARD "):
            fields = dict(field.split("=", 1) for field in line.split()[1:])
            assert fields["bound"] == "257", (name, fields)
            seen.add((fields["actor"], int(fields["argument"]), fields["truth"]))
            evaluated[(fields["state"], fields["actor"])] = fields["truth"]
        elif line.startswith("POR_TRIAL ") and "proof=cond_inactive_closed_region" in line:
            fields = dict(field.split("=", 1) for field in line.split()[1:])
            if fields["accepted"] == "1" and fields["exhaustive"] == "0":
                accepted.add((fields["state"], fields["actor"]))
    assert accepted and all(evaluated.get(key) == "false" for key in accepted), (name, accepted)
    expected = {(actor, value, truth) for actor in ("alpha", "beta")
                for value, truth in ((on, "true"), (off, "false"))}
    assert seen == expected, (name, seen, expected)
    print(f"{compare:2}  guard true for {on:7}, false for {off:7} (both actors)", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", required=True, type=Path)
    options = parser.parse_args()
    if sys.byteorder != "little" or ctypes.sizeof(ctypes.c_int) != 4:
        parser.error("this correspondence check expects little-endian 32-bit native int")
    output = options.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=3) as executor:
        list(executor.map(lambda case: run(case, options.root.resolve(), output), CASES))


if __name__ == "__main__":
    main()
