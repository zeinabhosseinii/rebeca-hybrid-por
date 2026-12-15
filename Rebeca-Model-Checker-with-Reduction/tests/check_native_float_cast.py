#!/usr/bin/env python3
"""Check generated floating-to-int conversions and the exact native cast helper."""

import argparse
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from xml.etree import ElementTree

from check_scalar_cpp_translation import method, same_tokens
from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


SANITIZE = ("-fsanitize=undefined,float-cast-overflow", "-fno-sanitize-recover=all")


def verify(output, jar, name, extension, body, expected, flags=()):
    directory = output / name
    directory.mkdir()
    source = directory / "Worker.rebeca"
    source.write_text(f"""
reactiveclass Worker(2) {{
    statevars {{ float f; double d; int value; }}
    Worker() {{ self.tick(); }}
    msgsrv tick() {{ {body} self.idle(); }}
    msgsrv idle() {{ self.idle(); }}
}}
main {{ Worker worker():(); }}
""")
    run_tool(["java", "-jar", jar, "-s", source, "-e", extension, "-v", "2.3",
              "-o", directory, *flags], directory, "generate.log")
    actor = (directory / "WorkerActor.cpp").read_text()
    if "ariaCheckedFloatingToInt(" not in actor:
        raise ValueError((name, "missing checked conversion"))
    actual = compile_run(directory, SANITIZE)
    if actual["result"] != expected:
        raise ValueError((name, actual, expected))
    if expected == "integer overflow":
        details = ElementTree.parse(directory / "report.xml")
        if details.findtext("checked-property/message") != "Floating-point to int conversion out of range":
            raise ValueError((name, "missing floating-point conversion diagnostic"))
    return name, actual


def verify_helper(output, generated):
    parameters, body = method((generated / "Types.h").read_text(), "constexpr int ariaCheckedFloatingToInt")
    same_tokens(parameters, "double value", "floating conversion operand")
    same_tokens(body, """
        return value > -2147483649.0 && value < 2147483648.0
            ? static_cast<int>(value)
            : throw IntOverflowException("Floating-point to int conversion out of range");
    """, "floating conversion")
    harness = output / "helper.cpp"
    harness.write_text(r"""
#include "Types.h"
#include <cassert>
#include <cmath>

void rejects(double value) {
    try {
        ariaCheckedFloatingToInt(value);
    } catch (const IntOverflowException&) {
        return;
    }
    assert(false);
}

int main() {
    assert(ariaCheckedFloatingToInt(-0.0) == 0);
    assert(ariaCheckedFloatingToInt(-1.9f) == -1);
    assert(ariaCheckedFloatingToInt(std::numeric_limits<float>::denorm_min()) == 0);
    assert(ariaCheckedFloatingToInt(std::nextafter(2147483648.0, 0.0)) == 2147483647);
    assert(ariaCheckedFloatingToInt(std::nextafter(-2147483649.0, 0.0)) == (-2147483647 - 1));
    rejects(2147483648.0);
    rejects(-2147483649.0);
    rejects(std::numeric_limits<double>::quiet_NaN());
    rejects(std::numeric_limits<double>::infinity());
    rejects(-std::numeric_limits<float>::infinity());
}
""")
    executable = output / "helper"
    subprocess.run(["g++", "-std=c++11", *SANITIZE, "-I", generated, harness, "-o", executable],
                   check=True, timeout=60)
    subprocess.run([executable], check=True, timeout=15)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    core, timed = "CORE_REBECA", "TIMED_REBECA"
    cases = [
        ("float-overflow-core", core, "f = 2147483648.0; value = (int) f;", "integer overflow"),
        ("float-overflow-ftts", timed, "f = 2147483648.0; value = (int) f;", "integer overflow", ("--aria",)),
        ("double-underflow", timed, "d = -2147483649.0; value = (int) d;", "integer overflow"),
        ("valid-casts", timed, """
            f = -1.75; value = (int) f; assertion(value == -1);
            d = -2147483648.75; value = (int) d; assertion(value == -2147483647 - 1);
            d = 2147483647.75; value = (int) d; assertion(value == 2147483647);
        """, "satisfied"),
    ]
    with ThreadPoolExecutor(max_workers=2) as pool:
        for name, result in pool.map(lambda case: verify(output, args.rmc_jar.resolve(), *case), cases):
            print(name, result, flush=True)
    verify_helper(output, output / "valid-casts")
    print("Native helper passed the boundary and nonfinite checks.")


if __name__ == "__main__":
    main()
