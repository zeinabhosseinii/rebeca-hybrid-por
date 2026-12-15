#!/usr/bin/env python3
"""Check generated floating-to-signed-integer conversions and the exact native cast helper."""

import argparse
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from xml.etree import ElementTree

from check_scalar_cpp_translation import method, same_tokens
from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


SANITIZE = ("-fsanitize=undefined,float-cast-overflow", "-fno-sanitize-recover=all")


def verify(output, jar, name, extension, body, expected, flags=(), target="int"):
    directory = output / name
    directory.mkdir()
    source = directory / "Worker.rebeca"
    source.write_text(f"""
reactiveclass Worker(2) {{
    statevars {{ float f; double d; int value; short small; byte tiny; }}
    Worker() {{ self.tick(); }}
    msgsrv tick() {{ {body} self.idle(); }}
    msgsrv idle() {{ self.idle(); }}
}}
main {{ Worker worker():(); }}
""")
    run_tool(["java", "-jar", jar, "-s", source, "-e", extension, "-v", "2.3",
              "-o", directory, *flags], directory, "generate.log")
    actor = (directory / "WorkerActor.cpp").read_text()
    if f"ariaCheckedFloatingTo{target.title()}(" not in actor:
        raise ValueError((name, "missing checked conversion"))
    actual = compile_run(directory, SANITIZE)
    if actual["result"] != expected:
        raise ValueError((name, actual, expected))
    if expected == "integer overflow":
        details = ElementTree.parse(directory / "report.xml")
        if details.findtext("checked-property/message") != f"Floating-point to {target} conversion out of range":
            raise ValueError((name, "missing floating-point conversion diagnostic"))
    return name, actual


def verify_helper(output, generated):
    types = (generated / "Types.h").read_text()
    parameters, body = method(types, "constexpr Target ariaCheckedFloatingTo")
    same_tokens(parameters, "double value, const char* message", "floating conversion operands")
    same_tokens(body, """
        return value > static_cast<double>(std::numeric_limits<Target>::min()) - 1.0 &&
               value < static_cast<double>(std::numeric_limits<Target>::max()) + 1.0
            ? static_cast<Target>(value)
            : throw IntOverflowException(message);
    """, "floating conversion")
    for target in ("int", "short", "byte"):
        parameters, body = method(types, f"constexpr {target} ariaCheckedFloatingTo{target.title()}")
        same_tokens(parameters, "double value", f"{target} conversion operand")
        same_tokens(body, f"""
            return ariaCheckedFloatingTo<{target}>(value, "Floating-point to {target} conversion out of range");
        """, f"{target} conversion")
    harness = output / "helper.cpp"
    harness.write_text(r"""
#include "Types.h"
#include <cassert>
#include <cmath>

template<class Target>
void rejects(Target (*convert)(double), double value) {
    try {
        convert(value);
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
    rejects(ariaCheckedFloatingToInt, 2147483648.0);
    rejects(ariaCheckedFloatingToInt, -2147483649.0);
    rejects(ariaCheckedFloatingToInt, std::numeric_limits<double>::quiet_NaN());
    rejects(ariaCheckedFloatingToInt, std::numeric_limits<double>::infinity());
    rejects(ariaCheckedFloatingToInt, -std::numeric_limits<float>::infinity());
    assert(ariaCheckedFloatingToShort(std::nextafter(32768.0, 0.0)) == 32767);
    assert(ariaCheckedFloatingToShort(std::nextafter(-32769.0, 0.0)) == -32768);
    assert(ariaCheckedFloatingToByte(std::nextafter(128.0, 0.0)) == 127);
    assert(ariaCheckedFloatingToByte(std::nextafter(-129.0, 0.0)) == -128);
    rejects(ariaCheckedFloatingToShort, 32768.0);
    rejects(ariaCheckedFloatingToShort, -32769.0);
    rejects(ariaCheckedFloatingToShort, std::numeric_limits<double>::quiet_NaN());
    rejects(ariaCheckedFloatingToByte, 128.0);
    rejects(ariaCheckedFloatingToByte, -129.0);
    rejects(ariaCheckedFloatingToByte, std::numeric_limits<double>::infinity());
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
        ("short-overflow-ftts", timed, "f = 32768.0; small = (short) f;",
         "integer overflow", ("--aria",), "short"),
        ("short-underflow-core", core, "d = -32769.0; small = (short) d;",
         "integer overflow", (), "short"),
        ("byte-overflow-core", core, "f = 128.0; tiny = (byte) f;",
         "integer overflow", (), "byte"),
        ("byte-underflow-ftts", timed, "d = -129.0; tiny = (byte) d;",
         "integer overflow", (), "byte"),
        ("valid-casts", timed, """
            f = -1.75; value = (int) f; assertion(value == -1);
            d = -2147483648.75; value = (int) d; assertion(value == -2147483647 - 1);
            d = 2147483647.75; value = (int) d; assertion(value == 2147483647);
            f = -32768.75; small = (short) f; assertion(small == -32768);
            d = 32767.75; small = (short) d; assertion(small == 32767);
            f = -128.75; tiny = (byte) f; assertion(tiny == -128);
            d = 127.75; tiny = (byte) d; assertion(tiny == 127);
        """, "satisfied"),
    ]
    with ThreadPoolExecutor(max_workers=2) as pool:
        for name, result in pool.map(lambda case: verify(output, args.rmc_jar.resolve(), *case), cases):
            print(name, result, flush=True)
    verify_helper(output, output / "valid-casts")
    print("Native helper passed the boundary and nonfinite checks.")


if __name__ == "__main__":
    main()
