#!/usr/bin/env python3
"""Run generated Core and FTTS checkers under UBSan at signed-int boundaries."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from xml.etree import ElementTree

from check_scalar_cpp_translation import method, same_tokens, verify_checked_int_add
from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


def verify_checked_operations(directory):
    types = (directory / "Types.h").read_text()
    _, body = method(types, "constexpr std::int64_t ariaWideInt")
    same_tokens(body, """
        return operation == AriaIntOp::add ? left + right
            : operation == AriaIntOp::subtract ? left - right
            : operation == AriaIntOp::multiply ? left * right
            : operation == AriaIntOp::divide ? ariaIntDivide(left, right, false)
            : operation == AriaIntOp::remainder ? ariaIntDivide(left, right, true)
            : operation == AriaIntOp::leftShift ? left * ariaIntShiftScale(right)
            : ariaIntShiftRight(left, ariaIntShiftScale(right));
    """, "wide arithmetic")
    _, body = method(types, "constexpr std::int64_t ariaIntDivide")
    same_tokens(body, """
        return right == 0 ? throw InvalidIntOperationException("Integer division or remainder by zero")
            : (remainder ? left % right : left / right);
    """, "division and remainder")
    _, body = method(types, "constexpr std::int64_t ariaIntShiftScale")
    same_tokens(body, """
        return count < 0 || count >= 32 ? throw InvalidIntOperationException("Integer shift count outside [0, 31]")
            : std::int64_t(1) << count;
    """, "shift count")
    _, body = method(types, "constexpr std::int64_t ariaIntShiftRight")
    same_tokens(body, """
        return left >= 0 ? left / scale : -1 - ((-1 - left) / scale);
    """, "arithmetic right shift")
    _, body = method(types, "inline int& ariaUpdateInt")
    same_tokens(body, """
        const int result = ariaCheckedInt({update.target.original, update.right}, operation);
        return *update.target.address = result;
    """, "compound update")
    _, body = method(types, "inline int ariaPostUpdateInt")
    same_tokens(body, """
        const int original = destination;
        destination = ariaCheckedInt({original, 1}, operation);
        return original;
    """, "postfix update")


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
    verify_checked_operations(directory)
    actual = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=undefined"])
    if actual["result"] != expected:
        raise ValueError((name, actual, expected))
    if expected == "integer overflow":
        report = ElementTree.parse(directory / "report.xml")
        if not any((element.text or "").startswith("Signed 32-bit integer ")
                   and (element.text or "").endswith(" overflow") for element in report.iter()):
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
        ("subtraction", core, "value = -2147483647 + -1;", "value -= 1;", "integer overflow"),
        ("multiplication", timed, "value = 1073741824;", "value = value * 2;", "integer overflow"),
        ("division-boundary", timed, "value = -2147483647 + -1;", "value /= -1;", "integer overflow"),
        ("division-zero", core, "value = 42;", "value = value / 0;", "invalid integer operation"),
        ("remainder-zero", timed, "value = 42;", "value %= 0;", "invalid integer operation"),
        ("negation", timed, "value = -2147483647 + -1;", "value = -value;", "integer overflow"),
        ("post-increment", core, "value = 2147483647;", "value++;", "integer overflow"),
        ("pre-decrement", timed, "value = -2147483647 + -1;", "--value;", "integer overflow"),
        ("left-shift", timed, "value = 1073741824;", "value <<= 1;", "integer overflow"),
        ("invalid-shift", timed, "value = 1;", "value = value >> 32;", "invalid integer operation"),
        ("promoted-shift", timed, "", "value = 1 << 31;", "integer overflow"),
        ("normal-operators", timed, "value = 12;", """
            int i = 2;
            int old = i++;
            int next = --i;
            assertion(old == 2 && next == 2 && i == 2);
            value += old;
            value -= next;
            value *= i;
            value /= i;
            value %= i;
            assertion(value == 0);
            value = (-7 / 2) + (-7 % 2);
            assertion(value == -4);
            value = -2147483647 + -1;
            value %= -1;
            assertion(value == 0);
            value = -3 << 2;
            value >>= 3;
            assertion(value == -2);
            switch (i) {
                case 2147483647 - 2147483645: break;
                default: assertion(false);
            }
        """, "satisfied"),
    ]
    with ThreadPoolExecutor(max_workers=4) as pool:
        for name, report in pool.map(lambda case: verify(output, jar, *case), cases):
            print(name, report, flush=True)


if __name__ == "__main__":
    main()
