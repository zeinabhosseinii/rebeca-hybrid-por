#!/usr/bin/env python3
"""Check the journal source boundary against all shipped journal benchmarks."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess

from run_cycle_barriers import ROOT, compile_run


def generate(jar, source, directory, *options):
    directory.mkdir()
    result = subprocess.run(
        ["java", "-jar", str(jar), "-s", str(source), "-e", "TIMED_REBECA",
         "-v", "2.3", "-o", str(directory), "--journal-fragment", *options],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=90,
    )
    (directory / "generate.log").write_text(result.stdout)
    return result


def admitted(jar, source, output):
    directory = output / source.stem
    result = generate(jar, source, directory, "--aria")
    if result.returncode != 0 or not (directory / "TimedModelChecker.cpp").is_file():
        raise ValueError((source.name, result.stdout))
    return source.name


def rejected(jar, root, name, body, reason, *options):
    source = root / f"{name}.rebeca"
    source.write_text(f"""
reactiveclass Probe(3) {{
    Probe() {{ self.run(); }}
    msgsrv run() {{ {body} }}
}}
main {{ Probe probe():(); }}
""")
    directory = root / name
    result = generate(jar, source, directory, *options)
    if result.returncode != 2 or reason not in result.stdout or list(directory.glob("*.cpp")):
        raise ValueError((name, result.returncode, result.stdout))



def check_indexed_arithmetic(jar, output):
    cases = (
        ("postfix", "-2147483647 - 1", "value[0]--;"),
        ("prefix", "-2147483647 - 1", "--value[0];"),
        ("addition", "2147483647", "value[0] = value[0] + 1;"),
    )
    for name, initial, statement in cases:
        source = output / f"{name}.rebeca"
        source.write_text(f"""
reactiveclass Probe(2) {{
    statevars {{ int[1] value; }}
    Probe() {{ self.run(); }}
    msgsrv run() {{ value[0] = {initial}; {statement} }}
}}
main {{ Probe probe():(); }}
""")
        directory = output / name
        generation = generate(jar, source, directory, "--aria")
        if generation.returncode or not (directory / "TimedModelChecker.cpp").exists():
            raise ValueError((name, generation.stdout))
        result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
        if result["result"] != "integer overflow":
            raise ValueError((name, result))
        print(name, result["result"], flush=True)


def check_native_time_boundary(jar, output):
    source = output / "TimeBoundary.rebeca"
    source.write_text("""
reactiveclass Probe(2) {
    statevars { int value; }
    Probe() { value = 17; self.run(23); }
    msgsrv run(int argument) { assertion(value == 17 && argument == 23); }
}
main { Probe probe():(); }
""")
    cases = (
        ("normal", None, None, None, "deadlock"),
        ("bad-send-stamp", "ProbeActor.cpp", "__aria_send_after = _ref_now;",
         "__aria_send_after = 1;", "journal boundary mismatch"),
        ("bad-restored-clock", "AbstractTimedActor.cpp", "_ref_now = frame.now + shiftTime;",
         "_ref_now = frame.now + shiftTime + 1;", "journal boundary mismatch"),
        ("bad-queue-gap", "AbstractTimedActor.cpp", "_ref_now = frame.now + shiftTime;",
         "_ref_now = frame.now + shiftTime; if (messageQueue[0]) {"
         " messageQueue[1] = messageQueue[0]; messageQueue[0] = 0; }",
         "journal boundary mismatch"),
        ("bad-restored-field", "ProbeActor.cpp", "unmarshalVariablesFromArray( & array[index]);",
         "unmarshalVariablesFromArray( & array[index]); _ref_value = 18;",
         "journal boundary mismatch"),
        ("bad-restored-payload", "ProbeActor.cpp", "unmarshalVariablesFromArray( & array[index]);",
         "unmarshalVariablesFromArray( & array[index]); paramQueue[0][0] ^= 1;",
         "journal boundary mismatch"),
    )
    for name, file, old, new, expected in cases:
        directory = output / name
        generation = generate(jar, source, directory, "--aria")
        if generation.returncode or not (directory / "TimedModelChecker.cpp").exists():
            raise ValueError((name, generation.stdout))
        if file:
            generated = directory / file
            text = generated.read_text()
            if text.count(old) != 1:
                raise ValueError((name, "missing or ambiguous mutation anchor"))
            generated.write_text(text.replace(old, new))
        result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
        if result["result"] != expected:
            raise ValueError((name, result, expected))
        print(name, result["result"], flush=True)


def check_native_cycle_gate(jar, output):
    source = output / "CycleBoundary.rebeca"
    source.write_text("""
reactiveclass Loop(3) {
    Loop() { self.spin(); }
    msgsrv spin() { self.spin(); }
}
main { Loop left():(); Loop right():(); }
""")
    directory = output / "cycle-boundary"
    generated = generate(jar, source, directory, "--aria")
    if generated.returncode or not (directory / "TimedModelChecker.cpp").exists():
        raise ValueError(generated.stdout)
    result = compile_run(directory, ["-DPOR_DIAGNOSTICS", "-fsanitize=undefined",
                                     "-fno-sanitize-recover=all"])
    log = (directory / "errors.log").read_text()
    if result["result"] != "satisfied" or "POR_JOURNAL_CYCLE_REJECT state=1 target=1" not in log:
        raise ValueError((result, log))
    if "POR_COMMIT 1_0 " in log or "POR_FULL state=1" not in log:
        raise ValueError(("self-loop trial must fall back to complete expansion", log))
    print("cycle-boundary rejected partial self-loop", flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    jar = args.rmc_jar.resolve()
    models = sorted((ROOT.parent / "ARIA/benchmarks").glob("*.rebeca"))
    if not models:
        raise ValueError("No journal benchmarks found")
    failures = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        runs = [pool.submit(admitted, jar, source, output) for source in models]
        for run in runs:
            try:
                print("admitted", run.result(), flush=True)
            except ValueError as error:
                failures.append(error)
    if failures:
        raise ValueError(failures)
    rejected(jar, output, "after", "self.run() after(1);", "timed message")
    rejected(jar, output, "deadline", "self.run() deadline(1);", "timed message")
    rejected(jar, output, "delay", "delay(1);", "unsupported call delay")
    rejected(jar, output, "clock", "int value = now;", "clock observation")
    rejected(jar, output, "float", "float value = 1.0;", "unsupported type float")
    rejected(jar, output, "tts", "self.run();", "requires Rebeca 2.3 FTTS", "--tts")
    rejected(jar, output, "unsequenced_updates",
             "int x = 0; assertion(x++ == x++);", "unsupported value expression PlusSubExpression")
    rejected(jar, output, "nested_choice",
             "int x = 0; assertion(x == ?(0, 1));", "unsupported value expression NonDetExpression")
    print(f"{len(models)} admitted models and eight rejection cases")
    check_indexed_arithmetic(jar, output)
    check_native_time_boundary(jar, output)
    check_native_cycle_gate(jar, output)


if __name__ == "__main__":
    main()
