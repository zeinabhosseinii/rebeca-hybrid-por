#!/usr/bin/env python3
"""Check the journal source boundary against all shipped journal benchmarks."""

import argparse
from collections import Counter
import hashlib
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET

from run_cycle_barriers import ROOT, compile_run
from validate_expansion_coverage import parse_graph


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


def check_expression_fault_order(jar, output):
    cases = (
        ("target-before-value", "value[bad] = largest + 1;", "assertion failed", "Array index out of bound"),
        ("comparison-left-first", "assertion((largest + 1) == value[bad]);", "integer overflow", None),
        ("comparison-other-left-first", "assertion(value[bad] < (largest + 1));",
         "assertion failed", "Array index out of bound"),
        ("short-circuit", "assertion(!(false && value[bad] == largest));", "deadlock", None),
    )
    for name, body, expected, detail in cases:
        source = output / f"{name}.rebeca"
        source.write_text(f"""
reactiveclass Probe(2) {{
    statevars {{ int[1] value; int bad; int largest; }}
    Probe() {{ bad = 1; largest = 2147483647; self.run(); }}
    msgsrv run() {{ {body} }}
}}
main {{ Probe probe():(); }}
""")
        directory = output / name
        generation = generate(jar, source, directory, "--aria")
        if generation.returncode or not (directory / "ProbeActor.cpp").exists():
            raise ValueError((name, generation.stdout))
        result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
        message = ET.parse(directory / "report.xml").findtext("checked-property/message", "")
        if result["result"] != expected or (detail is not None and detail not in message):
            raise ValueError((name, result, message))
        print(name, result["result"], flush=True)


def check_array_casts(jar, output):
    # One normal run covers all nine numeric pairs and boolean identity.
    # The distinct second element also catches a loop reading only slot zero.
    src = output / "ArrayConversion.rebeca"
    lines = []
    for source, value in (("int", 65535), ("short", 128), ("byte", -128)):
        lines.append(f"{source}[2] v{source}; v{source}[1] = ({source})({value});")
        for target, bits in (("int", 32), ("short", 16), ("byte", 8)):
            var = f"as{source}{target}"
            half = 1 << (bits - 1)
            expected = (value + half) % (2 * half) - half
            lines.extend([f"{target}[2] {var} = ({target}[2])v{source};",
                          f"assertion({var}[0] == 0 && {var}[1] == {expected});"])
    src.write_text("""
reactiveclass Probe(2) {
    Probe() { self.run(); }
    msgsrv run() {
        boolean[2] flags;
        flags[0] = true;
        boolean[2] copy = (boolean[2])flags;
        flags[0] = false;
        assertion(copy[0] && !copy[1]);
        """ + "\n        ".join(lines) + """
    }
}
main { Probe probe():(); }
""")
    directory = output / src.stem
    generation = generate(jar, src, directory, "--aria")
    if generation.returncode or not (directory / "ProbeActor.cpp").is_file():
        raise ValueError(generation.stdout)
    result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    if result["result"] != "deadlock":
        raise ValueError(("array conversion failed", result))
    print("All ten same-size array conversions preserved element order and signed values", flush=True)


def check_signed_cast_guards(jar, output):
    source = output / "SignedCastGuards.rebeca"
    source.write_text("""
reactiveclass Probe(2) {
    Probe() { self.run(); }
    msgsrv run() {
        int value = 128;
        byte b = (byte) value;
        assertion(b == -128);
        value = -129;
        if ((byte) value != 127) assertion(false);
        value = 32768;
        short s = (short) value;
        assertion(s == -32768);
        value = -32769;
        int divisor = 0;
        assertion((short) value == 32767 || (1 / divisor == 0));
        if ((byte) value != -1 && (1 / divisor == 0)) assertion(false);
    }
}
main { Probe probe():(); }
""")
    directory = output / "signed-cast-guards"
    generation = generate(jar, source, directory, "--aria")
    if generation.returncode or not (directory / "ProbeActor.cpp").exists():
        raise ValueError(generation.stdout)
    code = (directory / "ProbeActor.cpp").read_text()
    if "ariaJournalNarrow<byte>" not in code or "ariaJournalNarrow<short>" not in code:
        raise ValueError("Missing portable signed cast lowering")
    result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    if result["result"] != "deadlock":
        raise ValueError(("signed cast guard or short circuit disagreed", result))
    print("signed byte/short casts and short-circuit guards matched at boundaries", flush=True)


def check_json_cannot_hide_index_dependency(jar, output):
    source = output / "IndexedDependency.rebeca"
    source.write_text("""
reactiveclass Reader(2) {
    knownrebecs { Cell cell; }
    Reader() { self.run(); }
    msgsrv run() { cell.observe(); }
}
reactiveclass Writer(2) {
    knownrebecs { Cell cell; }
    Writer() { self.run(); }
    msgsrv run() { cell.mutate(); }
}
reactiveclass Cell(4) {
    statevars { int[2] data; int index; }
    Cell() { data[0] = 0; data[1] = 1; index = 0; }
    msgsrv observe() { int copied = (int) data[index]; assertion(copied == 0); }
    msgsrv mutate() { index++; }
}
main { Reader reader(cell):(); Writer writer(cell):(); Cell cell():(); }
""")
    actions = [("reader", "run"), ("writer", "run"), ("cell", "observe"), ("cell", "mutate")]
    dependency = output / "independent.json"
    dependency.write_text(json.dumps({
        "version": 2,
        "sourceSha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "instances": [{"name": "reader", "class": "Reader"}, {"name": "writer", "class": "Writer"},
                      {"name": "cell", "class": "Cell"}],
        "actions": [{"id": number, "instance": actor, "messageServer": method}
                    for number, (actor, method) in enumerate(actions)],
        "actionDependencies": [
            {"left": left, "right": right,
             "class": "ALWAYS" if actions[left][0] == actions[right][0] else "INDEPENDENT"}
            for left in range(len(actions)) for right in range(left, len(actions))],
    }))
    directory = output / "indexed-dependency"
    generation = generate(jar, source, directory, "--aria", "--aria-json", str(dependency))
    if generation.returncode or "retained 1 AST dependencies" not in generation.stdout:
        raise ValueError(generation.stdout)
    result = compile_run(directory, ["-DPOR_DIAGNOSTICS"])
    log = (directory / "errors.log").read_text()
    if result["result"] != "assertion failed" or "POR_BLOCK state=1 actor=reader msg=1 blocker=writer" not in log:
        raise ValueError((result, log))
    print("JSON independence rejected for reader/writer index dependency", flush=True)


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


def check_implicit_self_send(jar, output):
    cases = (
        ("implicit-assertion", 4, "", "assertion failed"),
        ("implicit-overflow", 2, "step(0); step(0);", "queue overflow"),
    )
    for name, capacity, extra, expected in cases:
        model = f"""
reactiveclass Probe({capacity}) {{
    Probe() {{ start(); }}
    msgsrv start() {{
        int i = 0;
        while (i < 1) {{
            if (i == 0) step(7); else step(9);
            i++;
        }}
        {extra}
    }}
    msgsrv step(int value) {{ assertion(value != 7); }}
}}
main {{ Probe probe():(); }}
"""
        results = []
        for spelling, source_text in (
            ("implicit", model),
            ("explicit", model.replace(" start();", " self.start();")
                            .replace(" step(", " self.step(")
                            .replace("msgsrv self.step(", "msgsrv step(")),
        ):
            source = output / f"{name}-{spelling}.rebeca"
            source.write_text(source_text)
            directory = output / f"{name}-{spelling}"
            generation = generate(jar, source, directory, "--aria")
            if generation.returncode or not (directory / "ProbeActor.cpp").exists():
                raise ValueError((name, spelling, generation.stdout))
            if "__aria_send_receiver_expr__" in (directory / "ProbeActor.cpp").read_text():
                raise ValueError((name, spelling, "generated send is missing its receiver"))
            results.append(compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"]))
        if results[0] != results[1] or results[0]["result"] != expected:
            raise ValueError((name, results, expected))
        print(name, results[0]["result"], flush=True)


def check_constructor_argument_order(jar, output):
    source = output / "ConstructorArguments.rebeca"
    source.write_text("""
reactiveclass Probe(2) {
    Probe(int count, boolean ready) { assertion(count == 6 && ready); self.run(); }
    msgsrv run() {}
}
main { Probe probe(): (2 * 3, 5 > 1); }
""")
    directory = output / "constructor-arguments"
    generation = generate(jar, source, directory, "--aria")
    if generation.returncode or not (directory / "AbstractTimedRebecaAnalyzer.cpp").is_file():
        raise ValueError(generation.stdout)
    cpp = (directory / "AbstractTimedRebecaAnalyzer.cpp").read_text()
    first = cpp.index("auto ariaConstructorArg0_0 = ariaCheckedInt")
    second = cpp.index("auto ariaConstructorArg0_1 = (5>1)")
    call = cpp.index("constructorProbe(INITIAL_SENDER")
    if (not first < second < call
            or not cpp.index(", ariaConstructorArg0_0", call)
                < cpp.index(", ariaConstructorArg0_1", call)):
        raise ValueError("Constructor arguments did not follow declaration order")
    report = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    if report["result"] != "deadlock":
        raise ValueError(report)
    print("constructor argument temporaries ran in source order", flush=True)


def check_truncated_actor_candidate(jar, output):
    source = output / "SameMessageAlternatives.rebeca"
    source.write_text("""
reactiveclass Probe(3) {
    statevars { int phase; }
    Probe() { phase = 0; self.run(7); self.run(9); }
    msgsrv run(int value) {
        if (phase == 0) { assertion(value == 7); }
        phase = 1;
    }
}
main { Probe probe():(); }
""")
    directory = output / "truncated-actor-candidate"
    generation = generate(jar, source, directory, "--aria")
    if generation.returncode or not (directory / "TimedModelChecker.cpp").is_file():
        raise ValueError(generation.stdout)
    checker = directory / "TimedModelChecker.cpp"
    original = checker.read_text()
    anchor = "const PorCandidate& candidate = candidates[ci];"
    if original.count(anchor) != 1:
        raise ValueError("Missing or ambiguous candidate")
    checker.write_text(original.replace(anchor, """
        PorCandidate candidate = candidates[ci];
        if (candidate.wholeActor && candidate.messageId > 0 && candidate.alternatives.size() == 2)
            candidate.alternatives.pop_back();
    """))
    report = compile_run(directory, ["-DPOR_DIAGNOSTICS"])
    log = (directory / "errors.log").read_text()
    if (report["result"] != "assertion failed" or "POR_IDENTITY_REJECT state=1" not in log
            or "POR_FULL state=1" not in log or "POR_COMMIT 1_0" in log):
        raise ValueError((report, log))
    print("truncated whole-actor candidate rejected and omitted assertion rediscovered", flush=True)


def check_case_sensitive_dispatch(jar, output):
    source = output / "CaseDispatch.rebeca"
    source.write_text("""
reactiveclass Probe(5) {
    statevars { int phase; }
    Probe() { phase = 0; self.run(7); self.RUN(9); self.max_time(); }
    @globalPriority(1)
    msgsrv run(int value) { assertion(phase == 0 && value == 7); phase = 1; }
    @globalPriority(2)
    msgsrv RUN(int value) { assertion(phase == 1 && value == 9); phase = 2; }
    @globalPriority(3)
    msgsrv max_time() { assertion(phase == 2); }
}
main { Probe probe():(); }
""")
    directory = output / "case-sensitive-dispatch"
    generation = generate(jar, source, directory, "--aria")
    if generation.returncode or not (directory / "ProbeActor.cpp").exists():
        raise ValueError(generation.stdout)
    result = compile_run(directory, ["-DPOR_DIAGNOSTICS", "-fsanitize=undefined",
                                     "-fno-sanitize-recover=all"])
    diagnostics = (directory / "errors.log").read_text()
    dispatched = [line.rsplit("action=", 1)[1] for line in diagnostics.splitlines()
                  if line.startswith("POR_ALTERNATIVE ")]
    if result["result"] != "deadlock" or dispatched != ["run", "RUN", "MAX_TIME"]:
        raise ValueError((result, dispatched))
    print("case-sensitive handler dispatch preserves both arguments and deadline sentinel", flush=True)

    directory = output / "corrupt-candidate-identity"
    generation = generate(jar, source, directory, "--aria")
    if generation.returncode or not (directory / "TimedModelChecker.cpp").exists():
        raise ValueError(generation.stdout)
    checker = directory / "TimedModelChecker.cpp"
    original = checker.read_text()
    anchor = "const PorCandidate& candidate = candidates[ci];"
    if original.count(anchor) != 1:
        raise ValueError("Missing or ambiguous candidate")
    checker.write_text(original.replace(anchor, "PorCandidate candidate = candidates[ci]; candidate.messageId = 99;"))
    result = compile_run(directory, ["-DPOR_DIAGNOSTICS", "-fsanitize=undefined",
                                     "-fno-sanitize-recover=all"])
    diagnostics = (directory / "errors.log").read_text()
    dispatched = [line.rsplit("action=", 1)[1] for line in diagnostics.splitlines()
                  if line.startswith("POR_ALTERNATIVE ")]
    if ("POR_IDENTITY_REJECT state=1" not in diagnostics or "POR_FULL state=1" not in diagnostics
            or "POR_COMMIT " in diagnostics or result["result"] != "deadlock"
            or dispatched != ["run", "RUN", "MAX_TIME"]):
        raise ValueError((result, diagnostics))
    print("mismatched candidate tag rejected with complete expansion", flush=True)

    source = output / "ActorFilenameCollision.rebeca"
    source.write_text("""
reactiveclass Probe(2) { Probe() {} }
reactiveclass probe(2) { probe() {} }
main { Probe a():(); probe b():(); }
""")
    directory = output / "actor-filename-collision"
    generation = generate(jar, source, directory, "--aria")
    if (generation.returncode != 2 or "generated actor filename collision" not in generation.stdout
            or list(directory.glob("*.cpp"))):
        raise ValueError(generation.stdout)
    print("actor names that would overwrite generated files rejected", flush=True)


def check_priority_snapshot(jar, output):
    source = output / "PrioritySnapshot.rebeca"
    source.write_text("""
reactiveclass Probe(5) {
    statevars { int phase; }
    Probe() { phase = 0; self.low(); self.seed(); }
    @globalPriority(3)
    msgsrv low() { assertion(phase == 2); }
    @globalPriority(2)
    msgsrv seed() { phase = 1; self.high(); }
    @globalPriority(1)
    msgsrv high() { assertion(phase == 1); phase = 2; }
}
main { Probe probe():(); }
""")
    cases = (
        ("priority-order", None, "deadlock", ""),
        ("bad-priority-order", "std::swap(rebecs[0]->messageQueue[0], rebecs[0]->messageQueue[1]);",
         "journal boundary mismatch", "unsorted pending message priorities"),
        ("bad-priority-id", "rebecs[0]->messageQueue[0] = rebecs[0]->messageTableSize;",
         "journal boundary mismatch", "invalid queued message identifier"),
    )
    for name, mutation, expected, detail in cases:
        directory = output / name
        generation = generate(jar, source, directory, "--aria")
        if generation.returncode or not (directory / "TimedModelChecker.cpp").exists():
            raise ValueError((name, generation.stdout))
        if mutation:
            generated = directory / "TimedModelChecker.cpp"
            original = generated.read_text()
            anchor = "    requireJournalState();"
            if original.count(anchor) != 1:
                raise ValueError((name, "missing or ambiguous initialization check"))
            generated.write_text(original.replace(anchor, f"    {mutation}\n{anchor}"))
        result = compile_run(directory, ["-DPOR_DIAGNOSTICS", "-fsanitize=undefined",
                                         "-fno-sanitize-recover=all"])
        message = ET.parse(directory / "report.xml").findtext("checked-property/message", "")
        if result["result"] != expected or detail not in message:
            raise ValueError((name, result, message))
        if not mutation:
            diagnostics = (directory / "errors.log").read_text()
            sequence = [line.rsplit("action=", 1)[1] for line in diagnostics.splitlines()
                        if line.startswith("POR_ALTERNATIVE ")]
            if sequence != ["SEED", "HIGH", "LOW"]:
                raise ValueError((name, sequence))
            slots = [line.split()[1:] for line in diagnostics.splitlines()
                     if line.startswith("POR_READY_SLOT ")]
            if slots != [[f"{state}_0", "probe", "0"] for state in range(1, 4)]:
                raise ValueError(("unexpected priority-selected slots", slots))
            priority = {"HIGH": 1, "SEED": 2, "LOW": 3}
            native = [priority[action] for action in sequence]
            (output / "NativePrioritySelection.lean").write_text(f"""import JournalDispatchSymbols

open AriaJournalDispatchSymbols

def slot (rank : Nat) : Scheduled := ⟨rank, 0, rank, 0, 2147483647⟩
def rank (s : Scheduled) : Int := s.message
def beforePriority : Nat → List Scheduled
  | 0 => [slot 2, slot 3]
  | 1 => [slot 1, slot 3]
  | 2 => [slot 3]
  | _ => []

def nativePriority (s : Nat) : List Scheduled :=
  (({native} : List Nat)[s]?).toList.map slot

theorem priorityRowsChecked :
    checkPriorityTrace [0, 1, 2] rank beforePriority nativePriority = true := by decide

example : checkPriorityTrace [0, 1, 2] rank beforePriority
    (fun s => if s = 1 then [slot 3] else nativePriority s) = false := by decide
""")
        print(name, result["result"], flush=True)


def check_priority_ties(jar, output):
    source = output / "PriorityTies.rebeca"
    source.write_text("""
reactiveclass Fast(3) {
    Fast() { self.run(0); self.run(1); }
    @globalPriority(1)
    msgsrv run(int payload) { assertion(payload == 0 || payload == 1); }
}
reactiveclass Slow(2) {
    Slow() { self.run(); }
    @globalPriority(3)
    msgsrv run() {}
}
main { Fast fast():(); Slow slow():(); }
""")
    directory = output / "priority-ties"
    generation = generate(jar, source, directory, "--aria")
    if generation.returncode or not (directory / "TimedModelChecker.cpp").is_file():
        raise ValueError(generation.stdout)
    result = compile_run(directory, ["-DPOR_DIAGNOSTICS"])
    log = (directory / "errors.log").read_text()
    ready = [(actor, int(slot)) for _, _, actor, slot in
             (line.split() for line in log.splitlines() if line.startswith("POR_READY_SLOT 1_0 "))]
    if result["result"] != "deadlock" or ready != [("fast", 0), ("fast", 1)]:
        raise ValueError((result, ready))
    indices = [index for _, index in ready]
    frames = [line.split()[2:] for line in log.splitlines()
              if line.startswith("POR_READY_FRAME 1_0 ")]
    expected = [["0", str(index), "1", "0", "0", "2147483647",
                 index.to_bytes(4, "little").hex()] for index in range(2)]
    if frames != expected:
        raise ValueError(("incorrect ready frame", frames, expected))
    def frame_term(frame):
        actor, index, message, sender, clock, deadline, payload = frame
        return f"⟨⟨{index}, {actor}, {message}, {clock}, {deadline}⟩, {sender}, {list(bytes.fromhex(payload))}⟩"
    native_frames = ", ".join(map(frame_term, frames))
    (output / "NativePriorityTies.lean").write_text(f"""import JournalReadyFrames

open AriaJournalDispatchSymbols

def fastSlot (index : Nat) : Scheduled := ⟨index, 0, 1, 0, 2147483647⟩
def slowSlot : Scheduled := ⟨2, 1, 1, 0, 2147483647⟩
def tiesRank (slot : Scheduled) : Int := if slot.actor = 0 then 1 else 3
def actorQueues : List (List Scheduled) := [[fastSlot 0, fastSlot 1], [slowSlot]]
def nativeTies : List Scheduled := ({indices} : List Nat).map fastSlot

theorem tiesExact : scanActorQueues tiesRank 1 actorQueues = nativeTies := by decide

open AriaJournalReadyFrames

def actualFrames : List Frame := [{native_frames}]
def referenceFrames : List Frame :=
  [⟨fastSlot 0, 0, [0, 0, 0, 0]⟩, ⟨fastSlot 1, 0, [1, 0, 0, 0]⟩]

theorem readyFramesChecked :
    checkFrames [0] (fun _ => referenceFrames) (fun _ => actualFrames) = true := by decide

example : checkFrames [0] (fun _ => referenceFrames)
    (fun _ => actualFrames.reverse) = false := by decide

example : checkPriorityTrace [0] tiesRank (fun _ => actorQueues.flatten)
    (fun _ => [fastSlot 0]) = false := by decide
""")
    print("both strongest-priority occurrences were dispatched; the weaker actor was deferred", flush=True)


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

def check_faulting_trial_fallback(jar, output):
    source = output / "FaultingTrial.rebeca"
    source.write_text("""
reactiveclass Candidate(2) {
    Candidate() { self.run(); }
    msgsrv run() {
        int value = ?(0, 2147483647);
        value++;
        assertion(value == 1);
    }
}
reactiveclass Other(2) {
    Other() { self.run(); }
    msgsrv run() { assertion(false); }
}
main { Candidate candidate():(); Other other():(); }
""")

    def verify(directory, *options):
        generation = generate(jar, source, directory, *options)
        if generation.returncode or not (directory / "TimedModelChecker.cpp").exists():
            raise ValueError(generation.stdout)
        return compile_run(directory, ["-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"])

    journal = output / "faulting-trial-journal"
    complete = output / "faulting-trial-full"
    with ThreadPoolExecutor(max_workers=2) as pool:
        trial = pool.submit(verify, journal, "--aria")
        full = pool.submit(verify, complete)
        reports = (trial.result(), full.result())
    diagnostics = (journal / "errors.log").read_text()
    if (reports[0] != reports[1] or reports[0]["result"] != "integer overflow"
            or "POR_TRIAL_FAULT_REJECT state=1 actor=candidate fault=numericOverflow" not in diagnostics
            or "POR_FULL state=1" not in diagnostics or "POR_COMMIT 1_0" in diagnostics):
        raise ValueError((reports, diagnostics))
    def graph_signature(directory):
        states, queues, transitions = parse_graph(directory)
        return states, queues, [ET.tostring(transition) for transition in transitions]

    if graph_signature(journal) != graph_signature(complete):
        raise ValueError("Faulting trial leaked a staged transition or skipped a replay choice")
    print("faulting partial trial restored the initial node and replayed all choices", flush=True)
    return source, diagnostics


def check_independent_terminal_fault(jar, output):
    source = output / "IndependentFault.rebeca"
    source.write_text("""
reactiveclass Safe(2) {
    statevars { int value; }
    Safe() { value = 0; self.run(); }
    msgsrv run() { value = 1; }
}
reactiveclass Faulty(2) {
    Faulty() { self.run(); }
    msgsrv run() { assertion(false); }
}
main { Safe good():(); Faulty bad():(); }
""")

    def verify(directory, *options):
        generation = generate(jar, source, directory, *options)
        if generation.returncode or not (directory / "TimedModelChecker.cpp").exists():
            raise ValueError(generation.stdout)
        return compile_run(directory, ["-DPOR_DIAGNOSTICS"])

    journal = output / "disjoint-fault-journal"
    with ThreadPoolExecutor(max_workers=2) as pool:
        reduced = pool.submit(verify, journal, "--aria")
        complete = pool.submit(verify, output / "disjoint-fault-full")
        reports = (complete.result(), reduced.result())
    diagnostics = (journal / "errors.log").read_text()
    if any(report["result"] != "assertion failed" for report in reports):
        raise ValueError(reports)
    if "POR_COMMIT 1_0 good 0," not in diagnostics:
        raise ValueError(("The disjoint action was not selected before the fault", diagnostics))
    print("disjoint selected action and full expansion both preserve the terminal fault", flush=True)


def check_transactional_cycle_rejection(jar, output):
    source = output / "TrialCycle.rebeca"
    source.write_text("""
reactiveclass Pulse(3) {
    statevars { int value; }
    Pulse() { value = 0; self.tick(); }
    msgsrv tick() { value = ?(1, 0); self.tick(); }
}
main { Pulse left():(); Pulse right():(); }
""")

    def graph(directory, options):
        generated = generate(jar, source, directory, *options)
        if generated.returncode or not (directory / "TimedModelChecker.cpp").exists():
            raise ValueError(generated.stdout)
        result = compile_run(directory, ["-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"])
        if result["result"] != "satisfied":
            raise ValueError(result)
        states, _, edges = parse_graph(directory)
        outgoing = Counter(
            (edge.find("messageserver").get("owner"), states[edge.get("destination")])
            for edge in edges if edge.get("source") == "1_0"
        )
        return result, outgoing

    with ThreadPoolExecutor(max_workers=2) as pool:
        full = pool.submit(graph, output / "trial-full", ())
        journal = pool.submit(graph, output / "trial-journal", ("--aria",))
        full_result, full_edges = full.result()
        journal_result, journal_edges = journal.result()

    log = (output / "trial-journal/errors.log").read_text().splitlines()
    initial_trials = [line for line in log if line.startswith("POR_ALTERNATIVE state=1 phase=trial ")]
    if (len(initial_trials) < 2 or "POR_FULL state=1" not in log
            or not any(line.startswith("POR_JOURNAL_CYCLE_REJECT state=1 target=1") for line in log)
            or any(line.startswith("POR_COMMIT 1_0 ") for line in log)):
        raise ValueError(("Expected the second outcome to reject the batch", log))
    if full_edges != journal_edges or full_result != journal_result:
        raise ValueError(("Rejected trials must not publish states or edges",
                          full_result, journal_result, full_edges, journal_edges))
    print("rejected nondeterministic trials leave the same graph as complete expansion", flush=True)


def check_divergent_choice(jar, output):
    source = ROOT / "tests/fixtures/JournalDivergentChoice.rebeca"
    directory = output / source.stem
    result = generate(jar, source, directory, "--aria-fault-audit")
    if "while loop needs an int counter below a literal bound" not in result.stdout \
            or (directory / "ProbeActor.cpp").is_file():
        raise ValueError(result.stdout)
    print("journal fragment rejected the divergent choice before C++ generation", flush=True)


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
    check_expression_fault_order(jar, output)
    check_signed_cast_guards(jar, output)
    check_array_casts(jar, output)
    check_json_cannot_hide_index_dependency(jar, output)
    check_native_time_boundary(jar, output)
    check_implicit_self_send(jar, output)
    check_case_sensitive_dispatch(jar, output)
    check_constructor_argument_order(jar, output)
    check_truncated_actor_candidate(jar, output)
    check_priority_snapshot(jar, output)
    check_priority_ties(jar, output)
    check_native_cycle_gate(jar, output)
    check_transactional_cycle_rejection(jar, output)
    check_independent_terminal_fault(jar, output)
    check_faulting_trial_fallback(jar, output)
    rejected(jar, output, "reset_counter", "int i = 0; while (i < 3) { i = 0; i++; }",
             "while loop needs an int counter below a literal bound")
    rejected(jar, output, "branch_increment", "int i = 0; while (i < 3) { if (i == 1) i++; }",
             "while loop needs an int counter below a literal bound")
    check_divergent_choice(jar, output)


if __name__ == "__main__":
    main()
