#!/usr/bin/env python3
"""Check FTTS ordering for equal-time messages carrying actor references."""

import argparse
import json
import os
import re
import struct
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


MIXED = """
reactiveclass Item(1) {
    Item() {}
}
reactiveclass Sink(4) {
    knownrebecs { Item first; }
    Sink() {}
    msgsrv receive(int[2] prefix, boolean flag, Item actor, int suffix) {
        assertion(actor != first || !flag || prefix[0] != 7 || prefix[1] != 11 || suffix != 9,
                  "canonical reference dispatched first");
        assertion(false, "unexpected payload dispatched first");
    }
}
reactiveclass Source(2) {
    knownrebecs { Sink sink; Item first; Item second; }
    Source() { self.start(); }
    msgsrv start() {
        int[2] prefix;
        prefix[0] = 7;
        prefix[1] = 11;
        sink.receive(prefix, false, second, 2);
        sink.receive(prefix, true, first, 9);
    }
}
main {
    Item first():();
    Item second():();
    Sink sink(first):();
    Source source(sink, first, second):();
}
"""


def generated(model, directory, jar, metadata=None):
    directory.mkdir()
    args = ["java", "-jar", jar, "-s", model, "-e", "TIMED_REBECA",
            "-v", "2.3", "-o", directory]
    if metadata is not None:
        args += ["--aria", "--aria-json", metadata]
    run_tool(args, directory, "generate.log")
    if metadata is not None and "ARIA-JSON: loaded" not in (directory / "generate.log").read_text():
        raise ValueError("ARIA metadata was not loaded")


def ticket(directory, jar, mode, metadata=None):
    model = ROOT.parent / "ARIA/benchmarks/TicketService3.rebeca"
    generated(model, directory, jar, metadata)
    cpp = (directory / "TicketServiceActor.cpp").read_text()
    if "compareActorReferences(a, b)" not in cpp:
        raise ValueError("actor reference comparator missing in generated receiver")
    result = compile_run(directory)
    if result["result"] != "deadlock":
        raise ValueError((mode, result))
    print(mode, result, flush=True)


def layout_theorems(signature, pointer_size, capacity, source, actor, handler):
    if not signature.isascii() or not source.isascii():
        raise ValueError("the fixture must use ASCII identifiers")
    return [
        "open AriaTypedFttsLayout AriaJavaLayoutLoop AriaExecutableLayout",
        f"def wire := {json.dumps(signature)}",
        "def formals := (decodeSignature wire).toOption.get (by native_decide)",
        f"def rebecaSource := {json.dumps(source)}",
        f"theorem signatureAccepted : checkSourceSignature rebecaSource \"{actor}\" \"{handler}\" "
        "formals = true := by native_decide",
        f"#check (signature_checked_exact rebecaSource \"{actor}\" \"{handler}\" formals).mp signatureAccepted",
        "def params : List Parameter := formals.map AstFormal.parameter",
        f"def certified := (computeFromSource rebecaSource \"{actor}\" \"{handler}\" "
        f"{pointer_size} {capacity} formals).get (by native_decide)",
        "#check certified.ast_matches_source",
        "#check source_layout_handler_exact",
        "def verified := certified.layout",
        f"#check checked_layout {pointer_size} {capacity} params verified.result.placements "
        "verified.result.ordinary verified.result.packed verified.accepted",
        f"#check fun a b => comparisonCertificate a b {pointer_size} {capacity} params "
        "verified.result verified.ran verified.fits",
        f"example : check {pointer_size} {capacity} params (⟨1, 1⟩ :: verified.result.placements) "
        "verified.result.ordinary verified.result.packed = false := by native_decide",
    ]


def audit_mixed_layout(model, directory, jar, lean):
    classes = directory / "ast-classes"
    classes.mkdir()
    export = directory / "signature.json"
    pointer_size = struct.calcsize("P")
    run_tool(["javac", "--release", "17", "-cp", jar, "-d", classes,
              ROOT / "tests/HandlerAstAudit.java"], directory, "layout-javac.log")
    run_tool(["java", "-cp", os.pathsep.join(map(str, (classes, jar))), "HandlerAstAudit",
              model, "Sink", "receive", export, "--layout"], directory, "layout-java.log")
    signature = export.read_text()
    analyzer = (directory / "AbstractTimedRebecaAnalyzer.cpp").read_text()
    capacity = int(re.search(r'new SinkActor\(maxRebecID\+\+, "sink", 4, (\d+),', analyzer)[1])
    cases = [("mixed", export, capacity, model, "Sink", "receive")]
    extra = directory / "ExtraLayout.rebeca"
    extra.write_text("""
interface Remote { msgsrv tick(); }
interface Signals { msgsrv noFields(); }
reactiveclass Item implements Remote (1) {
    Item() {}
    msgsrv tick() {}
}
reactiveclass Probe implements Signals (2) {
    Probe() {}
    msgsrv allScalars(boolean[9] flags, byte b, short s, double d, float f,
                      Remote objectRef, boolean last, int[2][3] matrix) {}
    msgsrv noFields() {}
}
main { Item item():(); Probe probe():(); }
""")
    for handler in ("allScalars", "noFields"):
        extra_export = directory / f"{handler}.json"
        run_tool(["java", "-cp", os.pathsep.join(map(str, (classes, jar))), "HandlerAstAudit",
                  extra, "Probe", handler, extra_export, "--layout"],
                 directory, f"{handler}-java.log")
        # These signatures are AST-only. The mixed case alone has a native buffer.
        cases.append((handler, extra_export, 2147483647, extra, "Probe", handler))

    # The compiler accepts this declaration; the audit rejects it before export.
    zero = directory / "ZeroExtent.rebeca"
    zero.write_text("reactiveclass Probe(1) { Probe() {} msgsrv check(int[0] empty) {} }\n"
                    "main { Probe probe():(); }\n")
    rejected = directory / "zero.json"
    failure = subprocess.run(
        ["java", "-cp", os.pathsep.join(map(str, (classes, jar))), "HandlerAstAudit",
         str(zero), "Probe", "check", str(rejected), "--layout"],
        cwd=directory, text=True, capture_output=True, timeout=60, check=False)
    if not failure.returncode or rejected.exists() or "requires positive array dimensions" not in failure.stderr:
        raise ValueError(f"zero-extent audit did not reject the signature: {failure.stderr}")

    # Build the verifier once. Its runtime inputs are files, not Lean source.
    proof_dir = ROOT / "tests/lean"
    module = directory / "NativeEmptyStorage.olean"
    run_tool([lean, "--root", proof_dir, "-o", module, proof_dir / "NativeEmptyStorage.lean"],
             directory, "layout-module.log")
    lean_path = os.pathsep.join(filter(None, (str(directory), os.environ.get("LEAN_PATH", ""))))
    audit = ["env", f"LEAN_PATH={lean_path}", lean, "--run", proof_dir / "LayoutAudit.lean"]
    results = {}
    for name, ast_file, limit, source_file, actor, handler in cases:
        log_name = f"{name}-layout.json"
        run_tool([*audit, source_file, ast_file, actor, handler, str(pointer_size), str(limit)],
                 directory, log_name)
        results[name] = json.loads((directory / log_name).read_text())
    (directory / "layout.json").write_text(json.dumps(results, indent=2) + "\n")

    tampered = directory / "tampered.json"
    changed = json.loads(signature)
    changed["fields"][0]["shape"] = [3]
    tampered.write_text(json.dumps(changed))
    failure = subprocess.run(
        [*map(str, audit), str(model), str(tampered), "Sink", "receive", str(pointer_size), str(capacity)],
        cwd=directory, text=True, capture_output=True, timeout=60, check=False)
    if not failure.returncode or failure.stdout or "disagrees with source" not in failure.stderr:
        raise ValueError(f"the executable verifier accepted a changed AST: {failure}")
    (directory / "tampered-layout.log").write_text(failure.stderr)

    fixture = directory / "LayoutFixture.lean"
    lines = []
    for name, ast_file, limit, source_file, actor, handler in cases:
        lines.extend([f"namespace {name}",
                      *layout_theorems(ast_file.read_text(), pointer_size, limit,
                                       source_file.read_text(), actor, handler),
                      f"end {name}"])
    lines.extend([
        "open AriaExecutableLayout",
        "def altered (change : AstFormal → AstFormal) := "
        "match mixed.formals with | [] => [] | first :: rest => change first :: rest",
        'def acceptedMixed := checkSourceSignature mixed.rebecaSource "Sink" "receive"',
        "example : acceptedMixed mixed.formals.reverse = false := by native_decide",
        "example : acceptedMixed (altered fun f => { f with parameter := "
        '{ f.parameter with name := "different" } }) = false := by native_decide',
        "example : acceptedMixed (altered fun f => { f with parameter := "
        "{ f.parameter with kind := .reference } }) = false := by native_decide",
        "example : acceptedMixed (altered fun f => { f with parameter := "
        "{ f.parameter with shape := [3] } }) = false := by native_decide",
    ])
    fixture.write_text((ROOT / "tests/lean/NativeEmptyStorage.lean").read_text()
                       + "\n" + "\n".join(lines) + "\n")
    run_tool([lean, fixture], directory, "layout-lean.log")
    if results["mixed"] != {
            "placements": [[0, 8], [0, 1], [8, pointer_size], [8 + pointer_size, 4]],
            "ordinaryBytes": 12 + pointer_size, "packedBits": 1}:
        raise ValueError("incorrect mixed layout")
    if results["allScalars"]["ordinaryBytes"] != 39 + pointer_size or results["allScalars"]["packedBits"] != 10:
        raise ValueError("incorrect multidimensional or packed-boolean layout")
    if results["noFields"] != {"placements": [], "ordinaryBytes": 0, "packedBits": 0}:
        raise ValueError("incorrect empty layout")

    # Check that the actual comparator visits the offsets admitted by Lean.
    fields = json.loads(signature)["fields"]
    refs = [placement for field, placement in
            zip(fields, results["mixed"]["placements"], strict=True) if field["kind"] == "reference"]
    if len(refs) != 1:
        raise ValueError("expected one reference field in the mixed fixture")
    offset, width = refs[0]
    cpp = directory / "SinkActor.cpp"
    anchor = "const int referenceOrder = compareActorReferences(a, b);"
    text = cpp.read_text()
    if text.count(anchor) != 1:
        raise ValueError("could not locate mixed payload comparator")
    cpp.write_text("#include <cstdlib>\n" + text.replace(anchor,
        f"if (offset != {offset} || sizeof(a) != {width} || maxParamLength != {capacity}) std::abort();\n"
        'std::cerr << "checked reference offset" << std::endl;\n' + anchor))


def mixed(directory, jar, lean):
    model = directory.parent / "MixedPayload.rebeca"
    model.write_text(MIXED)
    generated(model, directory, jar)
    if lean:
        audit_mixed_layout(model, directory, jar, lean)
    result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    report = (directory / "report.xml").read_text()
    if result["result"] != "assertion failed" or "canonical reference dispatched first" not in report:
        raise ValueError(result)
    if lean and "checked reference offset" not in (directory / "errors.log").read_text():
        raise ValueError("did not exercise generated reference comparison")
    print("mixed", result, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--rmc-jar", default=ROOT / "target/rmc-2.14.jar", type=Path)
    parser.add_argument("--lean", type=Path, help="Check actual AST layout and generated offsets")
    parser.add_argument("--ticket-json", required=True, type=Path)
    args = parser.parse_args()
    out, jar = args.output.resolve(), args.rmc_jar.resolve()
    out.mkdir()
    with ThreadPoolExecutor(max_workers=3) as executor:
        jobs = [executor.submit(ticket, out / "full", jar, "full"),
                executor.submit(ticket, out / "journal", jar, "journal", args.ticket_json.resolve()),
                executor.submit(mixed, out / "mixed", jar, args.lean.resolve() if args.lean else None)]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
