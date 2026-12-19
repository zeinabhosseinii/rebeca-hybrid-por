#!/usr/bin/env python3
"""Check FTTS ordering for equal-time messages carrying actor references."""

import argparse
import json
import os
import re
import struct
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


def layout_theorems(data, pointer_size, capacity):
    params, placements = [], []
    tag = {"boolean": "bool", "byte": "byte", "short": "short", "int": "int",
           "float": "float", "double": "double", "reference": "reference"}
    for marker, name, kind, dimensions, offset, width in data["fields"]:
        if marker != "field" or not name.isascii():
            raise ValueError("invalid AST layout row")
        params.append(f"⟨{json.dumps(name)}, .{tag[kind]}, {dimensions}⟩")
        placements.append(f"⟨{offset}, {width}⟩")
    arguments = f"{pointer_size} {capacity} params reported {data['ordinaryBytes']} {data['packedBits']}"
    return [
        "open AriaTypedFttsLayout AriaJavaLayoutLoop",
        f"def params : List Parameter := [{', '.join(params)}]",
        f"def reported : List Placement := [{', '.join(placements)}]",
        f"def layout : Export := ⟨reported, {data['ordinaryBytes']}, {data['packedBits']}⟩",
        f"theorem actualExport : loop {pointer_size} params 0 0 = some layout := by decide",
        f"theorem accepted : check {arguments} = true := "
        f"successful_export_checked {pointer_size} {capacity} params layout actualExport (by decide)",
        f"#check checked_layout {arguments} accepted",
        f"#check checked_ftts_tie {arguments} accepted",
        f"#check fun a b => comparisonCertificate a b {pointer_size} {capacity} params layout actualExport (by decide)",
        f"example : check {pointer_size} {capacity} params "
        f"(⟨1, 1⟩ :: reported) "
        f"{data['ordinaryBytes']} {data['packedBits']} = false := by decide",
    ]



def audit_mixed_layout(model, directory, jar, lean):
    classes = directory / "ast-classes"
    classes.mkdir()
    export = directory / "layout.json"
    pointer_size = struct.calcsize("P")
    run_tool(["javac", "--release", "17", "-cp", jar, "-d", classes,
              ROOT / "tests/HandlerAstAudit.java"], directory, "layout-javac.log")
    run_tool(["java", "-cp", os.pathsep.join(map(str, (classes, jar))), "HandlerAstAudit",
              model, "Sink", "receive", export, "--layout", str(pointer_size)], directory, "layout-java.log")
    data = json.loads(export.read_text())
    analyzer = (directory / "AbstractTimedRebecaAnalyzer.cpp").read_text()
    capacity = int(re.search(r'new SinkActor\(maxRebecID\+\+, "sink", 4, (\d+),', analyzer)[1])
    cases = [("mixed", data, capacity)]
    extra = directory / "ExtraLayout.rebeca"
    extra.write_text("""
reactiveclass Item(1) { Item() {} }
reactiveclass Probe(2) {
    Probe() {}
    msgsrv allScalars(boolean[9] flags, byte b, short s, double d, float f,
                      Item objectRef, boolean last, int[2][3] matrix) {}
    msgsrv noFields() {}
}
main { Item item():(); Probe probe():(); }
""")
    for handler in ("allScalars", "noFields"):
        extra_export = directory / f"{handler}.json"
        run_tool(["java", "-cp", os.pathsep.join(map(str, (classes, jar))), "HandlerAstAudit",
                  extra, "Probe", handler, extra_export, "--layout", str(pointer_size)],
                 directory, f"{handler}-java.log")
        extra_data = json.loads(extra_export.read_text())
        minimum = extra_data["ordinaryBytes"] + (extra_data["packedBits"] + 7) // 8
        cases.append((handler, extra_data, minimum))

    fixture = directory / "LayoutFixture.lean"
    lines = []
    for name, case, limit in cases:
        lines.extend([f"namespace {name}", *layout_theorems(case, pointer_size, limit),
                      f"end {name}"])
    fixture.write_text((ROOT / "tests/lean/NativeEmptyStorage.lean").read_text()
                       + "\n" + "\n".join(lines) + "\n")
    run_tool([lean, fixture], directory, "layout-lean.log")

    # Check that the actual comparator visits the offsets admitted by Lean.
    refs = [(offset, width) for _, _, kind, _, offset, width in data["fields"] if kind == "reference"]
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
