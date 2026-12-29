"""Compare normal first-error behavior with exhaustive branch auditing."""
import os
from pathlib import Path
import subprocess
import sys
import xml.etree.ElementTree as ET

from check_fault_aware_journal import ROOT, audit, compile_run, generate, read_actor_bindings, parse


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    src = ROOT / "tests/fixtures/JournalFirstFault.rebeca"
    jar = ROOT / "target/rmc-2.14.jar"
    full, online = out / "full", out / "online"
    rows, frames = audit(jar, src, full, actor_bindings=True)
    expected = {"1_0": [(0, 0, "fault", "assertion"), (0, 0, "advance", "2_0")],
                "2_0": [(-1, -1, "fault", "deadlock")]}
    if (rows != expected or read_actor_bindings(full) != [[0]] or
            frames != {("1_0", 0, 0): (0, "1", "0", "0", "2147483647", "-")}):
        raise ValueError((rows, frames))
    generated = generate(jar, src, online, "--aria")
    if generated.returncode or not (online / "TimedModelChecker.cpp").is_file():
        raise ValueError(generated.stdout)
    result = compile_run(online, ["-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"])
    graph = ET.parse(online / "statespace.xml").getroot()
    report = ET.parse(online / "report.xml").getroot()
    transitions = [(t.attrib["source"], t.attrib["destination"],
                    t.find("messageserver").attrib["title"].lower())
                   for t in report.findall("./counter-example-trace/transition")]
    log = (online / "errors.log").read_text().splitlines()
    if (result["result"] != "assertion failed" or result["states"] != 1
            or graph.findall("transition") or transitions != [("1_0", "assertion failed", "run")]
            or any(line.startswith("POR_COMMIT ") for line in log)
            or [x for x in log if x.startswith("POR_READY_FRAME ")] !=
               ["POR_READY_FRAME 1_0 0 0 1 0 0 2147483647 -"]):
        raise ValueError((result, transitions, log))
    # Recompile exactly the same generated online code. The normal executable
    # and its first-error diagnostics remain available for comparison.
    audited = compile_run(online, ["-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE",
                                   "-DARIA_JOURNAL_BRANCH_AUDIT", "-fsanitize=undefined",
                                   "-fno-sanitize-recover=all"], suffix="-branches")
    trace = (online / "errors-branches.log").read_text()
    if (audited["result"] != "audit completed" or parse(trace) != (rows, frames)
            or "POR_COMMIT " in trace):
        raise ValueError("Online branch audit differs from the independent full run")
    subprocess.run(["javac", "--release", "17", "-cp", jar, "-d", out,
                    ROOT / "tests/HandlerAstAudit.java"], check=True)
    subprocess.run(["java", "-cp", os.pathsep.join(map(str, (out, jar))),
                    "HandlerAstAudit", src, out / "First.json", "--journal-syntax"], check=True)
    (out / "FirstFault.lean").write_text((ROOT / "tests/fixtures/FirstFault.lean").read_text())
    print("Native traces verified. Lean input:", out / "FirstFault.lean")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
