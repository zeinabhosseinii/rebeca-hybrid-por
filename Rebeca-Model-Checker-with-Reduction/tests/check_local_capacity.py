"""Check the default counterexample at generation and scale both limits for execution."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys
import subprocess
import xml.etree.ElementTree as ET
from check_journal_fragment import generate
from run_cycle_barriers import ROOT, compile_run


def check(root, mode, option, flags):
    jar = ROOT / "target/rmc-2.14.jar"
    model = ROOT / "tests/fixtures/JournalLocalCapacity.rebeca"
    native = root / (mode + "-default")
    generate(jar, model, native, option).check_returncode()
    assert "#define ARIA_JOURNAL_FRAGMENT" in (native / "Types.h").read_text()
    assert "int hashmapSize = 24;" in (native / "Main.cpp").read_text()
    assert "_ref_n<16777216" in (native / "CounterActor.cpp").read_text()
    assert "1 << hashmapSize" in (native / "CounterActor.cpp").read_text()

    scaled = root / "Counter.rebeca"
    scaled.write_text(model.read_text().replace("16777216", "16"))
    work = root / mode
    generate(jar, scaled, work, option).check_returncode()
    main = work / "Main.cpp"
    main.write_text(main.read_text().replace("int hashmapSize = 24;", "int hashmapSize = 4;"))
    report = compile_run(work, flags + ["-DARIA_SCOPE_AUDIT", "-fsanitize=undefined", "-fno-sanitize-recover=all"])
    assert report["states"] == 16 and "heap overflow" in report["result"], report
    assert "Local state table full" in (work / "report.xml").read_text()
    assert "FTTS_AUDIT COMPLETE" not in (work / "errors.log").read_text()
    run = subprocess.run(["./execute", "-s", "5"], cwd=work, text=True,
                         capture_output=True, timeout=30, check=True)
    xml = ET.fromstring(run.stdout)
    assert xml.findtext("checked-property/result") == "audit completed", run.stdout
    assert xml.findtext("system-info/reached-states") == "17"
    assert "fault assertion" in run.stderr and "FTTS_AUDIT COMPLETE" in run.stderr, run.stderr[-450:]
    (root / (mode + ".partial")).write_bytes((work / "errors.log").read_bytes())
    (root / (mode + ".complete")).write_text(run.stderr)
    print(mode, "16 slots: incomplete; 32 slots: assertion reached")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(Path(tmp), "full", "--aria-fault-audit", ["-DARIA_BINDING_AUDIT"])
        check(Path(tmp), "online", "--aria", ["-DARIA_JOURNAL_BRANCH_AUDIT",
                                              "-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"])

        root = Path(tmp)
        jar = ROOT / "target/rmc-2.14.jar"
        subprocess.run(["javac", "--release", "17", "-cp", jar, "-d", root,
                        ROOT / "tests/HandlerAstAudit.java"], check=True)
        subprocess.run(["java", "-cp", os.pathsep.join(map(str, (root, jar))),
                        "HandlerAstAudit", root / "Counter.rebeca", root / "Model.json",
                        "--journal-syntax"], check=True)
        project = Path(sys.argv[1]).resolve()
        src = (ROOT / "tests/fixtures/LocalCapacityAudit.lean").read_text()
        test = root / "LocalCapacityAudit.lean"
        test.write_text(src.replace("import Journal", "import AriaProofs.Journal"))
        subprocess.run(["lake", "env", "lean", test], cwd=project, check=True)
