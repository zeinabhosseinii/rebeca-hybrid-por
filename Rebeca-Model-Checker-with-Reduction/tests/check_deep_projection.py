"""Reproduce the 1024-layer audit failure with JDK 17, Clang and Lean 4.

Run python3 tests/check_deep_projection.py ~/Desktop/ARIA-Lean-Proofs
after building the executable jar and mirroring the Lean modules.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from xml.etree import ElementTree

from check_journal_fragment import generate
from check_syntax_bytecode import extract
from run_cycle_barriers import ROOT


def main(project, work):
    os.environ["JAVA_TOOL_OPTIONS"] = os.environ.get("JAVA_TOOL_OPTIONS", "") + " -Xss64m"
    jar = ROOT / "target/rmc-2.14.jar"
    src = work / "Deep.rebeca"
    src.write_text("reactiveclass A(2) { A(){ self.go(); } msgsrv go(){ assertion(" +
                   "!" * 1030 + "false); } } main { A a():(); }")
    subprocess.run(["javac", "--release", "17", "-cp", jar, "-d", work,
                    ROOT / "tests/HandlerAstAudit.java"], check=True)
    subprocess.run(["java", "-cp", os.pathsep.join(map(str, (work, jar))),
                    "HandlerAstAudit", src, work / "Model.json", "--journal-syntax"], check=True)
    extract(work)
    for mode, option in (("full", "--aria-fault-audit"), ("online", "--aria")):
        path = work / mode
        generate(jar, src, path, option).check_returncode()
        flags = (["-DARIA_BINDING_AUDIT"] if mode == "full" else
                 ["-DARIA_JOURNAL_BRANCH_AUDIT", "-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"])
        subprocess.run(["/bin/sh", "-c", 'ulimit -S -s 65520 && exec "$@"', "compile",
                        "clang++", "-std=c++11", "-O0", "-pthread", "-fbracket-depth=8192",
                        "-DARIA_SCOPE_AUDIT", "-fsanitize=undefined", "-fno-sanitize-recover=all",
                        *flags, *sorted(path.glob("*.cpp")), "-o", "execute"], cwd=path, check=True)
        run = subprocess.run(["./execute"], cwd=path, check=True, capture_output=True, timeout=60)
        if (ElementTree.fromstring(run.stdout).findtext("checked-property/result") != "audit completed"
                or b"fault assertion" not in run.stderr):
            raise ValueError(f"{mode}: expected an audited assertion failure")
        (work / f"{mode}.scoped").write_bytes(run.stderr)
    subprocess.run(["lake", "build", "AriaProofs.JournalAutomaticFrames",
                    "AriaProofs.JournalNodeVM", "AriaProofs.JournalSyntaxVM"], cwd=project, check=True)
    for name in ("SyntaxVM", "NodeVM", "SyntaxCodec", "AutomaticFrames"):
        test = work / f"{name}.lean"
        contents = (ROOT / "tests/fixtures" / test.name).read_text()
        test.write_text(contents.replace("import Journal", "import AriaProofs.Journal"))
        subprocess.run(["lake", "env", "lean", "-s", "65536", test], cwd=project, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(sys.argv[1]).resolve(), Path(tmp))
