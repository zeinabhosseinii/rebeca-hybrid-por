"""Capture both native logs without translating IDs, transitions or POR decisions."""
import os
from pathlib import Path
import subprocess
import sys
from check_fault_aware_journal import ROOT, generate, compile_run, instrument_actor_bindings


def capture(src, out):
    out.mkdir(parents=True, exist_ok=False)
    jar = ROOT / "target/rmc-2.14.jar"
    subprocess.run(["javac", "--release", "17", "-cp", jar, "-d", out,
                    ROOT / "tests/HandlerAstAudit.java"], check=True)
    subprocess.run(["java", "-cp", os.pathsep.join(map(str, (out, jar))),
                    "HandlerAstAudit", src, out / "Model.json", "--journal-syntax"], check=True)
    for mode, option in [("full", "--aria-fault-audit"), ("online", "--aria")]:
        directory = out / mode
        generate(jar, src, directory, option).check_returncode()
        flags = ["-DARIA_JOURNAL_BRANCH_AUDIT", "-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"]
        if mode == "full":
            instrument_actor_bindings(directory)
            flags = ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
        report = compile_run(directory, flags)
        if report["result"] != "audit completed":
            raise ValueError(report)
        (out / (mode + ".trace")).write_bytes((directory / "errors.log").read_bytes())
    (out / "Replay.lean").write_bytes((ROOT / "tests/fixtures/Replay.lean").read_bytes())


if __name__ == "__main__":
    capture(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
