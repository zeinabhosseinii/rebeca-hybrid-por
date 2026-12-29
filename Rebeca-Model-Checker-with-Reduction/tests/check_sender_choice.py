"""Generate SenderChoice.lean and its AST after comparing both native traces."""
import os
import subprocess
import sys
from pathlib import Path

from check_fault_aware_journal import ROOT, audit, compile_run, generate


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    jar = ROOT / "target/rmc-2.14.jar"
    fixtures = ROOT / "tests/fixtures"
    src = fixtures / "JournalSenderChoice.rebeca"
    subprocess.run(["javac", "--release", "17", "-cp", jar, "-d", out,
                    ROOT / "tests/HandlerAstAudit.java"], check=True)
    subprocess.run(["java", "-cp", os.pathsep.join(map(str, (out, jar))),
                    "HandlerAstAudit", src, out / "Sender.json", "--journal-syntax"], check=True)
    audit(jar, src, out / "full", actor_bindings=True)
    generate(jar, src, out / "online", "--aria").check_returncode()
    compile_run(out / "online", ["-DARIA_JOURNAL_BRANCH_AUDIT", "-DPOR_DIAGNOSTICS"])
    expected = """FTTS_AUDIT ROW 1_0
FTTS_AUDIT SLOTS 1_0 1 1
FTTS_AUDIT FRAME 1_0 1 0 1 1 0 2147483647 -
FTTS_AUDIT PROMOTED 1_0 1 0 0 1 1 0 2147483647 -
FTTS_AUDIT ATTEMPT 1_0 1 0 0 0 advance 2_0
FTTS_AUDIT END_ROW 1_0
FTTS_AUDIT ROW 2_0
FTTS_AUDIT SLOTS 2_0 0 1
FTTS_AUDIT FRAME 2_0 0 0 1 1 0 2147483647 -
FTTS_AUDIT PROMOTED 2_0 0 0 0 1 1 0 2147483647 -
FTTS_AUDIT ATTEMPT 2_0 0 0 0 1 fault assertion
FTTS_AUDIT PROMOTED 2_0 0 0 1 1 1 0 2147483647 -
FTTS_AUDIT ATTEMPT 2_0 0 0 1 1 advance 3_0
FTTS_AUDIT PROMOTED 2_0 0 0 2 1 1 0 2147483647 -
FTTS_AUDIT ATTEMPT 2_0 0 0 2 0 advance 3_0
FTTS_AUDIT END_ROW 2_0
FTTS_AUDIT ROW 3_0
FTTS_AUDIT QUIESCENT 3_0
FTTS_AUDIT END_ROW 3_0
FTTS_AUDIT COMPLETE""".splitlines()
    for mode in ("full", "online"):
        lines = (out / mode / "errors.log").read_text().splitlines()
        trace = [s for s in lines if s.startswith(("FTTS_AUDIT ", "POR_COMMIT "))]
        if trace != expected:
            raise ValueError((mode, trace))
    (out / "SenderChoice.trace").write_bytes((out / "online/errors.log").read_bytes())
    (out / "SenderChoice.lean").write_text((fixtures / "SenderChoice.lean").read_text())


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
