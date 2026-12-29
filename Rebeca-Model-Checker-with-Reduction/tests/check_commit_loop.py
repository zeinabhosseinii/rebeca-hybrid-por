"""Audit the candidate loop after preprocessing the generated translation unit."""
from pathlib import Path
import subprocess
import sys
from check_native_replay import capture, ROOT


def extract(out):
    for mode in ("ordinary", "audit"):
        flags = ["-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"]
        if mode == "audit":
            flags.append("-DARIA_JOURNAL_BRANCH_AUDIT")
        cpp = subprocess.check_output(
            ["g++", "-std=c++11", "-pthread", "-O2", *flags, "-E", "-P", "TimedModelChecker.cpp"],
            cwd=out / "online", text=True)
        start = cpp.index("void TimedModelChecker::doTimedModelChecking(")
        end = cpp.index("TimedModelChecker::JournalWords TimedModelChecker::journalWords", start)
        (out / (mode + ".cpp.txt")).write_text(cpp[start:end])
    (out / "CommitLoop.lean").write_bytes((ROOT / "tests/fixtures/CommitLoop.lean").read_bytes())


if __name__ == "__main__":
    directory = Path(sys.argv[1]).resolve()
    capture(ROOT / "tests/fixtures/JournalDuplicateCommit.rebeca", directory)
    extract(directory)
