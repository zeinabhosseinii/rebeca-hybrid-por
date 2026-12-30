"""Capture expanded changeOrder for the same two builds as native replay."""
from pathlib import Path
import subprocess
import sys
from check_native_replay import capture, ROOT


def extract(directory):
    for mode, flags in [
        ("full", ["-fsanitize=undefined", "-fno-sanitize-recover=all"]),
        ("online", ["-DARIA_JOURNAL_BRANCH_AUDIT", "-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"]),
    ]:
        cpp = subprocess.check_output(
            ["g++", "-std=c++11", "-pthread", "-O2", *flags, "-E", "-P",
             "AbstractTimedRebecaAnalyzer.cpp"], cwd=directory / mode, text=True)
        signature = "void AbstractTimedRebecaAnalyzer::changeOrder("
        if cpp.count(signature) != 1:
            raise ValueError("Expected one changeOrder definition")
        start = cpp.index(signature)
        end = cpp.index("int AbstractTimedRebecaAnalyzer::getNumberOfAlternatives(", start)
        (directory / (mode + ".queue.cpp")).write_text(cpp[start:end])
    (directory / "QueueMemory.lean").write_bytes((ROOT / "tests/fixtures/QueueMemory.lean").read_bytes())


if __name__ == "__main__":
    out = Path(sys.argv[1]).resolve()
    capture(ROOT / "tests/fixtures/JournalPair.rebeca", out)
    extract(out)
