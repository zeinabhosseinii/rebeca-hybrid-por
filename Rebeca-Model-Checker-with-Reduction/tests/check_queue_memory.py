"""Capture expanded changeOrder for the same two builds as native replay."""
from pathlib import Path
import subprocess
import sys
from check_native_replay import capture, ROOT


def extract(directory):
    for mode, flags in [
        ("full", ["-DARIA_BINDING_AUDIT", "-fsanitize=undefined", "-fno-sanitize-recover=all"]),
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
        actor = subprocess.check_output(
            ["g++", "-std=c++11", "-pthread", "-O2", *flags, "-E", "-P",
             "AbstractActor.cpp"], cwd=directory / mode, text=True)
        helper = "constexpr int ariaStorageLength(int length) {"
        alloc = "const int storageLength = ariaStorageLength(maxQueueLength);"
        if actor.count(helper) != 1 or actor.count(alloc) != 1:
            raise ValueError("Ambiguous storage helper or constructor")
        first, second = actor.index(helper), actor.index(alloc)
        excerpt = actor[first:actor.index("}", first)+1] + "\n" + actor[
            second:actor.index("this->stateSize = stateSize;", second)]
        (directory / (mode + ".allocation.cpp")).write_text(excerpt)
    (directory / "QueueMemory.lean").write_bytes((ROOT / "tests/fixtures/QueueMemory.lean").read_bytes())


if __name__ == "__main__":
    out = Path(sys.argv[1]).resolve()
    capture(ROOT / "tests/fixtures/JournalPair.rebeca", out)
    extract(out)
