"""Exercise generated journal counters across signed and unsigned limits.

The 65-choice program is only generated. Runtime tests use four choices
and initialize the counters near their boundaries in temporary C++ copies.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as ET

from check_journal_fragment import ROOT, generate

SOURCE = """reactiveclass Branches(2) {
    Branches() { self.go(); }
    msgsrv go() {
        int i = 0;
        int x = 0;
        while (i < LIMIT) {
            x = ?(0, 1);
            i++;
        }
    }
}
main { Branches b():(); }
"""


def seed(path, before, after):
    text = path.read_text()
    if text.count(before) != 1:
        raise ValueError(f"Missing or ambiguous counter in {path.name}")
    path.write_text(text.replace(before, after))


def main(root):
    jar = ROOT / "target/rmc-2.14.jar"
    src = root / "Branches.rebeca"
    src.write_text(SOURCE.replace("LIMIT", "65"))
    large = root / "large"
    generate(jar, src, large, "--aria-fault-audit").check_returncode()
    if "choiceReplay.select(2)" not in (large / "BranchesActor.cpp").read_text():
        raise ValueError("The repeated binary choice was not generated")

    # Check admission and persistent storage for the separate state-ID bound.
    # Never try to materialize this graph in the test runner.
    store = root / "Store.rebeca"
    store.write_text((ROOT / "tests/fixtures/JournalIdCapacity.rebeca.in").read_text())
    generated = root / "store"
    generate(jar, store, generated, "--aria-fault-audit").check_returncode()
    body = (generated / "StoreActor.cpp").read_text()
    if "choiceReplay.select(2)" not in body or "_ref_bits.data(), (1 * INT_SIZE) * 64" not in body:
        raise ValueError("Expected 64 persistent binary choices")

    src.write_text(SOURCE.replace("LIMIT", "4"))
    run = root / "small"
    generate(jar, src, run, "--aria-fault-audit").check_returncode()
    analyzer = run / "AbstractTimedRebecaAnalyzer.cpp"
    seed(analyzer, "numberOfStates = 0;",
         'numberOfStates = std::getenv("PROBE_STATE_LIMIT") ? std::numeric_limits<long>::max() : 0;')
    seed(analyzer, "numberOfTransitions = 0;", "numberOfTransitions = 2147483647;")
    seed(run / "TimedModelChecker.cpp", "AriaAttemptIndex attempt = 0;",
         "AriaAttemptIndex attempt = 18446744073709551615ULL;")
    subprocess.run(["clang++", "-std=c++11", "-O0", "-pthread", "-fsanitize=undefined",
                    "-fno-sanitize-recover=all", *sorted(run.glob("*.cpp")), "-o", "execute"],
                   check=True, cwd=run)
    result = subprocess.run(["./execute"], check=True, cwd=run, text=True,
                            capture_output=True, timeout=30)
    report = ET.fromstring(result.stdout)
    total = int(report.findtext("system-info/reached-transitions"))
    attempts = [int(line.split()[5]) for line in result.stderr.splitlines()
                if line.startswith("FTTS_AUDIT ATTEMPT ")]
    promotions = [int(line.split()[5]) for line in result.stderr.splitlines()
                  if line.startswith("FTTS_AUDIT PROMOTED ")]
    # Initial storage plus all 16 successes, with a single distinct destination.
    expected = list(range(2**64 - 1, 2**64 + 15))
    if (report.findtext("checked-property/result") != "audit completed"
            or total != 2**31 + 16 or attempts != expected or promotions != expected):
        raise ValueError((total, attempts, promotions))
    exhausted = subprocess.run(["./execute"], check=True, cwd=run, text=True,
                               env={**os.environ, "PROBE_STATE_LIMIT": "1"},
                               capture_output=True, timeout=30)
    if (ET.fromstring(exhausted.stdout).findtext("checked-property/result") != "journal boundary mismatch"
            or "FTTS_AUDIT COMPLETE" in exhausted.stderr):
        raise ValueError("Exhausted state IDs must not give a successful audit")
    print(f"counter boundary passed, total={total}, attempts={attempts[0]}..{attempts[-1]}")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        main(Path(tmp))
