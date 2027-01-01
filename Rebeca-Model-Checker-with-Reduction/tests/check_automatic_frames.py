"""Generate and validate full and online traces with automatic frame synthesis.

python3 tests/check_automatic_frames.py ~/Desktop/ARIA-Lean-Proofs [model.rebeca ...]
Requires the executable jar, Java 17, C++ and the mirrored Lean project.
"""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from check_native_replay import capture
from run_cycle_barriers import ROOT


def main(project, models):
    tests = ROOT / "tests"
    for module in ("JournalAutomaticFrames", "JournalFrameIndependence", "JournalJavaArraySend",
                   "JournalProjection", "JournalTypeVM", "JournalLocalEvidence", "JournalSyntaxCodec", "JournalNodeVM", "JournalSyntaxVM"):
        mirror = (project / "AriaProofs" / f"{module}.lean").read_text()
        if mirror.replace("import AriaProofs.", "import ") != (tests / "lean" / f"{module}.lean").read_text():
            raise ValueError(f"Stale Lean mirror for {module}")
    subprocess.run(["lake", "build", "AriaProofs.JournalLocalEvidence",
                    "AriaProofs.JournalNodeVM", "AriaProofs.JournalSyntaxVM"], cwd=project, check=True)
    choice = tests / "fixtures/JournalChoiceCommit.rebeca"
    stored = tests / "fixtures/JournalStoredActor.rebeca"
    null = tests / "fixtures/JournalNullReceiver.rebeca"
    pair = tests / "fixtures/JournalStoredActorPair.rebeca"
    effects = tests / "fixtures/JournalExpressionEffects.rebeca"
    sender = tests / "fixtures/JournalSenderClass.rebeca"
    for model in models or [tests / "fixtures/JournalPair.rebeca", choice, stored, null, pair,
                            effects, sender]:
        print(model, flush=True)
        with TemporaryDirectory() as tmp:
            out = Path(tmp) / "run"
            capture(model, out)
            subprocess.run([sys.executable, tests / "check_payload_probe.py", out], check=True)
            if model.samefile(effects) or model.samefile(sender):
                for mode in ("full", "online"):
                    lines = (out / (mode + ".scoped")).read_text().splitlines()
                    attempts = [line.split()[7:] for line in lines
                                if line.startswith("FTTS_AUDIT ATTEMPT ")]
                    if model.samefile(effects):
                        if attempts != [["fault", "numericOverflow"]]:
                            raise ValueError(f"{mode}: expected discarded-expression overflow: {attempts}")
                    elif (len(attempts) != 2 or any(a[:1] != ["advance"] for a in attempts)
                          or not any(line.startswith("FTTS_AUDIT QUIESCENT ") for line in lines)):
                        raise ValueError(f"{mode}: unexpected sender cast outcome: {attempts}")
            if model.samefile(stored) or model.samefile(null):
                for mode in ("full", "online"):
                    attempts = [line.split()[7:] for line in (out / (mode + ".scoped")).read_text().splitlines()
                                if line.startswith("FTTS_AUDIT ATTEMPT ")]
                    expected = [["fault", "assertion"]]
                    if model.samefile(stored):
                        expected.insert(0, ["advance", "2_0"])
                    if attempts != expected:
                        raise ValueError(f"{mode}: wrong receiver or fault order: {attempts}")
            fixtures = ["SyntaxVM", "NodeVM", "Projection", "GeneratedAudit"]
            if model.samefile(effects):
                fixtures.append("ExpressionFault")
            if any(model.samefile(f) for f in (stored, null, pair)):
                fixtures.append("StoredReceiverFault")
            if model.samefile(choice):
                fixtures.append("AutomaticFramesNegative")
            for name in fixtures:
                src = (tests / "fixtures" / f"{name}.lean").read_text()
                test = out / f"{name}.lean"
                test.write_text(src.replace("import Journal", "import AriaProofs.Journal"))
                subprocess.run(["lake", "env", "lean", test], cwd=project, check=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), [Path(p).resolve() for p in sys.argv[2:]])
