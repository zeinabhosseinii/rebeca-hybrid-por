"""Generate and validate full and online traces with automatic frame synthesis.

python3 tests/check_automatic_frames.py ~/Desktop/ARIA-Lean-Proofs [model.rebeca ...]
Requires the executable jar, Java 17, C++ and the mirrored Lean project.
"""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from check_initializer_bytecode import extract as extract_initializer
from check_native_replay import capture
from run_cycle_barriers import ROOT


def main(project, models):
    tests = ROOT / "tests"
    for module in (
        "JournalQueueProducer", "JournalInitializer", "JournalReport", "JournalCommitRank",
        "JournalAutomaticFrames", "JournalFrameIndependence", "JournalJavaArraySend",
        "JournalProjection", "JournalTypeVM", "JournalLocalEvidence", "JournalSyntaxCodec",
        "JournalNodeVM", "JournalSyntaxVM", "JournalPrimitives",
    ):
        mirror = (project / "AriaProofs" / f"{module}.lean").read_text()
        if mirror.replace("import AriaProofs.", "import ") != (tests / "lean" / f"{module}.lean").read_text():
            raise ValueError(f"Stale Lean mirror for {module}")
    subprocess.run(["lake", "build", "AriaProofs.JournalQueueProducer", "AriaProofs.JournalReport",
                    "AriaProofs.JournalNodeVM", "AriaProofs.JournalSyntaxVM",
                    "AriaProofs.JournalWorklistReplay", "AriaProofs.ScalarCppText"], cwd=project, check=True)
    choice = tests / "fixtures/JournalChoiceCommit.rebeca"
    stored = tests / "fixtures/JournalStoredActor.rebeca"
    null = tests / "fixtures/JournalNullReceiver.rebeca"
    pair = tests / "fixtures/JournalStoredActorPair.rebeca"
    effects = tests / "fixtures/JournalExpressionEffects.rebeca"
    sender = tests / "fixtures/JournalSenderClass.rebeca"
    cast = tests / "fixtures/JournalCastSend.rebeca"
    cast_fault = tests / "fixtures/JournalCastSendFault.rebeca"
    cast_commit = tests / "fixtures/JournalCastCommit.rebeca"
    scoped = tests / "fixtures/JournalScopedChoice.rebeca"
    outer = tests / "fixtures/JournalOuterInitializer.rebeca"
    queue = tests / "fixtures/JournalQueueProducer.rebeca"
    arrays = tests / "fixtures/JournalArrayCasts.rebeca"
    for model in models or [tests / "fixtures/JournalPair.rebeca", choice, stored, null, pair,
                            effects, sender, cast, cast_fault, cast_commit, scoped, outer, queue, arrays]:
        print(model, flush=True)
        with TemporaryDirectory() as tmp:
            out = Path(tmp) / "run"
            capture(model, out)
            subprocess.run([sys.executable, tests / "check_payload_probe.py", out], check=True)
            if model.samefile(effects) or model.samefile(sender) or model.samefile(cast):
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
            if model.samefile(stored) or model.samefile(null) or model.samefile(cast_fault):
                for mode in ("full", "online"):
                    attempts = [line.split()[7:] for line in (out / (mode + ".scoped")).read_text().splitlines()
                                if line.startswith("FTTS_AUDIT ATTEMPT ")]
                    expected = [["fault", "assertion"]]
                    if model.samefile(stored) or model.samefile(cast_fault):
                        expected.insert(0, ["advance", "2_0"])
                    if attempts != expected:
                        raise ValueError(f"{mode}: wrong receiver or fault order: {attempts}")
            fixtures = ["SyntaxVM", "NodeVM", "Projection", "QueueProducer", "GeneratedAudit"]
            if model.samefile(arrays):
                fixtures.append("ArrayCasts")
            if model.samefile(queue):
                fixtures.append("QueueFaults")
            if model.samefile(effects):
                fixtures.append("ExpressionFault")
            if any(model.samefile(f) for f in (stored, null, pair, cast_fault, cast_commit)):
                fixtures.append("StoredReceiverFault")
            if model.samefile(cast_fault) or model.samefile(cast_commit):
                fixtures.append("CastReceiverFault")
            if model.samefile(cast_commit):
                fixtures.append("CastCommit")
            if model.samefile(outer):
                extract_initializer(ROOT / "target/rmc-2.14.jar", out)
                for mode in ("full", "online"):
                    subprocess.run(["clang++", "-std=c++11", "-Werror=uninitialized",
                                    "-fsyntax-only", "ProbeActor.cpp"], cwd=out / mode, check=True)
                fixtures.append("OuterInitializer")
            if model.samefile(scoped) or model.samefile(outer):
                fixtures.append("ScopedChoice")
            if model.samefile(choice):
                fixtures.append("AutomaticFramesNegative")
            for name in fixtures:
                src = (tests / "fixtures" / f"{name}.lean").read_text()
                test = out / f"{name}.lean"
                test.write_text(src.replace("import Journal", "import AriaProofs.Journal")
                                .replace("import ScalarCppText", "import AriaProofs.ScalarCppText"))
                subprocess.run(["lake", "env", "lean", test], cwd=project, check=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), [Path(p).resolve() for p in sys.argv[2:]])
