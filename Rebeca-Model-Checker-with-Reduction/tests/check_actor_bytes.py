"""Regenerate the actor reference fixture and check the emitted byte expressions.

Run with a built executable jar and a built standalone ARIA Lean project:
python3 tests/check_actor_bytes.py ~/Desktop/ARIA-Lean-Proofs
"""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_native_replay import capture
from check_fault_aware_journal import ROOT, generate


def check_template(project: Path, out: Path):
    generated = out / "two"
    generate(ROOT / "target/rmc-2.14.jar", ROOT / "tests/fixtures/JournalActorPayload.rebeca",
             generated, "--aria-fault-audit").check_returncode()
    template = ROOT / "src/main/resources/vtl/common/ReactiveClassCPPTemplate.vm"
    (out / "Actor.vm").write_bytes(template.read_bytes())
    (out / "TwoRefs.cpp").write_bytes((generated / "ProbeActor.cpp").read_bytes())
    source = (ROOT / "tests/fixtures/ActorByteTemplate.lean").read_text()
    test = out / "ActorByteTemplate.lean"
    test.write_text(source.replace("import Journal", "import AriaProofs.Journal"))
    subprocess.run(["lake", "env", "lean", test], cwd=project, check=True)


def check(project: Path):
    proofs = ROOT / "tests/lean"
    fixtures = ROOT / "tests/fixtures"
    for module in ("JournalActorBytes", "JournalJavaArraySend", "JournalWorklistReplay"):
        source = (proofs / f"{module}.lean").read_text()
        mirror = (project / "AriaProofs" / f"{module}.lean").read_text()
        if source != mirror.replace("import AriaProofs.", "import "):
            raise ValueError(f"stale Lean mirror: {module}")
    subprocess.run(["lake", "build", "AriaProofs.JournalActorBytes",
                    "AriaProofs.JournalWorklistReplay"], cwd=project, check=True)
    with TemporaryDirectory() as tmp:
        check_template(project, Path(tmp))
        out = Path(tmp) / "trace"
        capture(fixtures / "JournalConstructorReference.rebeca", out)
        subprocess.run([sys.executable, ROOT / "tests/check_payload_probe.py", out], check=True)
        for name in ("ActorByteAudit", "ScopedReplay", "GeneratedAudit"):
            src = (fixtures / f"{name}.lean").read_text()
            test = out / f"{name}.lean"
            test.write_text(src.replace("import Journal", "import AriaProofs.Journal"))
            subprocess.run(["lake", "env", "lean", test], cwd=project, check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
