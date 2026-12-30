"""Run after check_queue_memory.py, using isolated copies of both generated builds."""
from pathlib import Path
import shutil
import sys
from run_cycle_barriers import ROOT, compile_run


def probe(root, mode, flags):
    out = root / ("probe-" + mode)
    out.mkdir()
    for path in (root / mode).iterdir():
        if path.suffix in (".h", ".cpp"):
            shutil.copyfile(path, out / path.name)
    path = out / "AbstractActor.cpp"
    code = path.read_text()
    for anchor, extra in [
        ("#include <limits>", (ROOT / "tests/fixtures/PayloadProbe.inc").read_text()),
        ("this->stateSize = stateSize;", "payloadProbe::check(this,true);"),
        ("long AbstractActor::execute() {", "payloadProbe::Scope auditScope(this);"),
    ]:
        if code.count(anchor) != 1:
            raise ValueError(anchor)
        code = code.replace(anchor, anchor + "\n" + extra)
    path.write_text(code)
    report = compile_run(out, flags)
    if report["result"] != "audit completed":
        raise ValueError(report)
    logs = (out / "errors.log").read_text().splitlines(keepends=True)
    (root / (mode + ".scoped")).write_text("".join(logs))
    records = [line for line in logs if line.startswith("PAYLOAD ")]
    if not any(line.startswith("PAYLOAD 0 ") for line in records):
        raise ValueError("no dispatch")
    (root / (mode + ".payload")).write_text("".join(records))
    (root / (mode + ".probe.trace")).write_text("".join(
        line for line in logs if not line.startswith(("PAYLOAD ", "SCOPE "))))
    def stable(trace):
        return [line for line in trace.read_text().splitlines()
                if not line.startswith("FTTS_TYPED_ADDRESS ")]
    if stable(root / (mode + ".probe.trace")) != stable(root / (mode + ".trace")):
        raise ValueError("probe changed native replay")
    print(mode, report, len(records))


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    probe(root, "full", ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    probe(root, "online", ["-DARIA_JOURNAL_BRANCH_AUDIT", "-DPOR_DIAGNOSTICS",
                           "-DEXPORT_STATE_SPACE"])
    shutil.copyfile(ROOT / "tests/fixtures/Scopes.lean", root / "Scopes.lean")
