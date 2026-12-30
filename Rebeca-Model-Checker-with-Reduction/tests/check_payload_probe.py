"""Run after check_queue_memory.py, using isolated copies of both generated builds."""
from pathlib import Path
import shutil
import sys
from run_cycle_barriers import ROOT, compile_run


def initial_deadlock(logs):
    # No execution is expected only for a complete, single quiescent root.
    audit = [line.strip() for line in logs if line.startswith("FTTS_AUDIT ")]
    return (audit == ["FTTS_AUDIT ROW 1_0", "FTTS_AUDIT QUIESCENT 1_0",
                      "FTTS_AUDIT END_ROW 1_0", "FTTS_AUDIT COMPLETE"]
            and any(line.startswith("PAYLOAD 1 ") for line in logs)
            and not any(line.startswith(("SCOPE ", "POR_TRIAL ", "POR_COMMIT ",
                                         "POR_READY_", "PAYLOAD 0 ")) for line in logs))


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
    if not any(line.startswith("PAYLOAD 0 ") for line in records) and not initial_deadlock(logs):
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
    return initial_deadlock(logs)


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    idle_full = probe(root, "full", ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    idle_online = probe(root, "online", ["-DARIA_JOURNAL_BRANCH_AUDIT", "-DPOR_DIAGNOSTICS",
                           "-DEXPORT_STATE_SPACE"])
    if idle_full != idle_online:
        raise ValueError("initial deadlock differs between full and online runs")
    fixture = "IdleScope.lean" if idle_full else "ScopedReplay.lean"
    shutil.copyfile(ROOT / "tests/fixtures" / fixture, root / "Scopes.lean")
