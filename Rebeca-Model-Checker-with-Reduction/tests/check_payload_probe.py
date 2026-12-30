"""Run after check_queue_memory.py, using isolated copies of both generated builds."""
from pathlib import Path
import shutil
import sys
from run_cycle_barriers import ROOT, compile_run


def initial_terminal(logs):
    """Allow zero dispatches only for a complete terminal root."""
    audit = [line.strip() for line in logs if line.startswith("FTTS_AUDIT ")]
    if (len(audit) != 4 or audit[0] != "FTTS_AUDIT ROW 1_0"
            or audit[2:] != ["FTTS_AUDIT END_ROW 1_0", "FTTS_AUDIT COMPLETE"]
            or not any(line.startswith("PAYLOAD 1 ") for line in logs)
            or any(line.startswith(("SCOPE ", "POR_TRIAL ", "POR_COMMIT ",
                                    "POR_READY_", "PAYLOAD 0 ")) for line in logs)):
        return None
    if audit[1] == "FTTS_AUDIT QUIESCENT 1_0":
        return "deadlock"
    reason = audit[1].removeprefix("FTTS_AUDIT INITIAL_FAULT 1_0 ")
    if (reason != audit[1] and reason in {"assertion", "numericOverflow", "arrayBounds",
            "zeroDivisor", "invalidShift", "queueOverflow", "clockOverflow"}
            and not any(line.startswith("POR_") for line in logs)):
        return reason
    return None


def probe(root, mode, flags):
    out = root / ("probe-" + mode)
    out.mkdir()
    for path in (root / mode).iterdir():
        if path.suffix in (".h", ".cpp"):
            shutil.copyfile(path, out / path.name)
    # Enable the generator's built-in audit on unchanged translation units.
    report = compile_run(out, [*flags, "-DARIA_SCOPE_AUDIT"])
    for path in out.iterdir():
        if path.suffix in (".h", ".cpp") and path.read_bytes() != (root / mode / path.name).read_bytes():
            raise ValueError(f"generated source changed: {path.name}")
    if report["result"] != "audit completed":
        raise ValueError(report)
    logs = (out / "errors.log").read_text().splitlines(keepends=True)
    (root / (mode + ".scoped")).write_text("".join(logs))
    records = [line for line in logs if line.startswith("PAYLOAD ")]
    if not any(line.startswith("PAYLOAD 0 ") for line in records) and not initial_terminal(logs):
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
    return initial_terminal(logs)


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    terminal_full = probe(root, "full", ["-DARIA_BINDING_AUDIT", "-fsanitize=undefined", "-fno-sanitize-recover=all"])
    terminal_online = probe(root, "online", ["-DARIA_JOURNAL_BRANCH_AUDIT", "-DPOR_DIAGNOSTICS",
                           "-DEXPORT_STATE_SPACE"])
    if terminal_full != terminal_online:
        raise ValueError("initial outcome differs between full and online runs")
    fixture = "IdleScope.lean" if terminal_full == "deadlock" else "ScopedReplay.lean"
    shutil.copyfile(ROOT / "tests/fixtures" / fixture, root / "Scopes.lean")
    shutil.copyfile(ROOT / "tests/fixtures/GeneratedAudit.lean", root / "GeneratedAudit.lean")
