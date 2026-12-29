"""Cross-check a Lean-only constructor choice against two legal concrete runs."""
import json
import os
import subprocess
import sys
from pathlib import Path
from check_fault_aware_journal import ROOT, audit, read_actor_bindings


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    jar = ROOT / "target/rmc-2.14.jar"
    src = (ROOT / "tests/fixtures/JournalConstructorChoice.rebeca.in").read_text()
    subprocess.run(["javac", "--release", "17", "-cp", jar, "-d", out,
                    ROOT / "tests/HandlerAstAudit.java"], check=True)
    templates, literals = [], []
    for value in (7, 9):
        model = out / f"Fixed{value}.rebeca"
        model.write_text(src.replace("?(7, 9)", str(value)))
        directory = out / f"fixed{value}"
        rows, frames = audit(jar, model, directory, actor_bindings=True)
        expected = ({"1_0": [(0, 0, "advance", "2_0")],
                     "2_0": [(-1, -1, "fault", "deadlock")]} if value == 7 else
                    {"1_0": [(0, 0, "fault", "assertion")]})
        if (rows != expected or read_actor_bindings(directory) != [[0]] or
                frames != {("1_0", 0, 0): (0, "1", "0", "0", "2147483647", "-")}):
            raise ValueError((rows, frames))
        export = out / f"Fixed{value}.json"
        subprocess.run(["java", "-cp", os.pathsep.join(map(str, (out, jar))),
                        "HandlerAstAudit", model, export, "--journal-syntax"], check=True)
        tree = json.loads(export.read_text())
        assign = tree["classes"][0]["constructors"][0]["body"][1][0]
        if assign[:2] != ["binary", "="] or assign[3] != ["literal", ["type", "byte"], str(value)]:
            raise ValueError(assign)
        literals.append(assign.pop())
        templates.append(tree)
    if templates[0] != templates[1]:
        raise ValueError("Concrete programs differ beyond the chosen literal")
    assign.append(["choice", literals])
    (out / "ConstructorChoice.json").write_text(json.dumps(templates[1]) + "\n")
    (out / "ConstructorChoice.lean").write_text((ROOT / "tests/fixtures/ConstructorChoice.lean").read_text())
    print("Both concrete traces checked. Synthetic constructor AST written to", out)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
