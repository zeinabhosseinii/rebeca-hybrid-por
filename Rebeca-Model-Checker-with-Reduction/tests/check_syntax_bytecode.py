"""Extract the compiled list walker from the exact audit class used in replay."""
import re
import subprocess
import sys
from pathlib import Path


def extract(directory):
    text = subprocess.check_output(
        ["javap", "-p", "-c", "-classpath", str(directory), "HandlerAstAudit"], text=True)
    marker = "private static com.google.gson.JsonArray syntaxList("
    if text.count(marker) != 1:
        raise ValueError("ambiguous syntaxList")
    body = text.split(marker)[1].split("\n\n", 1)[0].split("Code:\n", 1)[1]
    # Keep resolved descriptors, offsets, targets and argument counts.
    lines = [" ".join(re.sub(r"#\d+", "#", line).split()) for line in body.splitlines()]
    (directory / "syntaxList.jvm").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    extract(Path(sys.argv[1]).resolve())
