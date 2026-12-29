"""Generate and capture both native traces and the translated assertion body."""
from pathlib import Path
import sys
from check_native_replay import ROOT, capture


if __name__ == "__main__":
    directory = Path(sys.argv[1]).resolve()
    fixtures = ROOT / "tests/fixtures"
    capture(fixtures / "JournalIdentityCast.rebeca", directory)
    (directory / "AActor.cpp").write_bytes((directory / "online/AActor.cpp").read_bytes())
    (directory / "IdentityCast.lean").write_bytes((fixtures / "IdentityCast.lean").read_bytes())
