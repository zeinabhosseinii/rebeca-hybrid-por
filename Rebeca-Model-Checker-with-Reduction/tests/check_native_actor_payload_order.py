#!/usr/bin/env python3
"""Check FTTS ordering for equal-time messages carrying actor references."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


MIXED = """
reactiveclass Item(1) {
    Item() {}
}
reactiveclass Sink(4) {
    knownrebecs { Item first; }
    Sink() {}
    msgsrv receive(int[2] prefix, boolean flag, Item actor, int suffix) {
        assertion(actor != first || !flag || prefix[0] != 7 || prefix[1] != 11 || suffix != 9,
                  "canonical reference dispatched first");
        assertion(false, "unexpected payload dispatched first");
    }
}
reactiveclass Source(2) {
    knownrebecs { Sink sink; Item first; Item second; }
    Source() { self.start(); }
    msgsrv start() {
        int[2] prefix;
        prefix[0] = 7;
        prefix[1] = 11;
        sink.receive(prefix, false, second, 2);
        sink.receive(prefix, true, first, 9);
    }
}
main {
    Item first():();
    Item second():();
    Sink sink(first):();
    Source source(sink, first, second):();
}
"""


def generated(model, directory, jar, metadata=None):
    directory.mkdir()
    args = ["java", "-jar", jar, "-s", model, "-e", "TIMED_REBECA",
            "-v", "2.3", "-o", directory]
    if metadata is not None:
        args += ["--aria", "--aria-json", metadata]
    run_tool(args, directory, "generate.log")
    if metadata is not None and "ARIA-JSON: loaded" not in (directory / "generate.log").read_text():
        raise ValueError("ARIA metadata was not loaded")


def ticket(directory, jar, mode, metadata=None):
    model = ROOT.parent / "ARIA/benchmarks/TicketService3.rebeca"
    generated(model, directory, jar, metadata)
    cpp = (directory / "TicketServiceActor.cpp").read_text()
    if "compareActorReferences(a, b)" not in cpp:
        raise ValueError("actor reference comparator missing in generated receiver")
    result = compile_run(directory)
    if result["result"] != "deadlock":
        raise ValueError((mode, result))
    print(mode, result, flush=True)


def mixed(directory, jar):
    model = directory.parent / "MixedPayload.rebeca"
    model.write_text(MIXED)
    generated(model, directory, jar)
    result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    report = (directory / "report.xml").read_text()
    if result["result"] != "assertion failed" or "canonical reference dispatched first" not in report:
        raise ValueError(result)
    print("mixed", result, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--rmc-jar", default=ROOT / "target/rmc-2.14.jar", type=Path)
    parser.add_argument("--ticket-json", required=True, type=Path)
    args = parser.parse_args()
    out, jar = args.output.resolve(), args.rmc_jar.resolve()
    out.mkdir()
    with ThreadPoolExecutor(max_workers=3) as executor:
        jobs = [executor.submit(ticket, out / "full", jar, "full"),
                executor.submit(ticket, out / "journal", jar, "journal", args.ticket_json.resolve()),
                executor.submit(mixed, out / "mixed", jar)]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
