#!/usr/bin/env python3
"""Replay worklist events from an instrumented copy of generated C++."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET


def logged(command, cwd, name, **kwargs):
    with (cwd / name).open("w") as out:
        subprocess.run(command, cwd=cwd, stdout=out, stderr=subprocess.STDOUT,
                       check=True, **kwargs)


def instrument(path):
    code = path.read_text()
    old = """                if (reductionApplied && !candidateIsFull)
                    partialSuccessors.emplace(current.state, std::move(successors));"""
    new = """                if (reductionApplied && !candidateIsFull) {
                    auto inserted = partialSuccessors.emplace(current.state, std::move(successors));
                    cerr << " WL_COMMIT source=" << current.state->stateID
                         << " inserted=" << inserted.second << endl;
                    for (auto target : inserted.first->second)
                        cerr << " WL_EDGE source=" << current.state->stateID
                             << " target=" << target->stateID << endl;
                }"""
    assert code.count(old) == 1, "expected the single-bundle cycle proviso"
    code = code.replace(old, new)
    index = code.index("    return nonDetTrans;", code.index("long TimedModelChecker::executeRebec("))
    code = code[:index] + """    cerr << " WL_OUTCOME source=" << current.state->stateID
         << " sourceBundle=" << int(current.stateActiveBundleNumber)
         << " target=" << newState.state->stateID
         << " targetBundle=" << int(newState.stateActiveBundleNumber)
         << " fresh=" << bool(result & NEW_STATE)
         << " open=" << newState.state->openCount
         << " full=" << newState.state->porFullExpanded << endl;
""" + code[index:]
    path.write_text(code)


def audit(log):
    phases = {1: "queued"}
    partial = {}
    observed = set()
    outcomes, inserted = [], []
    source, phase, committing = None, None, False
    rejected = 0

    def reaches(start, goal):
        pending, seen = [start], set()
        while pending:
            vertex = pending.pop()
            if vertex == goal:
                return True
            if vertex not in seen:
                seen.add(vertex)
                pending.extend(partial.get(vertex, ()))
        return False

    for line in log.splitlines():
        words = line.split()
        if not words:
            continue
        event = words[0]
        if event not in {"POR_STATE", "POR_ALTERNATIVE", "WL_OUTCOME", "WL_COMMIT",
                         "WL_EDGE", "POR_TRIAL", "POR_FULL_BARRIER"}:
            continue
        fields = dict(piece.split("=", 1) for piece in words[1:])
        if event == "POR_STATE":
            assert source is None and not outcomes and not committing
            source = int(fields["state"])
            assert phases[source] == "queued" and source not in partial
            phases[source] = "expanding"
        if event == "POR_ALTERNATIVE":
            assert int(fields["state"]) == source
            phase = fields["phase"]
        if event == "WL_OUTCOME":
            assert int(fields["source"]) == source
            assert fields["sourceBundle"] == fields["targetBundle"] == "0"
            target = int(fields["target"])
            if fields["fresh"] == "1":
                assert target not in phases
                phases[target] = "queued"
            assert int(fields["open"]) == int(phases[target] == "queued")
            assert int(fields["full"]) == int(phases[target] == "full")
            observed.add((source, target))
            if phase == "trial":
                outcomes.append(target)
        if event == "WL_COMMIT":
            assert not committing and source is not None
            assert int(fields["source"]) == source and fields["inserted"] == "1"
            committing = True
        if event == "WL_EDGE":
            assert committing and int(fields["source"]) == source
            inserted.append(int(fields["target"]))
        if event == "POR_TRIAL":
            assert int(fields["state"]) == source and outcomes
            if fields["accepted"] == "0":
                assert not committing and source not in partial
                assert any(reaches(t, source) or phases[t] == "expanding" for t in outcomes)
                rejected += 1
            elif fields["exhaustive"] == "0":
                assert committing and outcomes == inserted and source not in partial
                for target in inserted:
                    assert target != source and not reaches(target, source)
                    assert phases[target] != "expanding"
                partial[source] = tuple(inserted)
                phases[source] = "partial"
                source = None
            else:
                assert not committing
            outcomes, inserted, committing = [], [], False
        if event == "POR_FULL_BARRIER":
            assert int(fields["state"]) == source and source not in partial
            phases[source] = "full"
            source = None
    assert source is None and not outcomes and not committing
    assert all(phase in {"full", "partial"} for phase in phases.values())
    assert all((state, target) in observed for state, targets in partial.items() for target in targets)
    trial_cycle = any(a != b and a in partial and b in partial and (b, a) in observed and
                      (b not in partial[a] or a not in partial[b]) for a, b in observed)
    return len(phases), len(partial), rejected, observed, trial_cycle


def run(root, output, model):
    folder = output / model.stem
    folder.mkdir()
    logged(["java", "-jar", root.parent / "ARIA/target/erdg-tool-0.1.0.jar",
            "file", model], folder, "aria.log",
           env=dict(os.environ, ARIA_PRUNE="1", ARIA_EXPORT="1"))
    dependency = folder / "output" / f"{model.stem}_pruned" / f"{model.stem}_conditional.json"
    native = folder / "native"
    logged(["java", "-jar", root / "target/rmc-2.14.jar", "-s", model,
            "-e", "TIMED_REBECA", "-v", "2.3", "--aria", "--aria-json",
            dependency, "-o", native], folder, "rmc.log")
    instrument(native / "TimedModelChecker.cpp")
    logged(["g++", "-std=c++11", "-pthread", "-O0", "-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE",
            *sorted(native.glob("*.cpp")), "-o", "execute"], native, "compile.log")
    result = subprocess.run(["./execute"], cwd=native, capture_output=True,
                            text=True, timeout=60, check=True)
    (folder / "report.xml").write_text(result.stdout)
    (folder / "worklist.log").write_text(result.stderr)
    report = ET.fromstring(result.stdout)
    assert report.findtext("checked-property/result") == "satisfied"
    states, partial, rejects, observed, trial_cycle = audit(result.stderr)
    graph = ET.parse(native / "statespace.xml")
    exported = {(int(edge.get("source").split("_")[0]), int(edge.get("destination").split("_")[0]))
                for edge in graph.findall("transition")}
    assert exported == observed
    assert states == int(report.findtext("system-info/reached-states"))
    assert partial > 0
    if model.stem == "PartialLoop":
        assert rejects > 0 and trial_cycle
    print(f"{model.stem}: {states} states, {partial} partial commits, {rejects} rejected trials",
          f"exported trial cycle: {trial_cycle}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root, output = args.root.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    models = [root / "tests/fixtures/PartialLoop.rebeca",
              root.parent / "ARIA/benchmarks/TelemetryShutdown.rebeca"]
    with ThreadPoolExecutor(max_workers=2) as executor:
        list(executor.map(lambda model: run(root, output, model), models))


if __name__ == "__main__":
    main()
