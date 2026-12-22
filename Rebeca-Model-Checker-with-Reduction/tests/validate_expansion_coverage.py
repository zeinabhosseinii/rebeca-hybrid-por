#!/usr/bin/env python3
"""Compare committed expansion outcomes with a same-generated POR-off run."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import xml.etree.ElementTree as ET


def logged(command, path, log, **kwargs):
    with (path / log).open("w") as out:
        subprocess.run(command, cwd=path, stdout=out, stderr=subprocess.STDOUT,
                       check=True, **kwargs)


def instrument(path):
    code = path.read_text()
    marker = "                const PorCandidate& candidate = candidates[ci];"
    assert code.count(marker) == 1
    code = code.replace(marker, marker + '''
                cerr << "EXP_CHOICE state=" << current.state->stateID
                     << " actor=" << rebecs[r]->getName() << " slots=";
                for (int position : candidate.alternatives) cerr << position << ",";
                cerr << endl;''')
    # Record successful executions after the candidate's boundary check, so a
    # rejected inactive trial cannot consume an edge from the exported graph.
    restore = ("unmarshalRebecs(current.state->rebsIndex, "
               "current.state->shiftTimes[current.stateActiveBundleNumber].shift);")
    assert code.count(restore) == 2
    code = code.replace(restore, '''
#if defined(ARIA_JOURNAL_FRAGMENT) && defined(PO)
                    if (!stagedJournalOutcome)
#endif
                        cerr << "EXP_STEP state=" << current.state->stateID
                             << " actor=" << rebecs[r]->getName() << " slot=" << alternativesCounter << endl;
                    ''' + restore)
    path.write_text(code)


def parse_graph(directory):
    graph = ET.parse(directory / "statespace.xml")
    states = {}
    queues = {}
    for state in graph.findall("state"):
        sid = state.get("id")
        assert sid.endswith("_0"), sid
        data = []
        queues[sid] = {}
        for rebec in state.findall("rebec"):
            variables = tuple((v.text, tuple(sorted(v.attrib.items())))
                              for v in rebec.findall("statevariables/variable"))
            queue = tuple((q.text, tuple(sorted(q.attrib.items())))
                          for q in rebec.findall("queue/message"))
            actor = rebec.get("name")
            queues[sid][actor] = queue
            data.append((actor, rebec.findtext("now"), variables, queue))
        states[sid] = state.get("atomicpropositions", ""), tuple(data)
    assert len(set(states.values())) == len(states), "state identity is not exact"
    return states, queues, graph.findall("transition")


def collect(directory):
    states, queues, transitions = parse_graph(directory)
    pending = iter(transitions)
    result = {}
    chosen = None
    trial = []
    skipped = 0

    def choice_key(sid, actor, slot):
        queue = queues[sid][actor]
        return actor, (queue[slot], *queue[:slot], *queue[slot + 1:])

    for line in (directory / "diagnostics.log").read_text().splitlines():
        parts = line.split()
        if not parts or parts[0] not in {"POR_STATE", "EXP_CHOICE", "EXP_STEP",
                                        "POR_TRIAL", "POR_FULL", "POR_EQUIVALENT_SKIP",
                                        "POR_IDENTITY_REJECT", "POR_COMMITTED_STEP"}:
            continue
        event = parts[0]
        row = dict(piece.split("=", 1) for piece in parts[1:])
        sid = row["state"] + "_0"
        data = result.setdefault(sid, {"all": set(), "fallback": set()})
        if event == "POR_STATE":
            assert chosen is None and not trial
        elif event == "EXP_CHOICE":
            assert chosen is None and not trial
            chosen = {choice_key(sid, row["actor"], int(s))
                      for s in row["slots"].strip(",").split(",")}
        elif event in {"EXP_STEP", "POR_COMMITTED_STEP"}:
            edge = next(pending)
            assert edge.get("source") == sid
            assert edge.find("messageserver").get("owner") == row["actor"]
            key = choice_key(sid, row["actor"], int(row["slot"]))
            observed = key, states[edge.get("destination")]
            data["all"].add(observed)
            if chosen is None:
                data["fallback"].add(observed)
            else:
                trial.append(observed)
        elif event == "POR_EQUIVALENT_SKIP":
            skipped += 1
        elif event == "POR_IDENTITY_REJECT":
            assert chosen is not None and not trial
            chosen = None
        elif event == "POR_TRIAL":
            assert chosen is not None
            if row["accepted"] == "1":
                assert "decision" not in data
                data.update(decision="full trial" if row["exhaustive"] == "1" else "partial",
                            selected=chosen, committed=set(trial))
            chosen, trial = None, []
        elif event == "POR_FULL":
            assert "decision" not in data
            data.update(decision="fallback")
    assert next(pending, None) is None
    assert chosen is None and not trial and set(result) == set(states)
    return states, result, skipped


def run(root, output, model):
    logged(["java", "-jar", root.parent / "ARIA/target/erdg-tool-0.1.0.jar",
            "file", model], output, "aria.log",
           env=dict(os.environ, ARIA_PRUNE="1", ARIA_EXPORT="1"))
    dep = output / f"output/{model.stem}_pruned/{model.stem}_conditional.json"
    reduced = output / "journal"
    logged(["java", "-jar", root / "target/rmc-2.14.jar", "-s", model,
            "-e", "TIMED_REBECA", "-v", "2.3", "--aria", "--aria-json",
            dep, "-o", reduced], output, "rmc.log")
    instrument(reduced / "TimedModelChecker.cpp")
    full = output / "full"
    shutil.copytree(reduced, full)
    config = full / "Config.h"
    data = config.read_text()
    assert data.count("#define PO\n") == 1
    config.write_text(data.replace("#define PO\n", "// POR off\n"))

    def execute(directory):
        logged(["g++", "-std=c++11", "-pthread", "-O0", "-DPOR_DIAGNOSTICS",
                "-DEXPORT_STATE_SPACE", *sorted(directory.glob("*.cpp")), "-o", "execute"],
               directory, "build.log")
        result = subprocess.run(["./execute"], cwd=directory, text=True, capture_output=True,
                                check=True, timeout=60)
        (directory / "report.xml").write_text(result.stdout)
        (directory / "diagnostics.log").write_text(result.stderr)
        assert ET.fromstring(result.stdout).findtext("checked-property/result") == "satisfied"
        return collect(directory)

    with ThreadPoolExecutor(max_workers=2) as executor:
        (fs, fr, _), (rs, rr, skipped) = executor.map(execute, (full, reduced))
    index = {value: sid for sid, value in fs.items()}
    counters = dict(partial=0, full_trial=0, fallback=0, nondet=0, duplicate_skips=skipped)
    for sid, signature in rs.items():
        expected = fr[index[signature]]["fallback"]
        row = rr[sid]
        assert row["all"] <= expected, (sid, "a trial invented a transition")
        decision = row["decision"]
        if decision == "fallback":
            assert row["fallback"] == expected, (sid, "fallback lost an outcome")
            counters["fallback"] += 1
        else:
            assert row["committed"] == {edge for edge in expected if edge[0] in row["selected"]}, (
                sid, "trial lost an outcome")
            assert {edge[0] for edge in row["committed"]} == row["selected"]
            if decision == "full trial":
                assert row["committed"] == expected, (sid, "full trial lost an action")
                counters["full_trial"] += 1
            else:
                counters["partial"] += 1
            if any(sum(key == choice for key, _ in row["committed"]) > 1
                   for choice in row["selected"]):
                counters["nondet"] += 1
    initial = rr["1_0"]
    assert initial["decision"] == "partial"
    expected_payloads = {"choose(7)", "choose(9)"}
    heads = {frame[0][0] for (actor, frame) in initial["selected"] if actor == "worker"}
    assert heads == expected_payloads, heads
    for choice in initial["selected"]:
        assert sum(key == choice for key, _ in initial["committed"]) == 2, choice
    assert counters["partial"] and counters["fallback"] and counters["nondet"] and skipped
    print(f"Full {len(fs)} states; journal {len(rs)} states; {counters}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--model", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root, output = args.root.resolve(), args.output.resolve()
    model = args.model.resolve() if args.model else root / "tests/fixtures/ExpansionCoverage.rebeca"
    output.mkdir(parents=True, exist_ok=True)
    run(root, output, model)


if __name__ == "__main__":
    main()
