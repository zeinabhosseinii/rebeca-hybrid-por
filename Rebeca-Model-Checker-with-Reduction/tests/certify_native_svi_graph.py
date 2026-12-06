#!/usr/bin/env python3
"""Build a Lean observation certificate for two exhausted native SVI graphs."""

import argparse
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_expansion_coverage import parse_graph
from validate_local_svi_gate import prepare_case, scalar_expression_variant, svi_choices


def instrument(directory):
    path = directory / "TimedModelChecker.cpp"
    cpp = path.read_text()
    chosen = "TIME_TYPE currentTime = prepareWithNewState();"
    stopped = ('if (nextRebecTime == MAX_TIME) {\n'
               '        current = newState;\n'
               '        throw DeadlockException("Deadlock");\n'
               '    }')
    if cpp.count(chosen) != 1 or cpp.count(stopped) != 1:
        raise ValueError(f"{directory}: expected one native worklist and terminal guard")
    cpp = cpp.replace(chosen, chosen + '''
        std::cerr << "CERT_EXPANDED " << current.state->stateID << "_"
                  << current.stateActiveBundleNumber << std::endl;''')
    cpp = cpp.replace(stopped, '''if (nextRebecTime == MAX_TIME) {
        std::cerr << "CERT_DEADLOCK " << newState.state->stateID << "_"
                  << newState.stateActiveBundleNumber << std::endl;
    }''')
    path.write_text(cpp)


def run(directory):
    instrument(directory)
    report = compile_run(directory, ["-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"])
    if report["result"] != "satisfied":
        raise ValueError((directory, "worklist did not finish", report))
    states, queues, transitions = parse_graph(directory)
    log = directory / "errors.log"
    lines = log.read_text().splitlines()
    expanded = [line.split()[1] for line in lines if line.startswith("CERT_EXPANDED ")]
    deadlocks = {line.split()[1] for line in lines if line.startswith("CERT_DEADLOCK ")}
    if len(expanded) != len(states) or set(expanded) != states.keys():
        raise ValueError((directory, "export and completed worklist disagree", report))
    if report["states"] != len(states):
        raise ValueError((directory, "state count differs from export", report))
    edges = {
        (row.get("source"), row.get("destination"),
         tuple(sorted(row.find("messageserver").attrib.items())))
        for row in transitions
    }
    if not all(s in states and t in states for s, t, _ in edges):
        raise ValueError((directory, "unknown edge endpoint"))
    if deadlocks != states.keys() - {s for s, _, _ in edges}:
        raise ValueError((directory, "deadlocks differ from terminal vertices"))
    if any(dict(metadata).get("arrival") != "0" or dict(metadata).get("deadline") != "infinity"
           for actors in queues.values() for queue in actors.values() for _, metadata in queue):
        raise ValueError((directory, "certificate expects untimed queued frames"))
    return states, deadlocks, edges, svi_choices(log), report


def graph_rows(result, state_ids, labels, actions):
    states, deadlocks, edges, _, _ = result
    initial = state_ids[states["1_0"]]
    outgoing = defaultdict(set)
    edges = sorted((state_ids[states[s]], state_ids[states[t]], actions[action])
                   for s, t, action in edges)
    for source, target, _ in edges:
        outgoing[source].add(target)
    order = [initial]
    known = {initial}
    pending = deque(order)
    while pending:
        for target in sorted(outgoing[pending.popleft()] - known):
            known.add(target)
            pending.append(target)
            order.append(target)
    if len(order) != len(states):
        raise ValueError("The export contains states disconnected from its initial state")
    observations = []
    for sid, (propositions, actors) in states.items():
        key = (sid in deadlocks, propositions, tuple((name, fields) for name, _, fields, _ in actors))
        label = labels.setdefault(key, len(labels))
        observations.append((state_ids[states[sid]], label))
    return dict(initial=initial, edges=edges, order=order[1:], observations=sorted(observations))


def emit(path, module, full, reduced):
    def definition(name, graph):
        return f"""def {name} : Graph where
  initial := {graph['initial']}
  edges := {graph['edges']}
  order := {graph['order']}
  observations := {graph['observations']}
"""
    path.write_text(f"""import {module}

open AriaNativeGraph

{definition('fullGraph', full)}
{definition('journalGraph', reduced)}
theorem comparisonChecked : checkedPair fullGraph journalGraph = true := by decide

theorem sameReachableObservations (bad : Nat → Prop) :
    fullGraph.hasError bad ↔ journalGraph.hasError bad :=
  checked_pair_preserves_observations comparisonChecked bad

#print axioms sameReachableObservations
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    parser.add_argument("--model", type=Path, help="untimed model that exercises local SVI")
    parser.add_argument("--module", choices=("NativeGraphCertificate", "AriaProofs.NativeGraphCertificate"),
                        default="NativeGraphCertificate")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    os.environ.update(ARIA_PRUNE="1", ARIA_EXPORT="1")
    source = (ROOT / "tests/fixtures/ConditionalLocalSvi.rebeca").read_text()
    variants = ({args.model.stem: args.model.read_text()} if args.model else
                {"local": source, "scalars": scalar_expression_variant(source)})
    for name, program in variants.items():
        journal, full = prepare_case(output / name, program, args.rmc_jar.resolve())
        with ThreadPoolExecutor(max_workers=2) as pool:
            unpruned, pruned = pool.map(run, (full, journal))
        if not pruned[3]:
            raise ValueError((name, "no local SVI choice was committed"))
        state_ids = {signature: i for i, signature in enumerate(unpruned[0].values())}
        labels = {}
        actions = {action: i for i, action in enumerate(sorted({a for _, _, a in unpruned[2]}))}
        full_graph = graph_rows(unpruned, state_ids, labels, actions)
        journal_graph = graph_rows(pruned, state_ids, labels, actions)
        emit(output / f"{name}Certificate.lean", args.module, full_graph, journal_graph)
        legend = {"observations": list(labels), "actions": list(actions)}
        (output / name / "labels.json").write_text(json.dumps(legend, indent=2) + "\n")
        print(name, "full", unpruned[4], "journal", pruned[4], "observation labels", len(labels), flush=True)


if __name__ == "__main__":
    main()
