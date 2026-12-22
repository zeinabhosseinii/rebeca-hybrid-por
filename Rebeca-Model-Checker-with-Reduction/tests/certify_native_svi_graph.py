#!/usr/bin/env python3
"""Build a Lean observation certificate for two exhausted native SVI graphs."""

import argparse
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import shutil
import xml.etree.ElementTree as ET
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run
from validate_expansion_coverage import parse_graph
from validate_local_svi_gate import prepare_case, scalar_expression_variant, svi_choices


def instrument(directory, record_errors=False):
    path = directory / "TimedModelChecker.cpp"
    cpp = path.read_text()
    chosen = "TIME_TYPE currentTime = prepareWithNewState();"
    stopped = ('if (!hasPending) {\n'
               '        current = newState;\n'
               '        throw DeadlockException("Deadlock");\n'
               '    }')
    if cpp.count(chosen) != 1 or cpp.count(stopped) != 1:
        raise ValueError(f"{directory}: expected one native worklist and terminal guard")
    cpp = cpp.replace(chosen, chosen + '''
        std::cerr << "CERT_EXPANDED " << current.state->stateID << "_"
                  << current.stateActiveBundleNumber << std::endl;''')
    cpp = cpp.replace(stopped, '''if (!hasPending) {
        std::cerr << "CERT_DEADLOCK " << newState.state->stateID << "_"
                  << newState.stateActiveBundleNumber << std::endl;
    }''')
    # Exhaustive audit represents drained states as terminal graph rows.
    cpp = cpp.replace("if (trialSlot >= 0 && hasPending) {", "if (trialSlot >= 0) {")
    if record_errors:
        dispatch = r"(?m)^(?P<indent>[ \t]*)nonDetTrans = executeRebec\(r\);$"
        if len(list(re.finditer(dispatch, cpp))) != 2:
            raise ValueError(f"{directory}: expected a trial and a full dispatch")
        loops = "&& !reductionApplied;"
        alternatives = "ai < candidate.alternatives.size();"
        if cpp.count(loops) != 2 or cpp.count(alternatives) != 1:
            raise ValueError(f"{directory}: unexpected partial expansion loops")
        cpp = cpp.replace("bool reductionApplied = false;",
                          "bool reductionApplied = false;\n        bool auditFaultBarrier = false;")
        cpp = cpp.replace(loops, "&& !reductionApplied && !auditFaultBarrier;")
        cpp = cpp.replace(alternatives, "ai < candidate.alternatives.size() && !auditFaultBarrier;")
        wrapper = """const std::string faultAction = rebecs[r]->activeAction();
const std::string faultOwner = rebecs[r]->getName();
const std::string faultSender = rebecs[rebecs[r]->senderQueue[0]]->getName();
const auto recordFault = [&](const char* kind) {
    std::cerr << "CERT_EVENT " << current.state->stateID << "_"
              << current.stateActiveBundleNumber << " " << kind << " "
              << faultOwner << " " << faultSender << " " << faultAction << std::endl;
    unmarshalRebecs(current.state->rebsIndex,
        current.state->shiftTimes[current.stateActiveBundleNumber].shift);
    AUDIT_BARRIER
};
try {
    nonDetTrans = executeRebec(r);
} catch (const AssertionFailedException&) {
    recordFault("assertion");
    nonDetTrans = 0;
    continue;
} catch (const QueueOverflowException&) {
    recordFault("overflow");
    nonDetTrans = 0;
    continue;
}"""
        for index, match in reversed(list(enumerate(re.finditer(dispatch, cpp)))):
            event = "CERT_TRIAL_FAULT" if index == 0 else "CERT_ERROR"
            barrier = "auditFaultBarrier = true; provisoSatisfied = false;" if index == 0 else ""
            body = wrapper.replace("CERT_EVENT", event).replace("AUDIT_BARRIER", barrier)
            replacement = "\n".join(match["indent"] + line for line in body.splitlines())
            cpp = cpp[:match.start()] + replacement + cpp[match.end():]
    path.write_text(cpp)


def run(directory, record_errors=False):
    instrument(directory, record_errors)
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
    if any(dict(metadata).get("arrival") != "0" or dict(metadata).get("deadline") != "infinity"
           for actors in queues.values() for queue in actors.values() for _, metadata in queue):
        raise ValueError((directory, "certificate expects untimed queued frames"))

    faults = {}
    for line in lines:
        if not line.startswith("CERT_ERROR "):
            continue
        _, source, kind, owner, sender, action = line.split()
        if not record_errors or source not in states or kind not in {"assertion", "overflow"}:
            raise ValueError((directory, "invalid error edge", line))
        sink = f"error:{kind}"
        signature = tuple(sorted(dict(owner=owner, sender=sender, title=action).items()))
        edges.add((source, sink, signature))
        faults[sink] = kind
    if deadlocks != states.keys() - {s for s, _, _ in edges}:
        raise ValueError((directory, "deadlocks differ from ordinary terminal vertices"))
    for sink, kind in faults.items():
        # This reserved atomic label can't collide with a native state.
        states[sink] = (f"@native-error:{kind}", ())
    return states, deadlocks, edges, svi_choices(log), report, set(faults.values())


def graph_rows(result, state_ids, labels, actions):
    states, deadlocks, edges, _, _, _ = result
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


def emit(path, module, full, reduced, faults=()):
    def definition(name, graph):
        return f"""def {name} : Graph where
  initial := {graph['initial']}
  edges := {graph['edges']}
  order := {graph['order']}
  observations := {graph['observations']}
"""
    fault_theorems = []
    for kind, vertex, label in faults:
        fault_theorems.append(f"""
-- Native {kind} sink recorded by both executables.
theorem recorded_{kind} :
    fullGraph.hasError (· = {label}) ∧ journalGraph.hasError (· = {label}) := by
  have fullChecked : fullGraph.checked = true := by decide
  have reachable : Path fullGraph.step fullGraph.initial {vertex} :=
    (checked_vertices_exact fullGraph fullChecked {vertex}).mp (by decide)
  have failure : fullGraph.hasError (· = {label}) := ⟨{vertex}, {label}, reachable, by decide, rfl⟩
  exact ⟨failure, (sameReachableObservations (· = {label})).mp failure⟩

#print axioms recorded_{kind}
""")
    fault_proofs = "".join(fault_theorems)
    path.write_text(f"""import {module}

open AriaNativeGraph AriaCond

{definition('fullGraph', full)}
{definition('journalGraph', reduced)}
theorem comparisonChecked : checkedPair fullGraph journalGraph = true := by decide

theorem sameReachableObservations (bad : Nat → Prop) :
    fullGraph.hasError bad ↔ journalGraph.hasError bad :=
  checked_pair_preserves_observations comparisonChecked bad

#print axioms sameReachableObservations
{fault_proofs}""")


def native_error_control(directory, expected):
    report = compile_run(directory, ["-DPOR_DIAGNOSTICS"])
    case = ET.parse(directory / "report.xml").getroot()
    if report["result"] not in expected or not case.findall("counter-example-trace/state"):
        raise ValueError((directory, "unexpected uninstrumented verdict", report))
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--errors", action="store_true", help="check the deterministic native error fixtures")
    options.add_argument("--model", type=Path, help="untimed model that exercises local SVI")
    parser.add_argument("--module", choices=("NativeGraphCertificate", "AriaProofs.NativeGraphCertificate"),
                        default="NativeGraphCertificate")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    os.environ.update(ARIA_PRUNE="1", ARIA_EXPORT="1")
    source = (ROOT / "tests/fixtures/ConditionalLocalSvi.rebeca").read_text()
    variants = ({args.model.stem: args.model.read_text()} if args.model else
                {"local": source, "scalars": scalar_expression_variant(source)})
    expected = {}
    verdict = {"assertion": "assertion failed", "overflow": "queue overflow"}
    if args.errors:
        fixtures = ROOT / "tests/fixtures"
        assertion = (fixtures / "CyclePendingAssertion.rebeca").read_text()
        overflow = (fixtures / "PriorityOverflow.rebeca").read_text()
        worker = overflow[overflow.index("reactiveclass Worker"):overflow.index("main {")]
        combined = assertion.replace("main {", worker + "main {\n    Worker worker():();")
        variants = {"assertion": assertion, "overflow": overflow, "both": combined}
        expected = {"assertion": {"assertion"}, "overflow": {"overflow"}, "both": set(verdict)}
    for name, program in variants.items():
        journal, full = prepare_case(output / name, program, args.rmc_jar.resolve())
        with ThreadPoolExecutor(max_workers=2) as pool:
            if args.errors:
                controls = [shutil.copytree(mode, mode.parent / f"{mode.name}-first-error")
                            for mode in (full, journal)]
                allowed_verdicts = {verdict[kind] for kind in expected[name]}
                verdicts = list(pool.map(lambda p: native_error_control(p, allowed_verdicts), controls))
                print(name, "first-error controls", verdicts, flush=True)
            unpruned, pruned = pool.map(lambda p: run(p, args.errors), (full, journal))
        if args.errors:
            if unpruned[5] != expected[name] or pruned[5] != expected[name]:
                raise ValueError((name, "error outcomes were lost or fabricated", unpruned[5], pruned[5]))
            if name == "both" and "CERT_TRIAL_FAULT " not in (journal / "errors.log").read_text():
                raise ValueError("The combined fixture did not exercise the fault barrier")
        elif not pruned[3]:
            raise ValueError((name, "no local SVI choice was committed"))
        state_ids = {signature: i for i, signature in enumerate(unpruned[0].values())}
        labels = {}
        actions = {action: i for i, action in enumerate(sorted({a for _, _, a in unpruned[2]}))}
        full_graph = graph_rows(unpruned, state_ids, labels, actions)
        journal_graph = graph_rows(pruned, state_ids, labels, actions)
        faults = []
        for kind in sorted(expected.get(name, ())):
            atom = f"@native-error:{kind}"
            faults.append((kind, state_ids[(atom, ())], labels[(False, atom, ())]))
        emit(output / f"{name}Certificate.lean", args.module, full_graph, journal_graph, faults)
        legend = {"observations": list(labels), "actions": list(actions)}
        (output / name / "labels.json").write_text(json.dumps(legend, indent=2) + "\n")
        print(name, "full", unpruned[4], "journal", pruned[4], "observation labels", len(labels), flush=True)


if __name__ == "__main__":
    main()
