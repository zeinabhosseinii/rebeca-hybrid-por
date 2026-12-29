#!/usr/bin/env python3
"""Check fault replay and an array argument against actual generated FTTS traces."""

import argparse
from copy import deepcopy
import json
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import xml.etree.ElementTree as ET

from check_journal_fragment import (
    check_faulting_trial_fallback, check_independent_terminal_fault, generate,
)
from check_native_fault_audit import parse
from run_cycle_barriers import ROOT, compile_run


ARRAY_MODEL = """
reactiveclass Probe(3) {
    statevars { int[2] first; }
    Probe() { first[0] = 7; first[1] = 9; self.run(); }
    msgsrv run() {
        int[2] copy = first;
        copy[1] = 0;
        ++copy[1];
        self.consume(copy);
        copy[1]++;
    }
    msgsrv consume(int[2] snapshot) {
        boolean[2] active;
        int[2] counters;
        byte small;
        short half;
        int zero;
        boolean off;
        active[1] = true;
        assertion(!off && !active[0] && counters[1] == 0 &&
            small == 0 && half == 0 && zero == 0);
        assertion(active[snapshot[1]] && -snapshot[snapshot[1]] == -1 &&
            snapshot[0] == 7 && first[1] == 9);
    }
}
main { Probe probe():(); }
"""


def instrument_actor_bindings(output):
    """Read the actual actor vector and known slots after native initialization."""
    path = output / "AbstractTimedRebecaAnalyzer.cpp"
    source = path.read_text()
    start = source.index("void AbstractTimedRebecaAnalyzer::instantiationPart()")
    end = source.index("numberOfStates = 0;", start)
    body = source[start:end]
    actors = re.findall(r"referenceToRebecs->push_back\(_ref_(\w+)\);", body)
    if not actors or len(set(actors)) != len(actors):
        raise ValueError("Missing or repeated actor allocation in generated C++")
    slots = {name: [] for name in actors}
    for owner, slot in re.findall(r"_ref_(\w+)->known\[(\d+)\] =", body):
        slots[owner].append(int(slot))
    probe = []
    for actor_id, name in enumerate(actors):
        indices = sorted(slots[name])
        if not indices or indices != list(range(len(indices))):
            raise ValueError(f"Missing or repeated known slots for {name}")
        probe.append(
            f'if (rebecs.at({actor_id}) != _ref_{name} || '
            f'referenceToRebecs->at({actor_id}) != _ref_{name} || '
            f'_ref_{name}->myID != {actor_id}) '
            'throw std::logic_error("actor table does not match allocation order");')
        probe.append(f'cerr << "FTTS_TYPED_ADDRESS {actor_id} " << static_cast<const void*>(_ref_{name}) << endl;')
        values = ''.join(f' << " " << _ref_{name}->known[{slot}]' for slot in indices)
        probe.append(f'cerr << "FTTS_ACTOR_BINDINGS {actor_id}"{values} << endl;')
    path.write_text(source[:end] + "\n    ".join(probe) + "\n    " + source[end:])


def read_actor_bindings(output):
    rows = []
    for line in (output / "errors.log").read_text().splitlines():
        if line.startswith("FTTS_ACTOR_BINDINGS "):
            actor, *bindings = map(int, line.split()[1:])
            if actor != len(rows) or not bindings:
                raise ValueError(f"Invalid native actor-binding row: {line}")
            rows.append(bindings)
    if not rows:
        raise ValueError("Native actor-binding probe produced no rows")
    return rows


def audit(jar, source, output, *, actor_bindings=False):
    result = generate(jar, source, output, "--aria-fault-audit")
    if result.returncode or not (output / "TimedModelChecker.cpp").is_file():
        raise ValueError(result.stdout)
    if actor_bindings:
        instrument_actor_bindings(output)
    report = compile_run(output, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    if report["result"] != "audit completed":
        raise ValueError(report)
    return parse((output / "errors.log").read_text())


# Fault offsets match AriaFaultAuditCertificate.faultOffset.
FAULT_OFFSETS = {
    name: offset for offset, name in enumerate((
        "assertion", "queueOverflow", "numericOverflow", "zeroDivisor",
        "invalidShift", "clockOverflow", "deadlineMissed", "deadlock", "arrayBounds",
    ))
}


def graph(rows, label):
    ids = {state: n for n, state in enumerate(rows)}
    edges = []
    for state, attempts in rows.items():
        for actor, slot, kind, value in attempts:
            target = ids[value] if kind == "advance" else value
            edges.append((ids[state], label(state, actor, slot), target))
    return ids, edges


def lean_edges(edges):
    def render_target(target):
        return f"live {target}" if isinstance(target, int) else f"fault .{target}"

    return "[" + ", ".join(
        f"(live {source}, {action}, {render_target(target)})" for source, action, target in edges
    ) + "]"


def wire_edges(edges):
    return [
        {"source": 2 * source, "action": action,
         "target": 2 * target if isinstance(target, int) else 2 * FAULT_OFFSETS[target] + 1}
        for source, action, target in edges
    ]


def disjoint_case(jar, output):
    check_independent_terminal_fault(jar, output)
    rows, _ = audit(jar, output / "IndependentFault.rebeca", output / "disjoint-audit")
    ids, full = graph(rows, lambda _s, actor, _q: {0: 1, 1: 2}[actor])
    directory = output / "disjoint-fault-journal"
    report = ET.parse(directory / "report.xml")
    trace = report.findall("./counter-example-trace/transition")
    labels = {"good": 1, "bad": 2}
    online = []
    for transition in trace:
        source = ids[transition.attrib["source"]]
        action = labels[transition.find("messageserver").attrib["owner"]]
        destination = transition.attrib["destination"]
        target = "assertion" if destination == "assertion failed" else ids[destination]
        online.append((source, action, target))
    diagnostics = (directory / "errors.log").read_text().splitlines()
    commit, = [line.split() for line in diagnostics if line.startswith("POR_COMMIT ")]
    cover_line, = [line.split() for line in diagnostics if line.startswith("POR_CYCLE_COVER ")]
    _, covered_source, *covered = cover_line
    if covered_source != commit[1]:
        raise ValueError("Cycle cover belongs to a different source")
    cover = sorted(ids[vertex] for vertex in covered)
    _, source, actor, slots, *targets = commit
    if slots != "0,":
        raise ValueError(("Unexpected selected slot", commit))
    return full, online, (ids[source], labels[actor], [ids[target] for target in targets]), cover


def ready_rows(ids, frames):
    grouped = {state: [] for state in ids.values()}
    for (state, actor, slot), (_, msg, sender, clock, deadline, payload) in frames.items():
        data = list(bytes.fromhex(payload)) if payload != "-" else []
        grouped[ids[state]].append((slot, actor, int(msg), int(sender), int(clock), int(deadline), data))
    return grouped


def lean_ready_rows(ready, label):
    def render(entries):
        return ", ".join(
            f"⟨⟨{label(actor, msg, sender, clock, deadline, payload)}, {actor}, {msg}, "
            f"({clock}), ({deadline})⟩, {sender}, {payload}⟩"
            for _slot, actor, msg, sender, clock, deadline, payload in entries
        )
    return "\n".join(f"  | {state} => [{render(entries)}]"
                     for state, entries in ready.items() if entries)


def breadth_first_ids(rows):
    order = ["1_0"]
    ids = {order[0]: 0}
    for state in order:
        for _, _, kind, target in rows[state]:
            if kind == "advance" and target not in ids:
                ids[target] = len(order)
                order.append(target)
    return ids


def multi_online(jar, source, output, ready, edges, label):
    directory = output / "multi-online"
    generation = generate(jar, source, directory, "--aria")
    if generation.returncode or not (directory / "TimedModelChecker.cpp").is_file():
        raise ValueError(generation.stdout)
    result = compile_run(directory, ["-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"])
    if result["result"] != "assertion failed":
        raise ValueError(result)
    xml = ET.parse(directory / "statespace.xml").getroot()
    report = ET.parse(directory / "report.xml").getroot()
    names = {"collector": 0, "source": 1}
    tags = {(0, "consume"): 1, (1, "start"): 1, (1, "tick"): 2}

    def signature(state):
        queue = []
        for actor in state.findall("rebec"):
            owner = names[actor.attrib["name"]]
            if list(actor.find("statevariables")):
                raise ValueError("Multi-actor fixture unexpectedly has persistent state fields")
            for message in actor.findall("queue/message"):
                if message.attrib["arrival"] != "0" or message.attrib["deadline"] != "infinity":
                    raise ValueError("Expected an untimed frame")
                name, arguments = message.text.split("(", 1)
                clocks = 0, 2147483647
                data = [byte for word in re.findall(r"-?\d+", arguments)
                        for byte in int(word).to_bytes(4, "little", signed=True)]
                queue.append((owner, tags[owner, name], names[message.attrib["sender"]], *clocks, data))
        return queue

    def identify(states):
        identifiers = {}
        for state in states:
            if state.attrib["id"] == "assertion failed":
                continue
            emitted = signature(state)
            matches = [ident for ident, frames in ready.items()
                       if [frame[1:] for frame in frames] == emitted]
            if len(matches) != 1:
                raise ValueError(("Online state has no unique audited queue match", state.attrib, matches))
            identifiers[state.attrib["id"]] = matches[0]
        return identifiers

    online_ids = identify(xml.findall("state"))
    counterexample_ids = identify(report.findall("./counter-example-trace/state"))
    online = []
    transitions = ([(edge, online_ids) for edge in xml.findall("transition")] +
                   [(edge, counterexample_ids)
                    for edge in report.findall("./counter-example-trace/transition")])
    for transition, identifiers in transitions:
        event = transition.find("messageserver")
        actor = names[event.attrib["owner"]]
        tag = tags[actor, event.attrib["title"].lower()]
        state = identifiers[transition.attrib["source"]]
        dest = transition.attrib["destination"]
        target = "assertion" if dest == "assertion failed" else identifiers[dest]
        candidates = [label(*frame[1:]) for frame in ready[state]
                      if frame[1:3] == (actor, tag) and (state, label(*frame[1:]), target) in edges]
        if len(candidates) != 1:
            raise ValueError(("Online edge has no unique audited label", state, target, candidates))
        edge = state, candidates[0], target
        if edge not in online:
            online.append(edge)
    if len(online) != result["transitions"]:
        raise ValueError(("Incomplete online graph", result, online))
    diagnostics = (directory / "errors.log").read_text().splitlines()
    commit, = [line.split() for line in diagnostics if line.startswith("POR_COMMIT ")]
    _, native_source, actor_name, slots, *targets = commit
    source_id = online_ids[native_source]
    actor = names[actor_name]
    chosen_slots = [int(slot) for slot in slots.split(",") if slot]
    choices = [label(*frame[1:]) for frame in ready[source_id]
               if frame[1] == actor and frame[0] in chosen_slots]
    seen = sorted(online_ids.values())
    expanded = {state for state, _, _ in online}
    # Search stops at the first assertion. States discovered but never expanded
    # are kept separate from the native transcript and completed in Lean.
    frontier = [state for state in seen if state not in expanded]
    if not frontier:
        raise ValueError("Expected an unexpanded first-error frontier")
    return online, (source_id, choices, [online_ids[target] for target in targets]), seen, frontier


def single_ready_case(jar, output):
    source = ROOT / "tests/fixtures/JournalSingleReady.rebeca"
    full, online = output / "pulse-full", output / "pulse-online"
    rows, frames = audit(jar, source, full, actor_bindings=True)
    if (rows != {"1_0": [(0, 0, "advance", "1_0")]} or read_actor_bindings(full) != [[0]]
            or frames != {("1_0", 0, 0): (0, "1", "0", "0", "2147483647", "-")}):
        raise ValueError("Unexpected single-ready reference")
    generated = generate(jar, source, online, "--aria")
    if generated.returncode or not (online / "TimedModelChecker.cpp").is_file():
        raise ValueError(generated.stdout)
    result = compile_run(online, ["-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"])
    graph = ET.parse(online / "statespace.xml").getroot()
    diagnostics = (online / "errors.log").read_text().splitlines()
    # Read actual edges. The report's store counter also counts the initial node.
    transitions = [(t.attrib["source"], t.attrib["destination"],
                    t.find("messageserver").attrib["title"].lower()) for t in graph.findall("transition")]
    if (result["result"] != "satisfied" or result["states"] != 1
            or transitions != [("1_0", "1_0", "tick")]
            or [x for x in diagnostics if x.startswith("POR_READY_FRAME ")] !=
               ["POR_READY_FRAME 1_0 0 0 1 0 0 2147483647 -"]
            or any(x.startswith("POR_COMMIT ") for x in diagnostics)
            or not any("accepted=1" in x and "exhaustive=1" in x for x in diagnostics)):
        raise ValueError("Expected one exhaustive action and no reduction commits")


def multi_actor_case(jar, output, source=None):
    if source is None:
        source = ROOT / "tests/fixtures/JournalMultiActorArraySend.rebeca"
    rows, frames = audit(jar, source, output / "multi-actor-audit", actor_bindings=True)
    if read_actor_bindings(output / "multi-actor-audit") != [[0], [1, 0]]:
        raise ValueError("Unexpected multi-actor binding table")
    ids = breadth_first_ids(rows)
    ready = ready_rows(ids, frames)
    labels = {}
    edges = []
    for state, source_id in ids.items():
        for actor, slot, kind, value in rows[state]:
            action = 0
            if actor != -1:
                raw_frame = frames[state, actor, slot]
                action = labels.setdefault(raw_frame, len(labels) + 1)
            edges.append((source_id, action, ids[value] if kind == "advance" else value))
    busy = next((state for state, entries in ready.items()
                 if [actor for _, actor, *_ in entries] == [0, 0, 1]), None)
    if busy is None:
        raise ValueError("Expected a state with both Collector slots and the Source slot")
    if not any(target == "assertion" for _, _, target in edges):
        raise ValueError("Expected the second array argument to expose the assertion")
    def label(actor, msg, sender, clock, deadline, data):
        raw = bytes(data).hex() if data else "-"
        return labels[actor, str(msg), str(sender), str(clock), str(deadline), raw]
    online, commit, seen, frontier = multi_online(jar, source, output, ready, edges, label)
    return list(ids.values()), edges, lean_ready_rows(ready, label), busy, online, commit, seen, frontier


def array_case(jar, output):
    source = output / "ArraySend.rebeca"
    source.write_text(ARRAY_MODEL)
    rows, frames = audit(jar, source, output / "array-audit")
    ids, edges = graph(
        rows, lambda state, actor, slot: int(frames[state, actor, slot][1]) if actor != -1 else 0
    )
    cpp = (output / "array-audit" / "ProbeActor.cpp").read_text()
    for local in ("active", "counters", "small", "half", "zero", "off"):
        if f"_ref_{local}{{}};" not in cpp:
            raise ValueError(f"Local {local} was not value-initialized in generated C++")
    receiver, = [frame for frame in frames.values() if frame[1] == "2"]
    return list(ids.values()), edges, list(bytes.fromhex(receiver[-1])), ready_rows(ids, frames)


def counted_loop_case(jar, output):
    source = ROOT / "tests/fixtures/JournalCountedAssertion.rebeca"
    rows, frames = audit(jar, source, output / "counted-loop-audit")
    ids, edges = graph(rows, lambda _state, _actor, _slot: 1)
    if any(slot != 0 for _, _, slot in frames):
        raise ValueError("Counted-loop fixture should promote only slot zero")
    return edges, ready_rows(ids, frames)


def constructor_case(jar, output):
    source = output / "ConstructorOverflow.rebeca"
    source.write_text("""
reactiveclass Probe(2) {
    Probe(int count, boolean ready) { assertion(false); }
}
main { Probe probe(): (2147483647 + 1, 5 > 1); }
""")
    rows, _ = audit(jar, source, output / "constructor-audit")
    ids, edges = graph(rows, lambda _state, _actor, _slot: 0)
    return list(ids.values()), edges


def rollback_case(jar, output):
    source, diagnostics = check_faulting_trial_fallback(jar, output)
    rows, frames = audit(jar, source, output / "rollback-audit")
    ids, edges = graph(rows, lambda _state, actor, _slot: actor + 1)
    rejection, = [line.split()[1] for line in diagnostics.splitlines()
                  if line.startswith("POR_TRIAL_FAULT_REJECT ")]
    state = rejection.removeprefix("state=") + "_0"
    attempt_cases = []
    for sid, attempts in rows.items():
        by_frame = {}
        for actor, slot, kind, value in attempts:
            key = (actor, slot)
            by_frame.setdefault(key, []).append(
                f".advance {ids[value]}" if kind == "advance" else f".fault .{value}"
            )
        rendered = []
        for (actor, slot), outcomes in by_frame.items():
            _, message, sender, clock, deadline, payload = frames[sid, actor, slot]
            data = list(bytes.fromhex(payload)) if payload != "-" else []
            frame = f"⟨⟨{actor + 1}, {actor}, {message}, {clock}, {deadline}⟩, {sender}, {data}⟩"
            rendered.append(f"({frame}, [{', '.join(outcomes)}])")
        attempt_cases.append(f"  | {ids[sid]} => [{', '.join(rendered)}]")
    log = (output / "rollback-audit" / "errors.log").read_text()
    lines = log.splitlines()
    first = next(i for i, line in enumerate(lines) if line.startswith("FTTS_AUDIT PROMOTED "))
    tokens = lines[first].split()
    tokens[7] = "99"  # Replace the promoted sender without changing the prior frame.
    lines[first] = " ".join(tokens)
    try:
        parse("\n".join(lines))
    except ValueError as error:
        if "Wrong promoted frame" not in str(error):
            raise
    else:
        raise ValueError("A wrong promoted sender was accepted")
    return list(ids.values()), edges, ids[state], "\n".join(attempt_cases)


def dynamic_text_case(jar, output):
    source = output / "DynamicChoice.rebeca"
    source.write_text("""
reactiveclass Choice(2) {
    statevars { int value; }
    Choice() { self.run(); }
    msgsrv run() { value = ?(7, 9); assertion((value + 1) < (value + 2)); }
}
main { Choice choice():(); }
""")
    rows, _ = audit(jar, source, output / "dynamic-choice", actor_bindings=True)
    ids, edges = graph(rows, lambda _state, actor, _slot: 1 if actor >= 0 else 0)
    (output / "NativeDynamicText.lean").write_text(f"""import JournalScalarText
import JournalFaultRollback

open AriaScalarCppText AriaTimedJournalProof AriaFinitePor AriaFaultAuditCertificate

def choiceSource := include_str "DynamicChoice.rebeca"
def choiceCpp := include_str "dynamic-choice/ChoiceActor.cpp"
def choiceHeader := include_str "dynamic-choice/Types.h"

def choiceBody : Statement := .block (.seq
  (.assign 0 (.choice .byte [.integer 7, .integer 9]))
  (.assert (.binary .less
    (.binary .add (.field 0) (.literal (.integer 1)))
    (.binary .add (.field 0) (.literal (.integer 2))))))

theorem dynamicChecked :
    AriaJournalScalarText.checkWithArithmetic choiceHeader choiceSource choiceCpp
      "Choice" "run" choiceBody = true := by native_decide

theorem dynamicTextChecked :
    AriaJournalScalarText.check choiceSource choiceCpp "Choice" "run" choiceBody = true :=
  (AriaJournalScalarText.checked_arithmetic_handler dynamicChecked).2

def dynamicHelperExact := AriaJournalScalarText.checked_header_addition_exact
  (AriaJournalScalarText.checked_arithmetic_handler dynamicChecked).1

def integerHelpersExact := AriaJournalScalarText.checked_integer_helpers_exact
  (AriaJournalScalarText.checked_arithmetic_handler dynamicChecked).1

example : AriaJournalScalarText.checkArithmeticHeader
    (choiceHeader.replace "count >= 32" "count >= 31") = false := by native_decide

example : AriaJournalScalarText.checkArithmeticHeader
    (choiceHeader.replace "return original;" "return destination;") = false := by native_decide

example : AriaJournalScalarText.checkWithArithmetic
    (choiceHeader.replace "operands.left) + operands.right" "operands.left) - operands.right")
    choiceSource choiceCpp "Choice" "run" choiceBody = false := by native_decide

def dynamicSourceExact := AriaJournalScalarText.accepted_source_cpp_run dynamicTextChecked

example : AriaJournalScalarText.check choiceSource
    (choiceCpp.replace "choiceReplay.select(2)" "choiceReplay.select(1)")
    "Choice" "run" choiceBody = false := by native_decide

example : AriaJournalScalarText.check choiceSource
    (choiceCpp.replace "return __aria_left < __aria_right" "return __aria_right < __aria_left")
    "Choice" "run" choiceBody = false := by native_decide

def lowerOutcome : AriaScalarAst.Result → Outcome Nat
  | .normal store => .advance (if store 0 = 7 then 1 else 2)
  | .assertion => .fault .assertion
  | .rejected => .fault .numericOverflow

def dynamicReference : Expansion Nat
  | 0 => (AriaScalarAst.run (fun _ => 0) choiceBody.lower (fun _ => 0)).map
      (fun result => (1, lowerOutcome result))
  | _ => [(0, .fault .deadlock)]

def dynamicEdges : List Edge := {lean_edges(edges)}
def dynamicStates : List Nat := {list(ids.values())}

theorem dynamicPublication :
    AriaJournalFaultRollback.certify 0 dynamicStates dynamicReference
      dynamicEdges dynamicEdges (fun _ => 0) (dynamicStates.map live ++ [fault .deadlock])
      [] [] [] = some ⟨dynamicEdges, []⟩ := by decide

def sourceReference (body : AriaScalarAst.Body) : Expansion Nat
  | 0 => (AriaScalarAst.run (fun _ => 0) body (fun _ => 0)).map
      (fun result => (1, lowerOutcome result))
  | _ => [(0, .fault .deadlock)]

theorem parsed_source_faults :
    ∃ names body, AriaScalarRebecaSource.parseHandler choiceSource "Choice" "run" =
        some (names, body) ∧
      ∀ reason : Failure, AriaCond.Path
        (AriaPorSafety.Erase (graph (sourceReference body))) (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step dynamicEdges)) (live 0) (fault reason) := by
  obtain ⟨names, body, _, _, _, _, parsed, _, _, _, same⟩ := dynamicSourceExact
  have expansion : sourceReference body = dynamicReference := by
    funext state
    cases state with
    | zero => simp only [sourceReference, dynamicReference, same]
    | succ _ => rfl
  refine ⟨names, body, parsed, ?_⟩
  rw [expansion]
  exact (AriaJournalFaultRollback.fault_safe_publication dynamicPublication).2.1
""")


def check_cli(checker, output, disjoint, rollback):
    full, online, (source, action, targets), cover = disjoint
    disjoint_native = {
        "full": wire_edges(full), "online": wire_edges(online), "seen": [0, 2, 1],
        "commits": [{"source": 2 * source, "chosen": [action],
                     "targets": [2 * target for target in targets]}],
        "covers": [[2 * vertex for vertex in cover]], "faulted": [],
    }
    _, rollback_edges, faulted, _ = rollback
    rollback_native = {
        "full": wire_edges(rollback_edges), "online": wire_edges(rollback_edges),
        "seen": [0, 2, 5, 1], "commits": [], "covers": [], "faulted": [2 * faulted],
    }
    # The reference transitions are authored independently of the C++ traces.
    disjoint_reference = {
        "initial": 0, "observations": [0, 0],
        "rows": [[[1, 2], [2, 1]], [[2, 1]]],
    }
    rollback_reference = {
        "initial": 0, "observations": [0, 0],
        "rows": [[[1, 2], [1, 5], [2, 1]], [[2, 1]]],
    }

    def run(name, reference, native, expected, *, strict=False):
        reference_file = output / f"{name}-reference.json"
        native_file = output / f"{name}-native.json"
        reference_file.write_text(json.dumps(reference, indent=2) + "\n")
        native_file.write_text(json.dumps(native, indent=2) + "\n")
        command = [checker, *(["--require-commits"] if strict else []), reference_file, native_file]
        result = subprocess.run(command, capture_output=True, text=True, timeout=60)
        if expected is None:
            if result.returncode != 1 or result.stdout:
                raise ValueError((name, result))
            return
        if result.returncode or json.loads(result.stdout) != expected:
            raise ValueError((name, result))
        (output / f"{name}-checked.json").write_text(result.stdout)

    run("disjoint", disjoint_reference, disjoint_native, {
        "status": "reduced", "edges": disjoint_native["online"],
        "commits": disjoint_native["commits"], "faults": [1],
    }, strict=True)
    run("rollback", rollback_reference, rollback_native, {
        "status": "full", "edges": rollback_native["full"], "commits": [], "faults": [1, 5],
    })
    visible = {**disjoint_reference, "observations": [0, 1]}
    run("visible", visible, disjoint_native, {
        "status": "full", "edges": disjoint_native["full"], "commits": [], "faults": [1],
    })
    run("visible-strict", visible, disjoint_native, None, strict=True)
    unreachable = {"initial": 0, "observations": [0, 0],
                   "rows": [[[1, 1]], [[2, 5]]]}
    unreachable_edges = wire_edges([(0, 1, "assertion"), (1, 2, "numericOverflow")])
    run("unreachable-fault", unreachable, {
        "full": unreachable_edges, "online": unreachable_edges, "seen": [0, 1, 2, 5],
        "commits": [], "covers": [], "faulted": [],
    }, {"status": "full", "edges": unreachable_edges, "commits": [], "faults": [1]})
    incomplete = {**disjoint_native, "full": disjoint_native["full"][:-1]}
    run("missing-edge", disjoint_reference, incomplete, None)
    bad_cover = {**disjoint_native, "covers": [[0, 2]]}
    run("cycle-cover", disjoint_reference, bad_cover, None)
    faulted_commit = {**disjoint_native, "faulted": [2 * source]}
    run("faulted-commit", disjoint_reference, faulted_commit, None)
    bad_reference = deepcopy(disjoint_reference)
    bad_reference["rows"][0][1][1] = 19
    run("unknown-fault", bad_reference, disjoint_native, None)
    print("Lean executable accepted the native cases and rejected malformed inputs", flush=True)


def export_scalar_batch(jar, output):
    classes = output / "ast-classes"
    classes.mkdir()
    adapter = Path(__file__).with_name("HandlerAstAudit.java")
    subprocess.run(["javac", "--release", "17", "-cp", jar, "-d", classes, adapter],
                   check=True, timeout=90)
    classpath = os.pathsep.join(map(str, (classes, jar)))
    def export(source, name, mode):
        subprocess.run(["java", "-cp", classpath, "HandlerAstAudit", source, output / name, mode],
                       check=True, timeout=90)

    export(ROOT / "tests/fixtures/JournalSingleReady.rebeca", "Single.json", "--journal-syntax")
    export(output / "DynamicChoice.rebeca", "DynamicChoice.json", "--journal-syntax")
    export(ROOT / "tests/fixtures/JournalBranchChoice.rebeca", "BranchChoice.json", "--journal-syntax")
    export(output / "IndependentFault.rebeca", "journal-handler-ast.json", "--scalar-batch")
    export(output / "IndependentFault.rebeca", "journal-dispatch-ast.json", "--journal-syntax")
    export(output / "ArraySend.rebeca", "journal-array-ast.json", "--journal-syntax")
    export(output / "ConstructorOverflow.rebeca", "journal-constructor-fault-ast.json", "--journal-syntax")
    export(ROOT / "tests/fixtures/JournalMultiActorArraySend.rebeca",
           "journal-multiactor-ast.json", "--journal-syntax")
    export(output / "PriorityArrayReduction.rebeca",
           "journal-prioritized-reduction-ast.json", "--journal-syntax")
    original = ROOT / "tests/fixtures/JournalMultiActorArraySend.rebeca"
    prioritized = output / "PriorityArraySend.rebeca"
    prioritized.write_text(original.read_text().replace(
        "    msgsrv tick()", "    @globalPriority(1)\n    msgsrv tick()").replace(
        "assertion(!(sample[0] == 9));",
        "if (sample[0] == 9) { assertion(false); } else { "
        "int index = sample[0]; "
        "assertion(sample[0] == (byte)263 || (sample[index] == 0 && sample[0] == 8)); "
        "assertion(sample[0] != (byte)263 || (sample[0] == (short)65543 && sample[0] == 7)); }"))
    prioritized.write_text(prioritized.read_text().replace(
        "knownrebecs { Collector collector; }",
        "knownrebecs { Collector collector; Collector alias; Collector other; }").replace(
        "Source source(collector):();",
        "Collector other():(); Source source(collector, collector, other):();").replace(
        "    msgsrv start() {",
        "    msgsrv start() { assertion(collector == alias && collector != other); "
        "assertion(collector == other || collector != other);"))
    prioritized.write_text(prioritized.read_text().replace("self.tick();", "self.tick(7);").replace(
        "msgsrv tick() {}", "msgsrv tick(int n) { assertion(n == 7 && (n == 7 || n == 9)); }"))
    prioritized.write_text(prioritized.read_text().replace(
        "Source() {", "statevars { int[2] values; } Source() { values[0] = 7;").replace(
        "n == 7 && (n == 7 || n == 9)",
        "collector == alias && (values[0] == n || (byte)263 == 7) && n + 1 == 8"))
    priority_output = output / "priority-array-audit"
    priority_rows, priority_frames = audit(jar, prioritized, priority_output, actor_bindings=True)
    cpp = (output / "priority-array-audit" / "CollectorActor.cpp").read_text()
    if any(token not in cpp for token in ("||(", "==0)&&(", "(263)", "(65543)", "ariaJournalNarrow<")):
        raise ValueError("Expected short-circuit operators and integral casts in generated Collector C++")
    (output / "PrioritySourceActor.cpp").write_text((priority_output / "SourceActor.cpp").read_text())
    native_bindings = read_actor_bindings(priority_output)
    first = [frame[1] for (state, _, _), frame in priority_frames.items() if state == "1_0"]
    if first != ["2"] or not any(kind == "fault" and target == "assertion"
                                 for row in priority_rows.values() for _, _, kind, target in row):
        raise ValueError("Expected priority-selected tick followed by a reachable assertion")
    boolean = ROOT / "tests/fixtures/BooleanGuard.rebeca"
    boolean_output = output / "boolean-audit"
    bool_rows, bool_frames = audit(jar, boolean, boolean_output, actor_bindings=True)
    export(boolean, "BooleanGuard.json", "--journal-syntax")
    (output / "BooleanGuard.cpp").write_text((boolean_output / "ProbeActor.cpp").read_text())
    two_args = ROOT / "tests/fixtures/JournalTwoArgs.rebeca"
    two_output = output / "two-args-audit"
    two_rows, two_frames = audit(jar, two_args, two_output, actor_bindings=True)
    if read_actor_bindings(two_output) != [[0]] or two_rows != {
            "1_0": [(0, 0, "advance", "2_0")], "2_0": [(-1, -1, "fault", "deadlock")]}:
        raise ValueError("Unexpected two-argument execution")
    if (bool_rows != two_rows or read_actor_bindings(boolean_output) != [[0]] or
            bool_frames != {("1_0", 0, 0): (0, "1", "0", "0", "2147483647", "01")}):
        raise ValueError("Unexpected boolean guard trace or payload")
    if two_frames != {("1_0", 0, 0): (0, "1", "0", "0", "2147483647", "0700000009000000")}:
        raise ValueError("Unexpected two-argument payload")
    (output / "TwoArgsActor.cpp").write_text((two_output / "ProbeActor.cpp").read_text())
    for fixture, directory in [("JournalActorPayload", "actor-payload-audit"),
                               ("JournalLocalAlias", "alias-audit")]:
        refs = ROOT / f"tests/fixtures/{fixture}.rebeca"
        ref_dir = output / directory
        ref_rows, ref_frames = audit(jar, refs, ref_dir, actor_bindings=True)
        export(refs, f"{fixture}.json", "--journal-syntax")
        addresses = re.findall(r"^FTTS_TYPED_ADDRESS (\d+) (0x[0-9a-fA-F]+)$",
                               (ref_dir / "errors.log").read_text(), re.M)
        if [i for i, _ in addresses] != ["0", "1"] or read_actor_bindings(ref_dir) != [[0, 1], [1]]:
            raise ValueError("Incomplete actor reference table")
        pointers = [int(a, 16) for _, a in addresses]
        if 0 in pointers or len(set(pointers)) != 2:
            raise ValueError("Invalid live actor addresses")
        # Check actual typed pointer slots before converting to the FTTS comparison keys.
        expected = b"".join(pointers[i].to_bytes(8, "little") for i in [1, 0])
        if ref_rows != {"1_0": [(0, 0, "advance", "2_0")],
                        "2_0": [(1, 0, "advance", "3_0")],
                        "3_0": [(-1, -1, "fault", "deadlock")]} or ref_frames != {
                ("2_0", 1, 0): (1, "1", "0", "0", "2147483647", "-"),
                ("1_0", 0, 0): (0, "1", "0", "0", "2147483647", expected.hex())}:
            raise ValueError("Actor reference payload or trace mismatch")
    write = ROOT / "tests/fixtures/JournalParameterWrite.rebeca"
    write_dir = output / "parameter-write"
    write_rows, write_frames = audit(jar, write, write_dir, actor_bindings=True)
    export(write, "ParameterWrite.json", "--journal-syntax")
    if write_rows != two_rows or read_actor_bindings(write_dir) != [[0]] or write_frames != {
            ("1_0", 0, 0): (0, "1", "0", "0", "2147483647", "07000000")}:
        raise ValueError("Parameter mutation changed the input frame or result")
    mixed = ROOT / "tests/fixtures/JournalMixedPayload.rebeca"
    mixed_dir = output / "mixed-audit"
    mixed_rows, mixed_frames = audit(jar, mixed, mixed_dir, actor_bindings=True)
    export(mixed, "JournalMixedPayload.json", "--journal-syntax")
    if mixed_rows != two_rows or read_actor_bindings(mixed_dir) != [[0]] or mixed_frames != {
            ("1_0", 0, 0): (0, "1", "0", "0", "2147483647", "070000000900000002010305")}:
        raise ValueError(f"Unexpected mixed payload {mixed_frames} or trace {mixed_rows}")
    export(two_args, "JournalTwoArgs.json", "--journal-syntax")
    export(prioritized, "journal-priority-array-ast.json", "--journal-syntax")
    with_args = output / "PriorityArrayConstructorArgs.rebeca"
    with_args.write_text(prioritized.read_text().replace("Source() {", "Source(boolean init) { assertion(init);")
                         .replace("other):();", "other):(true || false);"))
    with_args_output = output / "priority-array-constructor-audit"
    arg_rows, arg_frames = audit(jar, with_args, with_args_output, actor_bindings=True)
    if priority_trace(arg_rows, arg_frames) != priority_trace(priority_rows, priority_frames):
        raise ValueError("Constructor argument did not preserve the expected native trace")
    if read_actor_bindings(with_args_output) != native_bindings:
        raise ValueError("Constructor arguments changed the reference bindings")
    export(with_args, "journal-priority-constructor-ast.json", "--journal-syntax")
    export(ROOT / "tests/fixtures/JournalCountedAssertion.rebeca",
           "journal-loop-ast.json", "--journal-syntax")

    array_run, array_consume = json.loads((output / "journal-array-ast.json").read_text())[
        "classes"][0]["handlers"]
    if (array_run["id"], array_consume["id"]) != (1, 2):
        raise ValueError("Array fixture handler IDs do not follow the AST declaration order")
    if array_consume["parameters"] != [["parameter", "snapshot", ["array", "int", [2]]]]:
        raise ValueError("Array parameter type or extent was lost")
    if not any(node[0] == "member" and node[2][1] == "consume"
               for node in array_run["body"][1]):
        raise ValueError("Self send was lost from the AST projection")
    loop_body = json.loads((output / "journal-loop-ast.json").read_text())[
        "classes"][0]["handlers"][0]["body"]
    if not any(node[0] == "while" for node in loop_body[1]):
        raise ValueError("Counted loop was lost from the AST projection")
    local = output / "LocalPriorityArraySend.rebeca"
    local.write_text(original.read_text().replace(
        "    Source source", "    @priority(1)\n    Source source"))
    local_rows, local_frames = audit(jar, local, output / "local-priority-array-audit")
    export(local, "journal-local-priority-array-ast.json", "--journal-syntax")
    return priority_trace(priority_rows, priority_frames), priority_trace(local_rows, local_frames), native_bindings


def priority_trace(priority_rows, priority_frames):
    ids = breadth_first_ids(priority_rows)
    labels = {}
    edges = []
    for state, source_id in ids.items():
        for actor, slot, kind, value in priority_rows[state]:
            action = 0 if actor == -1 else labels.setdefault(
                priority_frames[state, actor, slot], len(labels) + 1)
            edges.append((source_id, action, ids[value] if kind == "advance" else value))

    def label(actor, msg, sender, clock, deadline, data):
        raw = bytes(data).hex() if data else "-"
        return labels[actor, str(msg), str(sender), str(clock), str(deadline), raw]

    return list(ids.values()), edges, lean_ready_rows(ready_rows(ids, priority_frames), label)



def emit_dispatch_proof(output):
    (output / "NativeStrictDispatch.lean").write_text("""import JournalAuditCLI
import JournalJavaDispatch

namespace NativeStrictDispatch

open AriaJournalAuditCLI AriaTimedJournalProof

def referenceText := include_str "disjoint-reference.json"
def nativeText := include_str "disjoint-native.json"
def inputs := (parseInputs referenceText nativeText).toOption.getD
  (⟨0, #[], #[]⟩, ⟨[], [], [], [], [], []⟩)
def result := (runStrict referenceText nativeText).toOption.join.getD ⟨⟨[], []⟩, []⟩

def lookup : String → Option AriaResolvedSend.Binding := fun _ => none
def select : SelectLayouts := fun _ _ => none
def drained (_ : Nat) : Bool := false

def modelText := include_str "IndependentFault.rebeca"
def goodText := include_str "disjoint-fault-journal/SafeActor.cpp"
def badText := include_str "disjoint-fault-journal/FaultyActor.cpp"
def javaExport := include_str "journal-handler-ast.json"
def actorCpp : String → Option String
  | "Safe" => some goodText
  | "Faulty" => some badText
  | _ => none

def submittedHandlers :=
  (AriaJournalJavaScalarBatch.decode modelText javaExport actorCpp).getD []

def bodyFor (actor : String) : AriaScalarCppText.Statement :=
  ((submittedHandlers.find? (fun row => row.key == (actor, "run"))).map
    AriaJournalBatchAudit.Handler.body).getD .empty

def goodBody := bodyFor "Safe"
def badBody := bodyFor "Faulty"

theorem goodTextChecked :
    AriaJournalScalarText.check modelText goodText "Safe" "run" goodBody = true := by native_decide
theorem badTextChecked :
    AriaJournalScalarText.check modelText badText "Faulty" "run" badBody = true := by native_decide

def goodSemantics := AriaJournalScalarText.accepted_source_cpp_run goodTextChecked
def badSemantics := AriaJournalScalarText.accepted_source_cpp_run badTextChecked

example : AriaJournalScalarText.check modelText
    (goodText.replace "(_ref_value=1)" "(_ref_value=2)") "Safe" "run" goodBody =
      false := by native_decide

-- Reify the checked scalar outcomes into the state IDs used in the audit.
def outcome (body : AriaScalarAst.Body) : Outcome Nat :=
  match (AriaScalarAst.run (fun _ => 0) body (fun _ => 0)).headD .rejected with
  | .normal store => .advance (if store 0 = 1 then 1 else 0)
  | .assertion => .fault .assertion
  | .rejected => .fault .numericOverflow

def good : Candidate lookup Nat := ⟨1, 0, 2147483647, .terminal (outcome goodBody.lower)⟩
def bad : Candidate lookup Nat := ⟨2, 0, 2147483647, .terminal (outcome badBody.lower)⟩

def schedule : Nat → List (Candidate lookup Nat)
  | 0 => [good, bad]
  | 1 => [bad]
  | _ => []

def handlerKeys := [("Safe", "run"), ("Faulty", "run")]
def integerHeader := include_str "disjoint-fault-journal/Types.h"

def checkDispatchBatch (handlers : List AriaJournalBatchAudit.Handler) :=
  AriaJournalBatchAudit.checkAndCertify [integerHeader] modelText handlerKeys handlers
    inputs.1.initial inputs.1.states (batch referenceDispatch schedule drained)
    (inputs.2.full.map WireEdge.edge) (inputs.2.online.map WireEdge.edge)
    inputs.1.observe inputs.2.seen (inputs.2.commits.map WireCommit.row)

theorem auditedHandlerBatch : checkDispatchBatch submittedHandlers = some result.publication := by
  native_decide

def batchFaultsAndDecisions := AriaJournalBatchAudit.accepted_batch auditedHandlerBatch
def batchHandlerRuns := AriaJournalBatchAudit.accepted_handler_runs auditedHandlerBatch

example : checkDispatchBatch (submittedHandlers.dropLast) = none := by native_decide
example : checkDispatchBatch (submittedHandlers.take 1 ++ submittedHandlers.take 1) = none := by
  native_decide

def checkExactOnline (rows : List AriaOnlineCommitCertificate.Row) :=
  AriaJournalBatchAudit.checkOnlineBatch [integerHeader] modelText handlerKeys submittedHandlers
    inputs.1.initial inputs.1.states (batch referenceDispatch schedule drained)
    (inputs.2.full.map WireEdge.edge) (inputs.2.online.map WireEdge.edge)
    inputs.1.observe inputs.2.seen rows

theorem auditedExactOnline :
    checkExactOnline (inputs.2.commits.map WireCommit.row) = true := by native_decide

def exactOnlineFaultsAndDecisions :=
  AriaJournalBatchAudit.accepted_online_batch_exact auditedExactOnline

example : checkExactOnline [] = false := by native_decide
example : checkExactOnline ((inputs.2.commits.map WireCommit.row).map
    (fun row => { row with chosen := [] })) = false := by native_decide

def checkJavaOnline (exported : String) :=
  AriaJournalJavaScalarBatch.checkOnline exported actorCpp [integerHeader] modelText handlerKeys
    inputs.1.initial inputs.1.states (batch referenceDispatch schedule drained)
    (inputs.2.full.map WireEdge.edge) (inputs.2.online.map WireEdge.edge)
    inputs.1.observe inputs.2.seen (inputs.2.commits.map WireCommit.row)

theorem auditedJavaExport : checkJavaOnline javaExport = true := by native_decide

def javaFaultsAndDecisions := AriaJournalJavaScalarBatch.checked_java_batch auditedJavaExport

example : checkJavaOnline "[]" = false := by native_decide
example : checkJavaOnline (javaExport.replace "value" "corrupt") = false := by native_decide

theorem auditedDispatch :
    checkRows inputs.1.states inputs.1.expand (batch (nativeDispatch select) schedule drained) =
      true := by native_decide

theorem auditedPublication : check inputs.1 inputs.2 = some result.publication := by native_decide
theorem auditedFaults : summarize inputs.1.initial result.publication = some result := by native_decide
theorem auditedCommits : keepsOnline inputs.2 result.publication = true := by native_decide

def preserved := modeled_online_run_exact inputs.1 inputs.2 select schedule drained
  auditedDispatch auditedPublication auditedFaults auditedCommits

def sourceOutcome (actor : String) : Outcome Nat :=
  ((AriaScalarRebecaSource.parseHandler modelText actor "run").map fun (_, body) =>
    outcome body).getD (.fault .assertion)

theorem source_outcome_exact {actor cpp : String} {body : AriaScalarCppText.Statement}
    (checked : AriaJournalScalarText.check modelText cpp actor "run" body = true) :
    sourceOutcome actor = outcome body.lower := by
  obtain ⟨_, reference, _, _, _, _, parsed, _, _, _, exactRun⟩ :=
    AriaJournalScalarText.accepted_source_cpp_run checked
  unfold sourceOutcome
  rw [parsed]
  change outcome reference = outcome body.lower
  unfold outcome
  rw [exactRun]

def sourceSchedule : Nat → List (Candidate lookup Nat)
  | 0 => [⟨1, 0, 2147483647, .terminal (sourceOutcome "Safe")⟩,
          ⟨2, 0, 2147483647, .terminal (sourceOutcome "Faulty")⟩]
  | 1 => [⟨2, 0, 2147483647, .terminal (sourceOutcome "Faulty")⟩]
  | _ => []

theorem source_dispatch_exact : sourceSchedule = schedule := by
  funext source
  cases source with
  | zero => simp [sourceSchedule, schedule, good, bad, source_outcome_exact goodTextChecked,
      source_outcome_exact badTextChecked]
  | succ source =>
    cases source with
    | zero => simp [sourceSchedule, schedule, bad, source_outcome_exact badTextChecked]
    | succ _ => rfl

theorem source_faults_preserved (reason : Failure) :
    AriaFaultAuditCertificate.fault reason ∈ result.faults ↔
      AriaCond.Path (AriaPorSafety.Erase (graph (batch referenceDispatch sourceSchedule drained)))
        (.live inputs.1.initial) (.observed reason) := by
  rw [source_dispatch_exact]
  exact preserved.1 reason

example : result.faults = [1] ∧ result.publication.commits.length = 1 := by native_decide
example : checkRows inputs.1.states inputs.1.expand (fun s =>
    if s = 0 then (batch (nativeDispatch select) schedule drained s).dropLast
    else batch (nativeDispatch select) schedule drained s) = false := by native_decide

open AriaJournalDispatchSymbols in
def ready : Nat → List Scheduled
  | 0 => [⟨1, 0, 1, 0, 2147483647⟩, ⟨2, 1, 1, 0, 2147483647⟩]
  | 1 => [⟨2, 1, 1, 0, 2147483647⟩]
  | _ => []

def resolveExported : String → String → Option (Handler lookup Nat)
  | "Safe", "run" => some good.body
  | "Faulty", "run" => some bad.body
  | _, _ => none

def arrayDispatchExport := include_str "journal-array-ast.json"
def arrayActorCpp := include_str "array-audit/ProbeActor.cpp"

example : (AriaJournalJavaDispatch.decode arrayDispatchExport
    (fun actor => if actor == "Probe" then some arrayActorCpp else none)
    (fun _ name => some name)) = some [[("run", "run"), ("consume", "consume")]] :=
  by native_decide

def dispatchExport := include_str "journal-dispatch-ast.json"

def checkDispatchExport (exported : String) (cpp : String → Option String) :=
  AriaJournalJavaDispatch.checkOnline exported cpp resolveExported
    inputs.1.initial inputs.1.states ready drained select
    (inputs.2.full.map WireEdge.edge) (inputs.2.online.map WireEdge.edge)
    inputs.1.observe inputs.2.seen (inputs.2.commits.map WireCommit.row)

theorem auditedDispatchExport : checkDispatchExport dispatchExport actorCpp = true := by native_decide

def exportedDispatchFaults := AriaJournalJavaDispatch.checked_dispatch_faults auditedDispatchExport

example : checkDispatchExport (dispatchExport.replace "\\"id\\":1" "\\"id\\":2") actorCpp =
    false := by native_decide

example : checkDispatchExport dispatchExport (fun actor =>
    (actorCpp actor).map (fun cpp => cpp.replace "return msgsrvrun" "return msgsrvother")) =
    false := by native_decide

end NativeStrictDispatch
""")


def multi_actor_proof(data, ast_file):
    multi_states, multi_edges, multi_ready, multi_busy, multi_online_edges, multi_commit, multi_seen, multi_frontier = data
    multi_source, multi_choices, multi_targets = multi_commit
    multi_commit_targets = ", ".join(f"live {state}" for state in multi_targets)
    return f"""def multiArrayExport := include_str "{ast_file}"
def multiStates : List Nat := {multi_states}
def multiEdges : List Edge := {lean_edges(multi_edges)}
def multiReady : Nat → List AriaJournalReadyFrames.Frame
{multi_ready}
  | _ => []

def checkMulti (frames : Nat → List AriaJournalReadyFrames.Frame)
    (edges : List Edge) (commits : List Row := []) :=
  AriaJournalJavaArraySend.checkOnline multiArrayExport 32 multiStates frames multiEdges edges
    observe (multiStates.map live ++ [fault .deadlock, fault .assertion]) commits

theorem nativeMultiArraySend : checkMulti multiReady multiEdges = true := by native_decide

def multiArrayFaultsAndDecisions :=
  AriaJournalJavaArraySend.checked_array_send_faults nativeMultiArraySend

def multiOnlineEdges : List Edge := {lean_edges(multi_online_edges)}
def multiOnlineCommit : Row := ⟨live {multi_source}, {multi_choices}, [{multi_commit_targets}]⟩

def checkMultiReduced (edges : List Edge) :=
  AriaJournalJavaArraySend.checkOnline multiArrayExport 32 multiStates multiReady multiEdges
    edges observe ({multi_seen}.map live ++ [fault .assertion]) [multiOnlineCommit]

example : checkMultiReduced multiOnlineEdges = false := by native_decide

def multiFrontier := ({multi_frontier} : List Nat).map live

def completeMulti (frontier : List Nat) :=
  AriaJournalTranscriptProducer.completeFrontier multiEdges multiOnlineEdges [multiOnlineCommit]
    frontier

def multiCompletedEdges := (completeMulti multiFrontier).getD []

theorem multiCompleted : completeMulti multiFrontier = some multiCompletedEdges :=
  by native_decide

example : completeMulti (live {multi_source} :: multiFrontier) = none := by native_decide
example : completeMulti (live 0 :: multiFrontier) = none := by native_decide

example :
    multiCompletedEdges.filter (fun edge => edge.1 == multiOnlineCommit.source) =
      multiOnlineEdges.filter (fun edge => edge.1 == multiOnlineCommit.source) :=
  AriaJournalTranscriptProducer.completed_frontier_keeps_commit_edges multiCompleted (by simp)

theorem nativeMultiReduced : checkMultiReduced multiCompletedEdges = true := by native_decide

theorem multiSelectedBranches (a t : Nat) (chosen : a ∈ multiOnlineCommit.chosen)
    (edge : AriaFinitePor.step multiEdges multiOnlineCommit.source a t) :
    AriaFinitePor.step multiCompletedEdges multiOnlineCommit.source a t :=
  AriaJournalJavaArraySend.selected_branches_preserved nativeMultiReduced
    multiOnlineCommit (by simp) chosen edge

def publishMulti (full online : List Edge) (frontier : List Nat) :=
  AriaJournalJavaArraySend.publishRun multiArrayExport 32 multiStates multiReady full online
    observe ({multi_seen}.map live ++ [fault .assertion]) [multiOnlineCommit] frontier

theorem multiPublished : publishMulti multiEdges multiOnlineEdges multiFrontier =
    some (multiCompletedEdges, [multiOnlineCommit]) := by native_decide
example : publishMulti multiEdges multiOnlineEdges [] = some (multiEdges, []) := by native_decide
example : publishMulti multiEdges.tail multiOnlineEdges multiFrontier = none := by native_decide
def publishedGuarantee := AriaJournalJavaArraySend.publication_sound multiPublished

def strictMulti (full online : List Edge) (frontier : List Nat) (rows : List Row) :=
  AriaJournalJavaArraySend.strictRun multiArrayExport [[0],[1,0]] 32 multiStates multiReady
    full online observe ({multi_seen}.map live ++ [fault .assertion]) rows frontier

theorem strictAccepted :
    strictMulti multiEdges multiOnlineEdges multiFrontier [multiOnlineCommit] =
      some multiCompletedEdges := by native_decide
example : AriaJournalJavaArraySend.strictReduction multiArrayExport [[0],[1,0]] 32
    multiStates multiReady multiEdges multiOnlineEdges observe
    ({multi_seen}.map live ++ [fault .assertion]) [multiOnlineCommit] multiFrontier =
    some multiCompletedEdges := by native_decide
def strictGuarantee := AriaJournalJavaArraySend.strict_sound strictAccepted
example : strictMulti multiEdges multiOnlineEdges [] [multiOnlineCommit] = none := by native_decide
example : strictMulti multiEdges.tail multiOnlineEdges multiFrontier [multiOnlineCommit] =
    none := by native_decide
example : strictMulti multiEdges multiOnlineEdges multiFrontier
    [{{multiOnlineCommit with targets := [live 0]}}] = none := by native_decide

def multiOnlineFaultsAndDecisions :=
  AriaJournalJavaArraySend.checked_array_send_faults nativeMultiReduced

example : checkMulti (fun state => if state = {multi_busy} then (multiReady state).dropLast
    else multiReady state) multiEdges = false := by native_decide

example : checkMulti (fun state => if state = {multi_busy} then (multiReady state).drop 1
    else multiReady state) multiEdges = false := by native_decide

example : checkMulti multiReady multiEdges.tail = false := by native_decide

example : checkMulti multiReady multiEdges [⟨live 0, [2], [live 0]⟩] = false := by native_decide

"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    parser.add_argument("--checker", type=Path, help="run the compiled aria-journal-check executable")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    prioritized_dir = output / "prioritized-reduction"
    prioritized_dir.mkdir()
    original = ROOT / "tests/fixtures/JournalMultiActorArraySend.rebeca"
    prioritized_source = output / "PriorityArrayReduction.rebeca"
    prioritized_source.write_text(original.read_text().replace(
        "    msgsrv ", "    @globalPriority(1)\n    msgsrv "))
    with ThreadPoolExecutor(max_workers=5) as pool:
        branch = pool.submit(audit, args.rmc_jar.resolve(),
                             ROOT / "tests/fixtures/JournalBranchChoice.rebeca",
                             output / "branch-choice", actor_bindings=True)
        pulse = pool.submit(single_ready_case, args.rmc_jar.resolve(), output)
        dynamic = pool.submit(dynamic_text_case, args.rmc_jar.resolve(), output)
        disjoint = pool.submit(disjoint_case, args.rmc_jar.resolve(), output)
        array = pool.submit(array_case, args.rmc_jar.resolve(), output)
        constructor = pool.submit(constructor_case, args.rmc_jar.resolve(), output)
        rollback = pool.submit(rollback_case, args.rmc_jar.resolve(), output)
        counted = pool.submit(counted_loop_case, args.rmc_jar.resolve(), output)
        multi = pool.submit(multi_actor_case, args.rmc_jar.resolve(), output)
        prioritized = pool.submit(multi_actor_case, args.rmc_jar.resolve(),
                                  prioritized_dir, prioritized_source)
        disjoint_data = disjoint.result()
        full, reduced, (source, action, targets), cover = disjoint_data
        array_states, array_edges, payload, array_frames = array.result()
        initial_states, initial_edges = constructor.result()
        rollback_data = rollback.result()
        pulse.result()
        dynamic.result()
        branch.result()
        choice_edges = []
        for directory, expected in [("dynamic-choice", [1, 2]), ("branch-choice", [1, 2, 3, "assertion"])]:
            run = output / directory
            rows, frames = parse((run / "errors.log").read_text())
            _, edges = graph(rows, lambda _s, actor, _slot: 1 if actor >= 0 else 0)
            if (read_actor_bindings(run) != [[0]] or
                    frames != {("1_0", 0, 0): (0, "1", "0", "0", "2147483647", "-")} or
                    [t for s, _, t in edges if s == 0] != expected):
                raise ValueError(f"Unexpected choice trace for {directory}")
            choice_edges.append(edges)
        counted_edges, counted_frames = counted.result()
        multi_data = multi.result()
        prioritized_data = prioritized.result()
        rollback_states, rollback_edges, faulted, attempt_cases = rollback_data
    if args.checker:
        check_cli(args.checker.resolve(), output, disjoint_data, rollback_data)
        emit_dispatch_proof(output)
    priority_data, local_priority_data, priority_bindings = export_scalar_batch(args.rmc_jar.resolve(), output)
    priority_states, priority_edges, priority_ready = priority_data
    local_states, local_edges, local_ready = local_priority_data
    rendered_targets = ", ".join(f"live {target}" for target in targets)
    commit = f"⟨live {source}, [{action}], [{rendered_targets}]⟩"
    rendered_cover = ", ".join(f"live {vertex}" for vertex in cover)
    counted_ready = lean_ready_rows(counted_frames, lambda *_frame: 1)
    array_ready = lean_ready_rows(array_frames, lambda _actor, msg, *_frame: msg)
    proof = output / "NativeFaultAwareJournal.lean"
    proof.write_text(f"""import JournalFaultAwareAuditFixture
import JournalFaultRollback
import JournalAttemptRows
import JournalBatchAudit
import JournalJavaCountedBody
import JournalJavaArraySend
import JournalNativeGuardText

open AriaJournalFaultAwareAuditFixture AriaFaultAuditCertificate
open AriaFinitePor AriaOnlineCommitCertificate AriaTimedJournalProof

def emittedFull : List Edge := {lean_edges(full)}
def emittedReduced : List Edge := {lean_edges(reduced)}
def emittedCommit : Row := {commit}
def emittedCycleCover : List Nat := [{rendered_cover}]
def emittedArray : List Edge := {lean_edges(array_edges)}
def emittedArrayStates : List Nat := {array_states}
def emittedBytes : List Nat := {payload}

-- Java generates and the native audit executes this array/send model.
-- The scalar source checker cannot certify its run handler.
def admittedArraySource := include_str "ArraySend.rebeca"

theorem admittedArrayOutsideScalarBatch :
    AriaScalarRebecaSource.parseHandler admittedArraySource "Probe" "run" = none := by
  have missing :
      (AriaScalarRebecaSource.parseHandler admittedArraySource "Probe" "run").isNone = true := by
    native_decide
  cases parsed : AriaScalarRebecaSource.parseHandler admittedArraySource "Probe" "run" with
  | none => rfl
  | some _ => simp [parsed] at missing

theorem scalarBatchCannotCoverAdmittedArray (handlers : List AriaJournalBatchAudit.Handler) :
    AriaJournalBatchAudit.checkHandlers admittedArraySource
      [("Probe", "run"), ("Probe", "consume")] handlers = false := by
  cases hcheck : AriaJournalBatchAudit.checkHandlers admittedArraySource
      [("Probe", "run"), ("Probe", "consume")] handlers with
  | false => rfl
  | true =>
    simp only [AriaJournalBatchAudit.checkHandlers, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hcheck
    have declared : ("Probe", "run") ∈ handlers.map AriaJournalBatchAudit.Handler.key := by
      rw [hcheck.1.2]
      simp
    obtain ⟨entry, member, sameKey⟩ := List.mem_map.mp declared
    rcases entry with ⟨actor, name, cpp, body⟩
    change (actor, name) = ("Probe", "run") at sameKey
    cases sameKey
    have checked := hcheck.2 _ member
    simp [AriaJournalScalarText.check, admittedArrayOutsideScalarBatch] at checked

def countedCppEdges : List Edge := {lean_edges(counted_edges)}

def countedExport := include_str "journal-loop-ast.json"
def countedActorCpp := include_str "counted-loop-audit/ProbeActor.cpp"

example : (AriaJournalJavaDispatch.decode countedExport
    (fun actor => if actor == "Probe" then some countedActorCpp else none)
    (fun _ name => some name)) = some [[("run", "run")]] := by native_decide

def countedExpected : Nat → List AriaJournalReadyFrames.Frame
  | 0 => [⟨⟨1, 0, 1, 0, 2147483647⟩, 0, []⟩]
  | _ => []

def countedEmitted : Nat → List AriaJournalReadyFrames.Frame
{counted_ready}
  | _ => []

def checkCountedModel (exported : String) (frames : Nat → List AriaJournalReadyFrames.Frame)
    (edges : List Edge) :=
  AriaJournalJavaCountedBody.checkReadyOnline exported "Probe" "run" 12 1 1
    [0] countedExpected frames countedCppEdges edges observe [live 0, fault .assertion] []

theorem countedCppAccepted : checkCountedModel countedExport countedEmitted countedCppEdges =
    true := by native_decide

def countedCppFaults := AriaJournalJavaCountedBody.checked_ready_body_faults countedCppAccepted

example : checkCountedModel countedExport countedEmitted countedCppEdges.dropLast = false :=
  by native_decide

example : checkCountedModel countedExport (fun _ => []) countedCppEdges = false :=
  by native_decide

example : checkCountedModel (countedExport.replace "while" "unsupported")
    countedEmitted countedCppEdges = false := by native_decide

def emittedSeen : List Nat := [live 0, live 1, fault .assertion]

theorem nativePublication :
    AriaJournalCycleWitness.certify 0 disjointStates disjointReference emittedFull
      emittedReduced observe emittedSeen [emittedCommit] [emittedCycleCover] =
      some ⟨emittedReduced, [emittedCommit]⟩ := by decide

example (reason : Failure) :=
  (AriaJournalCycleWitness.certified_cycle_and_faults nativePublication).2.1 reason

example :=
  (AriaJournalCycleWitness.certified_cycle_and_faults nativePublication).2.2
    emittedCommit (by simp)

example :
    AriaJournalTranscriptProducer.certify 0 disjointStates disjointReference emittedFull
      emittedReduced id emittedSeen [emittedCommit] = some ⟨emittedFull, []⟩ := by decide

example :
    AriaJournalTranscriptProducer.certify 0 disjointStates disjointReference emittedFull
      emittedReduced observe emittedSeen [{{emittedCommit with targets := [live 0]}}] =
        some ⟨emittedFull, []⟩ := by decide

example :
    AriaJournalCycleWitness.certify 0 disjointStates disjointReference emittedFull
      emittedReduced observe emittedSeen [emittedCommit] [[]] = none := by decide

theorem nativeArrayFull :
    checkAudit 0 emittedArrayStates arrayReference emittedArray emittedArray
      (fun _ => 0) observe (fun _ => .full) 0 = true := by decide

theorem nativeArrayPublication :
    AriaJournalTranscriptProducer.certify 0 emittedArrayStates arrayModeledNative emittedArray
      emittedArray observe ([0, 1, 2].map live ++ [fault .deadlock]) [] =
      some ⟨emittedArray, []⟩ := by decide

example :=
  AriaJournalScalarGuards.certified_scalar_transcript arrayLayout arraySchedule arrayDrained
    nativeArrayPublication

theorem nativeArrayOnline :
    AriaJournalTranscriptProducer.checkOnline 0 emittedArrayStates arrayModeledNative emittedArray
      emittedArray observe ([0, 1, 2].map live ++ [fault .deadlock]) [] = true := by native_decide

def arrayOnlineFaultsAndDecisions :=
  AriaJournalScalarGuards.checked_online_handler_faults_and_commits
    arrayLayout arraySchedule arrayDrained nativeArrayOnline

example :
    AriaJournalTranscriptProducer.checkOnline 0 emittedArrayStates arrayModeledNative emittedArray
      emittedArray.dropLast observe ([0, 1, 2].map live ++ [fault .deadlock]) [] = false := by
  native_decide

example : emittedBytes = arraySnapshot := by decide

def arrayExport := include_str "journal-array-ast.json"

def arrayReady : Nat → List AriaJournalReadyFrames.Frame
{array_ready}
  | _ => []

def checkArrayExport (exported : String) (frames : Nat → List AriaJournalReadyFrames.Frame)
    (edges : List Edge) (commits : List Row := []) :=
  AriaJournalJavaArraySend.checkOnline exported 6 emittedArrayStates frames emittedArray edges observe
    ([0, 1, 2].map live ++ [fault .deadlock]) commits

theorem nativeJavaArraySend : checkArrayExport arrayExport arrayReady emittedArray = true :=
  by native_decide

def javaArrayFaultsAndDecisions :=
  AriaJournalJavaArraySend.checked_array_send_faults nativeJavaArraySend

example : checkArrayExport arrayExport (fun s => if s = 1 then [] else arrayReady s)
    emittedArray = false := by native_decide

example : checkArrayExport arrayExport (fun s => if s = 1 then
    (arrayReady s).map (fun frame => {{ frame with payload := frame.payload.set 4 2 }})
    else arrayReady s) emittedArray = false := by native_decide

example : checkArrayExport arrayExport arrayReady emittedArray.dropLast = false :=
  by native_decide

example : checkArrayExport arrayExport arrayReady emittedArray
    [⟨live 0, [1], [fault .assertion]⟩] = false := by native_decide

-- Exhausting the traversal budget at the last live state cannot certify a partial graph.
example : AriaJournalJavaArraySend.checkOnline arrayExport 2 emittedArrayStates arrayReady
    emittedArray emittedArray observe ([0, 1, 2].map live ++ [fault .deadlock]) [] =
    false := by native_decide

def priorityArrayExport := include_str "journal-priority-array-ast.json"

def priorityStates : List Nat := {priority_states}
def priorityEdges : List Edge := {lean_edges(priority_edges)}
def priorityReady : Nat → List AriaJournalReadyFrames.Frame
{priority_ready}
  | _ => []

def checkPriorityTrace (exported : String) (frames : Nat → List AriaJournalReadyFrames.Frame)
    (edges : List Edge) :=
  AriaJournalJavaArraySend.checkOnline exported 32 priorityStates frames priorityEdges edges observe
    (priorityStates.map live ++ [fault .assertion]) []

theorem nativePriorityArraySend :
    checkPriorityTrace priorityArrayExport priorityReady priorityEdges = true := by native_decide

def priorityNativeBindings : List (List Nat) := {priority_bindings}

theorem nativePriorityGeneratedBindings :
    AriaJournalJavaArraySend.generatedActorBindings priorityArrayExport =
      some priorityNativeBindings := by native_decide

theorem nativePriorityBindings :
    AriaJournalJavaArraySend.checkActorBindings priorityArrayExport priorityNativeBindings = true :=
  by native_decide

example : AriaJournalJavaArraySend.checkActorBindings priorityArrayExport
    (priorityNativeBindings.set 2 [2, 0, 1, 0]) = false := by native_decide

example : AriaJournalJavaArraySend.checkActorBindings
    (include_str "journal-priority-constructor-ast.json") priorityNativeBindings = true :=
  by native_decide

theorem constructorArgsNativeRun :
    AriaJournalJavaArraySend.checkNativeRun
      (include_str "journal-priority-constructor-ast.json") priorityNativeBindings
      32 priorityStates priorityReady priorityEdges priorityEdges observe
      (priorityStates.map live ++ [fault .assertion]) [] = true := by native_decide

def constructorArgsFaults :=
  AriaJournalJavaArraySend.checked_native_run_preserves_faults constructorArgsNativeRun

def checkPriorityRun (bindings : List (List Nat)) (edges : List Edge) :=
  AriaJournalJavaArraySend.checkNativeRun priorityArrayExport bindings 32 priorityStates
    priorityReady priorityEdges edges observe (priorityStates.map live ++ [fault .assertion]) []

theorem nativePriorityRun : checkPriorityRun priorityNativeBindings priorityEdges = true :=
  by native_decide

def twoArgEdges : List Edge := [(live 0, 1, live 1), (live 1, 0, fault .deadlock)]
def twoArgReady : Nat → List AriaJournalReadyFrames.Frame
  | 0 => [⟨⟨1, 0, 1, 0, 2147483647⟩, 0, [7, 0, 0, 0, 9, 0, 0, 0]⟩]
  | _ => []

theorem twoArgRun :
    AriaJournalJavaArraySend.checkNativeRun (include_str "JournalTwoArgs.json") [[0]]
      4 [0, 1] twoArgReady twoArgEdges twoArgEdges observe
      [live 0, live 1, fault .deadlock] [] = true := by native_decide

def parameterReady : Nat → List AriaJournalReadyFrames.Frame
  | 0 => [⟨⟨1, 0, 1, 0, 2147483647⟩, 0, [7,0,0,0]⟩]
  | _ => []

theorem parameterWriteAccepted :
    AriaJournalJavaArraySend.checkNativeRun (include_str "ParameterWrite.json") [[0]]
      4 [0,1] parameterReady twoArgEdges twoArgEdges observe
      [live 0, live 1, fault .deadlock] [] = true := by native_decide
def parameterWriteFaults :=
  AriaJournalJavaArraySend.checked_native_run_preserves_faults parameterWriteAccepted

def choiceReady : Nat → List AriaJournalReadyFrames.Frame
  | 0 => [⟨⟨1, 0, 1, 0, 2147483647⟩, 0, []⟩]
  | _ => []

def pulseEdges : List Edge := [(live 0,1,live 0)]
def pulseRun (seen : List Nat) (raw : List Edge) :=
  AriaJournalJavaArraySend.strictRun (include_str "Single.json") [[0]] 2 [0] choiceReady
    pulseEdges raw observe seen [] []

theorem pulseAccepted : pulseRun [live 0] pulseEdges = some pulseEdges := by native_decide
def pulseGuarantee := AriaJournalJavaArraySend.strict_sound pulseAccepted
-- Even when the edge lists coincide, a bad visited set must not pass via fallback.
example : pulseRun [] pulseEdges = none := by native_decide
example : pulseRun [live 0] [] = none := by native_decide
example : AriaJournalJavaArraySend.strictReduction (include_str "Single.json") [[0]]
    2 [0] choiceReady pulseEdges pulseEdges observe [live 0] [] [] = none := by native_decide

def simpleEdges : List Edge := {lean_edges(choice_edges[0])}
def branchEdges : List Edge := {lean_edges(choice_edges[1])}

def simpleRun (edges : List Edge) :=
  AriaJournalJavaArraySend.checkNativeRun (include_str "DynamicChoice.json") [[0]]
    5 [0,1,2] choiceReady simpleEdges edges observe [live 0,live 1,live 2,fault .deadlock] []

def branchRun (edges : List Edge) :=
  AriaJournalJavaArraySend.checkNativeRun (include_str "BranchChoice.json") [[0]]
    6 [0,1,2,3] choiceReady branchEdges edges observe
    [live 0,live 1,live 2,live 3,fault .assertion,fault .deadlock] []

theorem simpleAccepted : simpleRun simpleEdges = true := by native_decide
theorem branchAccepted : branchRun branchEdges = true := by native_decide
example : simpleRun (simpleEdges.eraseIdx 1) = false := by native_decide
example : branchRun (branchEdges.eraseIdx 3) = false := by native_decide
def simpleFaults := AriaJournalJavaArraySend.checked_native_run_preserves_faults simpleAccepted
def branchFaults := AriaJournalJavaArraySend.checked_native_run_preserves_faults branchAccepted

def refReady (peer : UInt8) : Nat → List AriaJournalReadyFrames.Frame
  | 0 => [⟨⟨1, 0, 1, 0, 2147483647⟩, 0, [1,0,0,0,peer,0,0,0,1,0,0,0,0,0,0,0]⟩]
  | 1 => [⟨⟨2, 1, 1, 0, 2147483647⟩, 0, []⟩]
  | _ => []

def refEdges : List Edge := [(live 0, 1, live 1), (live 1, 2, live 2), (live 2, 0, fault .deadlock)]
def refRun (peer : UInt8) :=
  AriaJournalJavaArraySend.checkNativeRun (include_str "JournalActorPayload.json") [[0,1],[1]]
    5 [0, 1, 2] (refReady peer) refEdges refEdges observe
    [live 0, live 1, live 2, fault .deadlock] []

theorem refsAccepted : refRun 1 = true := by native_decide
example : refRun 0 = false := by native_decide
def refFaults := AriaJournalJavaArraySend.checked_native_run_preserves_faults refsAccepted

theorem aliasAccepted :
    AriaJournalJavaArraySend.checkNativeRun (include_str "JournalLocalAlias.json") [[0,1],[1]]
      5 [0,1,2] (refReady 1) refEdges refEdges observe
      [live 0,live 1,live 2,fault .deadlock] [] = true := by native_decide
def aliasFaults := AriaJournalJavaArraySend.checked_native_run_preserves_faults aliasAccepted

def mixedReady (lastByte : UInt8) : Nat → List AriaJournalReadyFrames.Frame
  | 0 => [⟨⟨1, 0, 1, 0, 2147483647⟩, 0, [7,0,0,0,9,0,0,0,2,1,3,lastByte]⟩]
  | _ => []

def mixedRun (lastByte : UInt8) :=
  AriaJournalJavaArraySend.checkNativeRun (include_str "JournalMixedPayload.json") [[0]]
    4 [0, 1] (mixedReady lastByte) twoArgEdges twoArgEdges observe
    [live 0, live 1, fault .deadlock] []

theorem mixedAccepted : mixedRun 5 = true := by native_decide
example : mixedRun 1 = false := by native_decide
def mixedFaults := AriaJournalJavaArraySend.checked_native_run_preserves_faults mixedAccepted

def booleanExport := include_str "BooleanGuard.json"
def booleanCpp := include_str "BooleanGuard.cpp"
def booleanReady : Nat → List AriaJournalReadyFrames.Frame
  | 0 => [⟨⟨1, 0, 1, 0, 2147483647⟩, 0, [1]⟩]
  | _ => []

theorem booleanRun :
    AriaJournalJavaArraySend.checkNativeRun booleanExport [[0]]
      4 [0, 1] booleanReady twoArgEdges twoArgEdges observe
      [live 0, live 1, fault .deadlock] [] = true := by native_decide

theorem booleanText :
    AriaJournalNativeGuardText.checkAssertionText booleanExport booleanCpp "Probe" "run" = true :=
  by native_decide

example : AriaJournalNativeGuardText.checkAssertionText booleanExport
    (booleanCpp.replace "(!_ref_active)" "(_ref_active)") "Probe" "run" = false := by native_decide

def booleanFaults :=
  And.intro (AriaJournalNativeGuardText.checked_assertion_text booleanText)
    (AriaJournalJavaArraySend.checked_native_run_preserves_faults booleanRun)

def checkUnifiedLoop (exported : String) (edges : List Edge) :=
  AriaJournalJavaArraySend.checkNativeRun exported [[0]] 2 [0] countedEmitted
    countedCppEdges edges observe [live 0, fault .assertion] []

theorem unifiedLoopAccepted : checkUnifiedLoop countedExport countedCppEdges = true :=
  by native_decide

def unifiedLoopFaults :=
  AriaJournalJavaArraySend.checked_native_run_preserves_faults unifiedLoopAccepted

example : checkUnifiedLoop countedExport [] = false := by native_decide
example : checkUnifiedLoop (countedExport.replace "while" "unsupported") countedCppEdges =
    false := by native_decide

def twoArgCpp := include_str "TwoArgsActor.cpp"
def twoArgText := AriaJournalNativeGuardText.checkAssertionText
  (include_str "JournalTwoArgs.json") twoArgCpp "Probe" "run"

theorem twoArgTextAccepted : twoArgText = true := by native_decide

example : AriaJournalNativeGuardText.checkAssertionText (include_str "JournalTwoArgs.json")
    (twoArgCpp.replace "_ref_a==_ref_b" "_ref_a==_ref_a") "Probe" "run" = false := by native_decide

def twoArgFaults :=
  And.intro (AriaJournalNativeGuardText.checked_assertion_text
      (exported := include_str "JournalTwoArgs.json") (cpp := twoArgCpp)
      (actor := "Probe") (handler := "run") twoArgTextAccepted)
    (AriaJournalJavaArraySend.checked_native_run_preserves_faults twoArgRun)

def nativeTickCpp := include_str "PrioritySourceActor.cpp"

def checkTickText (source : String) :=
  AriaJournalNativeGuardText.checkAssertionText priorityArrayExport source "Source" "tick" 26

theorem nativeTickGuardChecked : checkTickText nativeTickCpp = true := by native_decide

example : checkTickText (nativeTickCpp.replace "_ref_collector==_ref_alias" "_ref_other==_ref_alias") = false := by native_decide
example : checkTickText (nativeTickCpp.replace ")(0)]==_ref_n" ")(1)]==_ref_n") = false := by native_decide
example : checkTickText (nativeTickCpp.replace "Narrow<byte>" "Narrow<short>") = false := by native_decide
example : checkTickText (nativeTickCpp.replace "ariaCheckedIntAdd" "ariaCheckedInt") = false := by native_decide

def priorityFaultsAndDecisions :=
  And.intro (AriaJournalNativeGuardText.checked_assertion_text
      (exported := priorityArrayExport) (cpp := nativeTickCpp) (actor := "Source")
      (handler := "tick") (line := 26) nativeTickGuardChecked)
    (AriaJournalJavaArraySend.checked_native_run_preserves_faults nativePriorityRun)

example : checkPriorityRun (priorityNativeBindings.set 2 [2, 0, 1, 0]) priorityEdges = false :=
  by native_decide

example : checkPriorityRun priorityNativeBindings priorityEdges.dropLast = false :=
  by native_decide

example : checkPriorityTrace priorityArrayExport
    (fun s => if s = 0 then [] else priorityReady s) priorityEdges = false := by native_decide

example : checkPriorityTrace priorityArrayExport priorityReady priorityEdges.dropLast = false :=
  by native_decide

def localPriorityExport := include_str "journal-local-priority-array-ast.json"
def localPriorityStates : List Nat := {local_states}
def localPriorityEdges : List Edge := {lean_edges(local_edges)}
def localPriorityReady : Nat → List AriaJournalReadyFrames.Frame
{local_ready}
  | _ => []

theorem nativeLocalPriority :
    AriaJournalJavaArraySend.checkOnline localPriorityExport 32 localPriorityStates
      localPriorityReady localPriorityEdges localPriorityEdges observe
      (localPriorityStates.map live ++ [fault .assertion]) [] = true := by native_decide

def localPriorityFaults :=
  AriaJournalJavaArraySend.checked_array_send_faults nativeLocalPriority

{multi_actor_proof(multi_data, "journal-multiactor-ast.json")}
namespace PrioritizedReduction

{multi_actor_proof(prioritized_data, "journal-prioritized-reduction-ast.json")}
end PrioritizedReduction

open AriaJournalOrderedEvaluation

def emittedInitial : List Edge := {lean_edges(initial_edges)}
def emittedInitialStates : List Nat := {initial_states}
theorem initialNativeRun :
    AriaJournalJavaArraySend.checkNativeRun
      (include_str "journal-constructor-fault-ast.json") [[0]]
      0 emittedInitialStates (fun _ => []) emittedInitial emittedInitial observe
      [live 0, fault .numericOverflow] [] = true := by native_decide

def initialNativeFaults :=
  AriaJournalJavaArraySend.checked_native_run_preserves_faults initialNativeRun

def constructorArgs : List (Eval (Sum Int32 Bool)) :=
  [((AriaJournalScalarGuards.native.binary .add 2147483647 1).map Sum.inl),
    .ok (.inr (decide (5 > 1)))]
def constructorBody (_ : List (Sum Int32 Bool)) : Expansion Nat :=
  fun _ => [(0, .fault .assertion)]

theorem overflowBeforeConstructor : Arguments constructorArgs (.error .numericOverflow) :=
  .firstFault .numericOverflow _

theorem initialPublication :
    AriaJournalTranscriptProducer.certify 0 emittedInitialStates
      (withInitialization 0 (arguments constructorArgs) constructorBody)
      emittedInitial emittedInitial observe [live 0, fault .numericOverflow] [] =
      some ⟨emittedInitial, []⟩ := by decide

example :=
  certified_constructor_arguments overflowBeforeConstructor constructorBody initialPublication


def rollbackFull : List Edge := {lean_edges(rollback_edges)}
def rollbackStates : List Nat := {rollback_states}
def faultedSources : List Nat := [live {faulted}]

def rollbackReference : Expansion Nat
  | 0 => [(1, .advance 1), (1, .fault .numericOverflow), (2, .fault .assertion)]
  | 1 => [(2, .fault .assertion)]
  | _ => []

def rollbackSeen : List Nat := [live 0, live 1, fault .numericOverflow, fault .assertion]

theorem rollbackPublication :
    AriaJournalFaultRollback.certify 0 rollbackStates rollbackReference
      rollbackFull rollbackFull observe rollbackSeen [] [] faultedSources =
      some ⟨rollbackFull, []⟩ := by decide

example (reason : Failure) :=
  (AriaJournalFaultRollback.fault_safe_publication rollbackPublication).2.1 reason

example :
    AriaJournalFaultRollback.certify 0 rollbackStates rollbackReference
      rollbackFull rollbackFull observe rollbackSeen [⟨live 0, [1], [live 1]⟩]
      [[live 1]] faultedSources = none := by decide

open AriaJournalReadyFrames AriaJournalAttemptRows

def attemptRows : Nat → AttemptRow
{attempt_cases}
  | _ => []

def candidateFrame : Frame := ⟨⟨1, 0, 1, 0, 2147483647⟩, 0, []⟩
def otherFrame : Frame := ⟨⟨2, 1, 1, 0, 2147483647⟩, 1, []⟩
def expectedFrames : Nat → List Frame
  | 0 => [candidateFrame, otherFrame]
  | 1 => [otherFrame]
  | _ => []

def replayLookup : String → Option AriaResolvedSend.Binding := fun _ => none
def replayLayout : SelectLayouts := fun _ _ => none

def declaredAttempts (actor : Nat) : List (String × Handler replayLookup Nat) :=
  if actor = 0 then [("run", .choose
      (.arithmetic .add 0 1 (fun _ => .terminal (.advance 1)))
      (.arithmetic .add 2147483647 1 (fun _ => .terminal (.fault .assertion))))]
  else [("run", .terminal (.fault .assertion))]

theorem attemptsChecked :
    AriaJournalAttemptRows.certify 0 rollbackStates declaredAttempts expectedFrames
      (fun state => (attemptRows state).map Prod.fst) attemptRows (fun _ => false)
      replayLayout rollbackFull rollbackFull observe rollbackSeen [] =
      some ⟨rollbackFull, []⟩ := by decide

example :=
  AriaJournalAttemptRows.certified_attempts_preserve_faults attemptsChecked

def checkRollbackOnline (recorded : Nat → AttemptRow) (rows : List Row) : Bool :=
    AriaJournalAttemptRows.checkOnline 0 rollbackStates declaredAttempts expectedFrames
      (fun state => (attemptRows state).map Prod.fst) recorded (fun _ => false)
      replayLayout rollbackFull rollbackFull observe rollbackSeen rows

theorem rollbackOnlineExact : checkRollbackOnline attemptRows [] = true := by native_decide

def rollbackFaultsAndDecisions :=
  AriaJournalAttemptRows.checked_online_attempts_exact rollbackOnlineExact

-- Drop only the numeric-overflow result, leaving all ready occurrences.
example : checkRollbackOnline (fun s => if s = 0 then
    (attemptRows s).map (fun (frame, outcomes) =>
      (frame, outcomes.filter (· != .fault .numericOverflow))) else attemptRows s) [] =
    false := by native_decide

-- The full fallback is valid, but cannot certify this fabricated commit.
example : checkRollbackOnline attemptRows [⟨live 0, [1], [live 1]⟩] = false := by native_decide

example : checkAttempts rollbackStates replayLayout declaredAttempts expectedFrames
    (fun s => if s = 0 then (attemptRows s).dropLast else attemptRows s) = false := by decide
""")
    print(f"Generated Lean audit {proof}", flush=True)


if __name__ == "__main__":
    main()
