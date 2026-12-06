#!/usr/bin/env python3
"""Compare exported outcomes with Lean's independent ExpansionCoverage semantics."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re

from run_cycle_barriers import ROOT, compile_run
from validate_expansion_coverage import collect, instrument, parse_graph
from validate_local_svi_gate import prepare_case


def frame_payload(frame, actor):
    call, attrs = frame
    if dict(attrs) != dict(arrival="0", deadline="infinity", sender=actor):
        raise ValueError(("unexpected frame metadata", frame, actor))
    match = re.fullmatch(r"choose\((7|9)\)", call) if actor == "worker" else None
    if match:
        return int(match[1])
    if actor == "spinner" and call == "tick()":
        return None
    raise ValueError(("unexpected message", frame, actor))


def state(signature):
    propositions, actors = signature
    if propositions or len(actors) != 2:
        raise ValueError(("state outside the reference fixture", signature))
    expected = {"worker": "Worker.value", "spinner": "Spinner.bit"}
    values = {}
    queue = []
    for actor, time, variables, frames in actors:
        if actor in values or actor not in expected or time != "0":
            raise ValueError(("unexpected actor", actor, time))
        (value, attrs), = variables
        if dict(attrs) != dict(name=expected[actor], type="int"):
            raise ValueError(("unexpected store field", actor, variables))
        values[actor] = int(value)
        payloads = [frame_payload(frame, actor) for frame in frames]
        if actor == "worker":
            queue = payloads
        elif payloads != [None]:
            raise ValueError(("the spinner must have exactly one queued tick", frames))
    if values["spinner"] not in (0, 1) or values["worker"] < 0:
        raise ValueError(("unexpected store value", values))
    return f"⟨{queue}, {values['worker']}, {str(bool(values['spinner'])).lower()}⟩"


def native_run(directory):
    instrument(directory / "TimedModelChecker.cpp")
    report = compile_run(directory, ["-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"])
    if report["result"] != "satisfied":
        raise ValueError((directory, report))
    (directory / "diagnostics.log").write_text((directory / "errors.log").read_text())
    return report


def full_rows(directory):
    states, queues, transitions = parse_graph(directory)
    observed = defaultdict(set)
    actions = [line.split()[1:] for line in (directory / "diagnostics.log").read_text().splitlines()
               if line.startswith("EXP_STEP ")]
    if len(actions) != len(transitions):
        raise ValueError("PO-off dispatches and exported edges have different counts")
    for action, edge in zip(actions, transitions, strict=True):
        row = dict(part.split("=", 1) for part in action)
        source = row["state"] + "_0"
        actor = row["actor"]
        index = int(row["slot"])
        bound = frame_payload(queues[source][actor][index], actor)
        call = edge.find("messageserver")
        if (edge.get("source") != source or call.get("owner") != actor or call.get("sender") != actor
                or call.get("title").lower() != ("choose" if bound is not None else "tick")):
            raise ValueError(("dispatch does not match the exported transition", row, call.attrib))
        if actor == "spinner" and index != 0:
            raise ValueError(("spinner dispatched a non-head slot", row))
        slot = f"Slot.worker {index}" if actor == "worker" else "Slot.spinner"
        observed[source].add(f"({slot}, {state(states[edge.get('destination')])})")
    return [f"⟨{state(signature)}, [{', '.join(sorted(observed[sid]))}]⟩"
            for sid, signature in states.items()]


def key(choice):
    actor, promoted = choice
    payload, *remaining = [frame_payload(frame, actor) for frame in promoted]
    return (f"Choice.worker {payload} {remaining}" if actor == "worker" else "Choice.spinner")


def chosen_rows(directory):
    states, rows, skipped = collect(directory)
    result = []
    for sid, row in rows.items():
        committed = row["fallback"] if row["decision"] == "fallback" else row["committed"]
        selected = ({choice for choice, _ in committed}
                    if row["decision"] == "fallback" else row["selected"])
        picks = ", ".join(sorted({key(selected_choice) for selected_choice in selected}))
        outcomes = ", ".join(sorted({f"({key(action)}, {state(target)})" for action, target in committed}))
        result.append(f"⟨{state(states[sid])}, [{picks}], [{outcomes}]⟩")
    return result, skipped


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    parser.add_argument("--choices", choices=("standard", "duplicates"), default="standard")
    parser.add_argument("--module", choices=("ExpansionReference", "AriaProofs.ExpansionReference"),
                        default="ExpansionReference")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    os.environ.update(ARIA_PRUNE="1", ARIA_EXPORT="1")
    fixture = ROOT / "tests/fixtures/ExpansionCoverage.rebeca"
    source = fixture.read_text()
    if args.choices != "standard":
        old = "payload + ?(0, 1)"
        if source.count(old) != 1:
            raise ValueError("Expected the reference choice expression")
        source = source.replace(old, "payload + ?(0, 0, 1)")
    journal, full = prepare_case(output / "fixture", source, args.rmc_jar.resolve())
    with ThreadPoolExecutor(max_workers=2) as pool:
        full_report, journal_report = pool.map(native_run, (full, journal))
    full_data = ",\n  ".join(full_rows(full))
    selected, skipped = chosen_rows(journal)
    chosen_data = ",\n  ".join(selected)
    fixture_module = args.module.replace("ExpansionReference", "UntimedExpansionFixture")
    (output / "ExpansionExecution.lean").write_text(f"""import {args.module}
import {fixture_module}

open AriaExpansionReference

def nativeFull : List FullRow := [
  {full_data}
]

def journalChoices : List ChosenRow := [
  {chosen_data}
]

theorem completeNativeOutcomes : fullChecked nativeFull = true := by decide
theorem completeSelectedOutcomes : choicesChecked journalChoices = true := by decide

theorem generalizedModelMatchesNative :
    nativeFull.all (fun row => AriaExpansion.sameOutcomeSet
      (AriaUntimedFixture.expected row.state) (row.observed.map some)) = true := by decide


theorem nativeStateSpaceExact (s : State) :
    s ∈ nativeFull.map FullRow.state ↔ AriaCond.Path referenceEdge initial s := by
  have discovery : connected [initial] (nativeFull.map FullRow.state) = true := by decide
  exact ⟨checked_states_reachable discovery, checked_full_covers_reachable completeNativeOutcomes⟩

#print axioms completeNativeOutcomes
#print axioms completeSelectedOutcomes
#print axioms nativeStateSpaceExact
#print axioms generalizedModelMatchesNative
""")
    print("full", full_report, "journal", journal_report, "duplicate skips", skipped, flush=True)


if __name__ == "__main__":
    main()
