#!/usr/bin/env python3
"""Check fault replay and an array argument against actual generated FTTS traces."""

import argparse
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


def audit(jar, source, output):
    result = generate(jar, source, output, "--aria-fault-audit")
    if result.returncode or not (output / "TimedModelChecker.cpp").is_file():
        raise ValueError(result.stdout)
    report = compile_run(output, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    if report["result"] != "audit completed":
        raise ValueError(report)
    return parse((output / "errors.log").read_text())


def graph(rows, label):
    ids = {state: n for n, state in enumerate(rows)}
    edges = []
    for state, attempts in rows.items():
        for actor, slot, kind, value in attempts:
            target = f"live {ids[value]}" if kind == "advance" else f"fault .{value}"
            edges.append(f"(live {ids[state]}, {label(state, actor, slot)}, {target})")
    return ids, "[" + ", ".join(edges) + "]"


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
        target = ("fault .assertion" if destination == "assertion failed"
                  else f"live {ids[destination]}")
        online.append(f"(live {source}, {action}, {target})")
    diagnostics = (directory / "errors.log").read_text().splitlines()
    commit, = [line.split() for line in diagnostics if line.startswith("POR_COMMIT ")]
    cover_line, = [line.split() for line in diagnostics if line.startswith("POR_CYCLE_COVER ")]
    _, covered_source, *covered = cover_line
    if covered_source != commit[1]:
        raise ValueError("Cycle cover belongs to a different source")
    cover = ", ".join(f"live {state}" for state in sorted(ids[vertex] for vertex in covered))
    _, source, actor, slots, *targets = commit
    if slots != "0,":
        raise ValueError(("Unexpected selected slot", commit))
    retained = ", ".join(f"live {ids[target]}" for target in targets)
    return full, "[" + ", ".join(online) + "]", f"⟨live {ids[source]}, [{labels[actor]}], [{retained}]⟩", cover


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
    return list(ids.values()), edges, list(bytes.fromhex(receiver[-1]))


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
    rows, _ = audit(jar, source, output / "rollback-audit")
    ids, edges = graph(rows, lambda _state, actor, _slot: actor + 1)
    rejection, = [line.split()[1] for line in diagnostics.splitlines()
                  if line.startswith("POR_TRIAL_FAULT_REJECT ")]
    state = rejection.removeprefix("state=") + "_0"
    return list(ids.values()), edges, ids[state]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    with ThreadPoolExecutor(max_workers=4) as pool:
        disjoint = pool.submit(disjoint_case, args.rmc_jar.resolve(), output)
        array = pool.submit(array_case, args.rmc_jar.resolve(), output)
        constructor = pool.submit(constructor_case, args.rmc_jar.resolve(), output)
        rollback = pool.submit(rollback_case, args.rmc_jar.resolve(), output)
        full, reduced, commit, cover = disjoint.result()
        array_states, array_edges, payload = array.result()
        initial_states, initial_edges = constructor.result()
        rollback_states, rollback_edges, faulted = rollback.result()
    proof = output / "NativeFaultAwareJournal.lean"
    proof.write_text(f"""import JournalFaultAwareAuditFixture
import JournalFaultRollback

open AriaJournalFaultAwareAuditFixture AriaFaultAuditCertificate
open AriaFinitePor AriaOnlineCommitCertificate AriaTimedJournalProof

def emittedFull : List Edge := {full}
def emittedReduced : List Edge := {reduced}
def emittedCommit : Row := {commit}
def emittedCycleCover : List Nat := [{cover}]
def emittedArray : List Edge := {array_edges}
def emittedArrayStates : List Nat := {array_states}
def emittedBytes : List Nat := {payload}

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

example : emittedBytes = arraySnapshot := by decide

open AriaJournalOrderedEvaluation

def emittedInitial : List Edge := {initial_edges}
def emittedInitialStates : List Nat := {initial_states}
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


def rollbackFull : List Edge := {rollback_edges}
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
""")
    print(f"Generated Lean audit {proof}", flush=True)


if __name__ == "__main__":
    main()
