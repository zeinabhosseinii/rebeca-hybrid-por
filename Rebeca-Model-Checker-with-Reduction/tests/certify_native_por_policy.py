#!/usr/bin/env python3
"""Verify committed native POR choices against the fully explored graph."""

import argparse
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import os
from pathlib import Path

from certify_native_svi_graph import instrument as complete_worklist
from run_cycle_barriers import ROOT, compile_run
from validate_expansion_coverage import collect, instrument, parse_graph
from validate_local_svi_gate import prepare_case, scalar_expression_variant


def run(directory, use_por, journal_fragment=False):
    source = directory / "TimedModelChecker.cpp"
    complete_worklist(directory)
    instrument(source)
    result = compile_run(directory, ["-DPOR_DIAGNOSTICS", "-DEXPORT_STATE_SPACE"])
    if result["result"] != "satisfied":
        raise ValueError((directory, result))
    diagnostics = (directory / "errors.log").read_text()
    expanded = [line.split()[1] for line in diagnostics.splitlines() if line.startswith("CERT_EXPANDED ")]
    if not use_por:
        # The PO-off build has no POR_STATE events. Reuse its actual worklist events.
        diagnostics += "".join(f"POR_STATE state={s.removesuffix('_0')}\n" for s in expanded)
    (directory / "diagnostics.log").write_text(diagnostics)
    states, rows, _ = collect(directory)
    if len(expanded) != len(states) or set(expanded) != states.keys():
        raise ValueError((directory, "incomplete native worklist"))
    if use_por and journal_fragment:
        ready = {sid: set() for sid in states}
        for line in diagnostics.splitlines():
            if line.startswith("POR_READY_SLOT "):
                _, sid, actor, slot = line.split()
                occurrence = (actor, int(slot))
                if occurrence in ready[sid]:
                    raise ValueError(f"duplicate ready slot at {sid}: {occurrence}")
                ready[sid].add(occurrence)
        # These fixtures have one priority and zero arrival times.
        for sid, (_, actors) in states.items():
            expected = {(actor, slot) for actor, _, _, queue in actors for slot in range(len(queue))}
            if ready[sid] != expected:
                raise ValueError(("incomplete scheduler trace", sid, ready[sid], expected))
            rows[sid]["ready_occurrences"] = sorted(ready[sid])
    commits = []
    if use_por:
        for line in diagnostics.splitlines():
            if line.startswith("POR_CYCLE_COVER "):
                _, source, *cover = line.split()
                if "cycle_cover" in rows[source]:
                    raise ValueError(f"Duplicate cycle cover for {source}")
                rows[source]["cycle_cover"] = cover
            if line.startswith("POR_COMMIT "):
                _, source, actor, indices, *targets = line.split()
                slots = [int(index) for index in indices.rstrip(",").split(",")]
                if journal_fragment and any((actor, slot) not in ready[source] for slot in slots):
                    raise ValueError(f"commit selected a slot absent from the scheduler trace at {source}")
                commits.append((source, actor, slots, targets))
    return states, rows, commits


def reachable_without(source, selected, successors):
    visited = {source}
    pending = deque([source])
    while pending:
        for action, target in successors[pending.popleft()]:
            if action not in selected and target not in visited:
                pending.append(target)
                visited.add(target)
    return sorted(visited)


def certificate(full, journal):
    full_states, full_rows, _ = full
    journal_states, journal_rows, commits = journal
    states = {signature: i for i, signature in enumerate(full_states.values())}
    views = {}
    view = []
    for propositions, actors in states:
        observed = propositions, tuple((name, fields) for name, _, fields, _ in actors)
        view.append(views.setdefault(observed, len(views)))
    action_ids = {}

    def action_id(key):
        actor, promoted_queue = key
        # The first promoted frame retains its sender, arguments and metadata.
        # Identical occurrence labels share all outcomes in the certificate.
        name = actor, promoted_queue[0]
        return action_ids.setdefault(name, len(action_ids))

    def edges(s, outcomes):
        return {(s, action_id(action), states[target]) for action, target in sorted(outcomes)}

    full_edges = set()
    online_edges = set()
    successors = defaultdict(set)
    seen = []
    decisions = {}
    rank_dependencies = {s: set() for s in states.values()}
    for sid, row in full_rows.items():
        s = states[full_states[sid]]
        full_edges.update(edges(s, row["fallback"]))
    for s, action, t in full_edges:
        successors[s].add((action, t))
    for sid, row in journal_rows.items():
        s = states[journal_states[sid]]
        seen.append(s)
        outcome = row["decision"]
        committed = edges(s, row["fallback"] if outcome == "fallback" else row["committed"])
        online_edges.update(committed)
        if outcome != "partial":
            continue
        selected = {action_id(key) for key in row["selected"]}
        decisions[s] = sorted(selected), reachable_without(s, selected, successors)
        rank_dependencies[s].update(t for _, _, t in committed)
    if not decisions:
        raise ValueError("No partial decision was exercised")
    ranks = {}
    for s in TopologicalSorter(rank_dependencies).static_order():
        ranks[s] = max((ranks[t] + 1 for t in rank_dependencies[s]), default=0)
    enabled = set()
    for signature, source in states.items():
        for actor, _, _, queue in signature[1]:
            for frame in queue:
                details = dict(frame[1])
                if details.get("arrival") != "0" or details.get("deadline") != "infinity":
                    raise ValueError("This audit expects untimed finite queues")
                enabled.add((source, action_id((actor, (frame,)))))
    initial = states[full_states["1_0"]]
    if initial != states[journal_states["1_0"]]:
        raise ValueError("The initial states do not match")
    transcript = []
    cycle_covers = []
    for source, actor, slots, targets in commits:
        signature = journal_states[source]
        queue, = [queue for name, _, _, queue in signature[1] if name == actor]
        chosen = sorted({action_id((actor, (queue[slot],))) for slot in slots})
        transcript.append((states[signature], chosen,
                           [states[journal_states[target]] for target in targets]))
        cover = journal_rows[source].get("cycle_cover")
        cycle_covers.append(None if cover is None else
                            sorted(states[journal_states[vertex]] for vertex in cover))
    emitted_ready, expected_ready = [], []
    for sid, (props, actors) in journal_states.items():
        state = states[(props, actors)]
        actor_ids = {name: index for index, (name, _, _, _) in enumerate(actors)}
        observed = journal_rows[sid].get("ready_occurrences", [])
        emitted_ready.extend((state, actor_ids[actor], slot) for actor, slot in observed)
        expected_ready.extend((state, index, slot)
                              for index, (_, _, _, queue) in enumerate(actors)
                              for slot in range(len(queue)))
    return (sorted(full_edges), sorted(online_edges), sorted(seen), decisions,
            [ranks[s] for s in range(len(states))], view, initial, sorted(enabled), transcript, cycle_covers, sorted(emitted_ready), sorted(expected_ready))


def emit(output, module, data, journal_fragment=False):
    full, online, seen, decisions, ranks, view, initial, enabled, transcript, cycle_covers, emitted_ready, expected_ready = data
    import_name = module.replace("FinitePorPolicy", "OnlineCommitCertificate")
    rows = ", ".join(f"⟨{source}, {chosen}, {targets}⟩"
                     for source, chosen, targets in transcript)
    choices = ", ".join(f"({source}, {chosen})"
                        for source, (chosen, _) in decisions.items())
    cases = "\n".join(f"  | {s} => .reduced {chosen} {avoiding}"
                      for s, (chosen, avoiding) in sorted(decisions.items()))
    output.write_text(f"""import {import_name}

open AriaFinitePor AriaCond AriaPorSafety AriaOnlineCommitCertificate

def full : List Edge := {full}
def online : List Edge := {online}
def seen : List Nat := {seen}
def vertices : List Nat := List.range {len(ranks)}
def rank (s : Nat) : Nat := ({ranks} : List Nat)[s]?.getD 0
def view (s : Nat) : Nat := ({view} : List Nat)[s]?.getD 0
def decision : Nat → Decision
{cases}
  | _ => .full

def extended : List Edge := completeOutside full online seen
def enabled : List (Nat × Nat) := {enabled}
def partialChoices : List (Nat × List Nat) := [{choices}]
def nativeCommits : List Row := [{rows}]

theorem commitTranscriptChecked : checkTranscript nativeCommits online partialChoices rank = true := by decide

def nativeCommitTargetsExact :=
  checked_transcript_exact commitTranscriptChecked

def nativePartialGraphAcyclic :=
  checked_partial_acyclic commitTranscriptChecked

example : checkTranscript [] online partialChoices rank = false := by decide
example : checkTranscript (nativeCommits.map (fun row => {{ row with targets := [] }}))
    online partialChoices rank = false := by decide
example : checkTranscript (nativeCommits.map (fun row => {{ row with chosen := [] }}))
    online partialChoices rank = false := by decide

theorem allEnabledFramesDispatched :
    ∀ s a, (s, a) ∈ enabled → ∃ t, step full s a t := by
  have coverage : enabled.all
      (fun (s, a) => full.any (fun (origin, action, _) => origin == s && action == a)) = true := by
    decide
  intro s a ready
  have emitted := List.all_eq_true.mp coverage (s, a) ready
  obtain ⟨⟨source, action, t⟩, member, same⟩ := List.any_eq_true.mp emitted
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  exact ⟨t, same.1 ▸ same.2 ▸ member⟩

theorem eachDecisionChecked : check vertices full extended rank view decision = true := by decide

theorem nativeChoicesMatch :
    nativeCommits.all (matchesDecision vertices decision) = true := by decide

theorem eachRecordedDecisionValid (row : Row) (recordedRow : row ∈ nativeCommits)
    (bad : Nat → Prop) :
    AriaPorActionSets.PersistentSet (step full) (fun s => bad (view s))
      row.source (fun a => a ∈ row.chosen) ∧
    (∀ {{s a t}}, AriaPorActionSets.AvoidsSet (step full) (fun c => c ∈ row.chosen) row.source s →
      a ∈ row.chosen → step full s a t → view s = view t) ∧
    (∀ {{a t}}, a ∈ row.chosen → step full row.source a t →
      step online row.source a t ∧ rank t < rank row.source) := by
  obtain ⟨persistent, invisible, retained⟩ :=
    checked_native_commit_obligations eachDecisionChecked nativeChoicesMatch recordedRow bad
  have sources : nativeCommits.all (fun r => decide (r.source ∈ seen)) = true := by decide
  have explored := of_decide_eq_true (List.all_eq_true.mp sources row recordedRow)
  refine ⟨persistent, invisible, ?_⟩
  intro a t selected edge
  obtain ⟨kept, decreases⟩ := retained selected edge
  simp only [extended, completeOutside, step, List.mem_append, List.mem_filter,
    decide_eq_true_eq] at kept
  exact ⟨kept.resolve_right (fun extra => extra.2 explored), decreases⟩

example : (nativeCommits.map (fun row => {{ row with chosen := [] }})).all
    (matchesDecision vertices decision) = false := by decide

theorem observationsPreserved (bad : Nat → Prop) :
    (∃ t, Path (Erase (step full)) {initial} t ∧ bad (view t)) ↔
    (∃ t, Path (Erase (step online)) {initial} t ∧ bad (view t)) := by
  have rankBound : ∀ s ∈ vertices, rank s ≤ {max(ranks)} := by
    have facts : vertices.all (fun s => decide (rank s ≤ {max(ranks)})) = true := by decide
    exact fun s member => of_decide_eq_true (List.all_eq_true.mp facts s member)
  have targets : ∀ s a t, step full s a t → t ∈ vertices := by
    have facts : full.all (fun edge => decide (edge.2.2 ∈ vertices)) = true := by decide
    exact fun s a t member => of_decide_eq_true (List.all_eq_true.mp facts (s,a,t) member)
  have closed : ∀ s a t, step online s a t → t ∈ seen := by
    have facts : online.all (fun edge => decide (edge.2.2 ∈ seen)) = true := by decide
    exact fun s a t member => of_decide_eq_true (List.all_eq_true.mp facts (s,a,t) member)
  have retained := checked_choices_preserve_observations eachDecisionChecked
    {max(ranks)} rankBound targets bad {initial}
  exact retained.trans (by
    simp only [extended, completion_keeps_paths full online seen closed (by decide : {initial} ∈ seen)])

#print axioms allEnabledFramesDispatched
#print axioms eachRecordedDecisionValid
#print axioms observationsPreserved
""")

    if journal_fragment:
        if any(cover is None for cover in cycle_covers):
            raise ValueError("Missing native cycle cover for a journal commit")
        namespace = module.removesuffix("FinitePorPolicy")
        proof = output.read_text()
        proof = proof.replace("\n\nopen ", f"\nimport {namespace}JournalCycleWitness\n\nopen ", 1)
        output.write_text(proof + f"""
namespace NativeJournalPublication

open AriaFaultAuditCertificate AriaTimedJournalProof

-- Native full expansion is the baseline for this comparison.
def nativeBaseline : Expansion Nat := fun source =>
  (outgoing full source).map fun (_, action, target) => (action, .advance target)

def encodeEdges (edges : List Edge) : List Edge :=
  edges.map fun (source, action, target) => (live source, action, live target)

def encodeCommit (row : Row) : Row := ⟨live row.source, row.chosen, row.targets.map live⟩

def nativeReady : List (Nat × Nat × Nat) := {emitted_ready}
def queueReady : List (Nat × Nat × Nat) := {expected_ready}

theorem nativeReadyExact : nativeReady = queueReady := by decide

example (occurrence : Nat × Nat × Nat) :
    occurrence ∈ nativeReady ↔ occurrence ∈ queueReady := by rw [nativeReadyExact]

def emittedCycleCovers : List (List Nat) := ({cycle_covers} : List (List Nat)).map (List.map live)

theorem allNativeCommitsPublished :
    AriaJournalCycleWitness.certify {initial} vertices nativeBaseline
      (encodeEdges full) (encodeEdges online) view (seen.map live) (nativeCommits.map encodeCommit)
      emittedCycleCovers =
      some ⟨encodeEdges online, nativeCommits.map encodeCommit⟩ := by decide

def nativePublicationValidity :=
  AriaJournalCycleWitness.certified_cycle_and_faults allNativeCommitsPublished

example : AriaJournalCycleWitness.checkTranscriptCovers []
    (nativeCommits.map encodeCommit) [] = false := by decide

end NativeJournalPublication
""")


def check_inactive_trial_fallback(output, fixture, jar):
    journal, full = prepare_case(output, fixture, jar, journal_fragment=True)
    for directory in (journal, full):
        actor = directory / "CellActor.cpp"
        original = actor.read_text()
        anchor = "if ((_ref_requested>0)) {"
        if original.count(anchor) != 1:
            raise ValueError("Missing or ambiguous generated conditional handler")
        actor.write_text(original.replace(anchor, "if (_ref_requested == 0) _ref_x = 41; " + anchor))

    def initial_successors(directory, use_por):
        _, rows, _ = run(directory, use_por)
        _, _, edges = parse_graph(directory)
        count = sum(edge.get("source") == "1_0" for edge in edges)
        return rows["1_0"], count

    with ThreadPoolExecutor(max_workers=2) as pool:
        full_result = pool.submit(initial_successors, full, False)
        journal_result = pool.submit(initial_successors, journal, True)
        full_row, full_count = full_result.result()
        journal_row, journal_count = journal_result.result()

    log = (journal / "errors.log").read_text()
    if "POR_INACTIVE_REJECT state=1 " not in log or journal_row["decision"] != "fallback":
        raise ValueError(("Effectful trial did not fall back", log))
    if ("POR_COMMIT 1_0 " in log or full_row["fallback"] != journal_row["fallback"]
            or full_count != journal_count):
        raise ValueError(("Rejected trial changed the initial expansion", full_count, journal_count))
    print("effectful inactive trial rejected before publication; initial expansion matches full search", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--module", choices=("FinitePorPolicy", "AriaProofs.FinitePorPolicy"),
                        default="FinitePorPolicy")
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    parser.add_argument("--journal-fragment", action="store_true",
                        help="exercise the fragment runtime checks and cycle guard")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    os.environ.update(ARIA_PRUNE="1", ARIA_EXPORT="1")
    fixture = (ROOT / "tests/fixtures/ConditionalLocalSvi.rebeca").read_text()
    if args.journal_fragment:
        check_inactive_trial_fallback(output / "effectful-inactive", fixture, args.rmc_jar.resolve())
    for name, model in {"local": fixture, "scalars": scalar_expression_variant(fixture)}.items():
        journal, full = prepare_case(output / name, model, args.rmc_jar.resolve(), journal_fragment=args.journal_fragment)
        with ThreadPoolExecutor(max_workers=2) as pool:
            full_run = pool.submit(run, full, False)
            journal_run = pool.submit(run, journal, True, args.journal_fragment)
            result = certificate(full_run.result(), journal_run.result())
        emit(output / f"{name}Policy.lean", args.module, result, args.journal_fragment)
        print(name, "committed partial decisions", len(result[3]), flush=True)


if __name__ == "__main__":
    main()
