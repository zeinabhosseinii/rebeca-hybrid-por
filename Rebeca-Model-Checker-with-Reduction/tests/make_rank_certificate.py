#!/usr/bin/env python3
"""Turn a checked worklist trace into a Lean rank certificate."""

import argparse
from collections import defaultdict, deque
from pathlib import Path


def rank_graph(log):
    vertices, partial = set(), set()
    outgoing, incoming = defaultdict(set), defaultdict(set)
    for line in log.read_text().splitlines():
        words = line.split()
        if not words or words[0] not in {"POR_STATE", "WL_COMMIT", "WL_EDGE"}:
            continue
        fields = dict(piece.split("=", 1) for piece in words[1:])
        if words[0] == "POR_STATE":
            vertex = int(fields["state"])
            if vertex in vertices:
                raise ValueError(f"state expanded twice: {vertex}")
            vertices.add(vertex)
        elif words[0] == "WL_COMMIT":
            source = int(fields["source"])
            if source in partial or fields["inserted"] != "1":
                raise ValueError(f"partial decision registered twice: {source}")
            partial.add(source)
        else:
            source, target = int(fields["source"]), int(fields["target"])
            if source not in partial:
                raise ValueError(f"edge outside a committed partial batch: {source} → {target}")
            outgoing[source].add(target)
            incoming[target].add(source)
    if not vertices or not partial <= vertices or not incoming.keys() <= vertices:
        raise ValueError("the trace is missing states")
    if any(not outgoing[s] for s in partial):
        raise ValueError("a committed batch is empty")
    remaining = {s: len(outgoing[s]) for s in vertices}
    ranks = {s: 0 for s in vertices}
    ready = deque(s for s in vertices if not outgoing[s])
    processed = 0
    while ready:
        target = ready.popleft()
        processed += 1
        for source in incoming[target]:
            ranks[source] = max(ranks[source], ranks[target] + 1)
            remaining[source] -= 1
            if remaining[source] == 0:
                ready.append(source)
    if processed != len(vertices):
        raise ValueError("a committed partial cycle has no decreasing rank")
    edges = [(s, t) for s in sorted(vertices) for t in sorted(outgoing[s])]
    return ranks, edges


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--lean-module", default="PorSafety",
                        choices=["PorSafety", "AriaProofs.PorSafety"])
    args = parser.parse_args()
    ranks, edges = rank_graph(args.trace)
    upper = max(ranks.values())
    args.output.write_text(f"""import {args.lean_module}

-- Certificate for the committed graph, excluding rejected trial edges.
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def vertices : List Nat := {sorted(ranks)}
def acceptedEdges : List (Nat × Nat) := {edges}
def rankTable : Array Nat := #{[ranks.get(s, 0) for s in range(max(ranks) + 1)]}
def rank (state : Nat) : Nat := rankTable[state]?.getD 0

example : AriaPorSafety.checkRanks vertices acceptedEdges rank {upper} = true := by
  decide
""")
    print(f"{len(ranks)} vertices, {len(edges)} committed edges, maximum rank {upper}")


if __name__ == "__main__":
    main()
