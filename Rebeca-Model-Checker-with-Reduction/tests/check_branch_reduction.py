"""Verify the journal audit with a real POR commit and no frontier repair."""
import os
from pathlib import Path
import subprocess
import sys
from check_fault_aware_journal import (ROOT, compile_run, lean_edges, multi_actor_case,
                                       multi_actor_proof)


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    jar = ROOT / "target/rmc-2.14.jar"
    src = ROOT / "tests/fixtures/JournalMultiActorArraySend.rebeca"
    data = multi_actor_case(jar, out)
    directory = out / "multi-online"
    result = compile_run(directory, ["-DPOR_DIAGNOSTICS", "-DARIA_JOURNAL_BRANCH_AUDIT",
                                     "-DEXPORT_STATE_SPACE"], suffix="-branches")
    log = (directory / "errors-branches.log").read_text().splitlines()
    if result["result"] != "audit completed" or log.count("FTTS_AUDIT COMPLETE") != 1:
        raise ValueError(result)
    # This fixture has no fields. Identify each visited state by its full
    # ordered queue, independent of changes to native discovery order.
    labels = {}
    queues = {}
    for line in log:
        if line.startswith("POR_READY_FRAME "):
            _, state, actor, slot, msg, sender, clock, deadline, payload = line.split()
            key = (actor, msg, sender, clock, deadline, payload)
            frame = (actor, slot, labels.setdefault(key, len(labels) + 1))
            queues.setdefault(state, []).append(frame)
    signatures = { (1, 2): 0, (3, 4, 2): 1, (1,): 2, (3, 4): 4, (4,): 5 }
    ids = {state: signatures[tuple(t[2] for t in queue)] for state, queue in queues.items()}
    if sorted(ids.values()) != data[6] or list(labels) != [
            ("1", "1", "1", "0", "2147483647", "-"),
            ("1", "2", "1", "0", "2147483647", "-"),
            ("0", "1", "1", "0", "2147483647", "0700000000000000"),
            ("0", "1", "1", "0", "2147483647", "0900000000000000")]:
        raise ValueError("Unexpected branch-audit frame table")
    edges, commits = [], []
    for line in log:
        if line.startswith("FTTS_AUDIT ATTEMPT "):
            _, _, state, actor, slot, index, more, kind, dst = line.split()
            if (index, more) != ("0", "0") or kind not in ("fault", "advance"):
                raise ValueError(line)
            dest = ids[dst] if kind == "advance" else dst
        elif line.startswith("POR_COMMIT "):
            _, state, name, slots, dst = line.split()
            if name != "source" or slots != "0,":
                raise ValueError(line)
            actor, slot, dest = "1", "0", ids[dst]
        else:
            continue
        label, = [a for owner, pos, a in queues[state] if (owner, pos) == (actor, slot)]
        edges.append((ids[state], label, dest))
        if line.startswith("POR_COMMIT "):
            commits.append((ids[state], [label], [dest]))
    if commits != [data[5]] or sorted(edges) != sorted(data[4] + [e for e in data[1] if e[0] in data[7]]):
        raise ValueError((commits, edges))
    subprocess.run(["javac", "--release", "17", "-cp", jar, "-d", out,
                    ROOT / "tests/HandlerAstAudit.java"], check=True)
    subprocess.run(["java", "-cp", os.pathsep.join(map(str, (out, jar))),
                    "HandlerAstAudit", src, out / "BranchMulti.json", "--journal-syntax"], check=True)
    (out / "BranchMulti.trace").write_bytes((directory / "errors-branches.log").read_bytes())
    state_cases = "".join(f'  | "{key}" => some (live {value})\n' for key, value in ids.items())
    slot_cases = "".join(f'  | "{key}", "{actor}", "{slot}" => some {label}\n'
                         for key, queue in queues.items() for actor, slot, label in queue)
    (out / "BranchMulti.lean").write_text("""import JournalNativeAttempts
import JournalJavaArraySend
import JournalFaultAwareAuditFixture
open AriaJournalFaultAwareAuditFixture AriaFaultAuditCertificate
open AriaFinitePor AriaOnlineCommitCertificate AriaTimedJournalProof
""" + multi_actor_proof(data, "BranchMulti.json") + f"""
def nativeBranches : List Edge := {lean_edges(edges)}
theorem noRepair : strictMulti multiEdges nativeBranches [] [multiOnlineCommit] =
    some nativeBranches := by native_decide
def noRepairFaults := AriaJournalJavaArraySend.strict_sound noRepair
theorem exactAttempts : AriaJournalJavaArraySend.branchAudit multiArrayExport [[0],[1,0]] 32
    multiStates multiReady multiEdges nativeBranches observe
    ({data[6]}.map live ++ [fault .assertion]) [multiOnlineCommit] = true := by native_decide
open AriaNativeAttempts
def nativeNames : Names where
  state := fun
{state_cases}  | _ => none
  action := fun s a k => match s,a,k with
{slot_cases}  | _,_,_ => none
  actor := fun a => if a == "source" then some "1" else none
  failure := fun t => if t == "assertion" then some (fault .assertion) else none
theorem fromLog : auditLog nativeNames (include_str "BranchMulti.trace") multiArrayExport
    [[0],[1,0]] 32 multiStates multiReady multiEdges observe
    ({data[6]}.map live ++ [fault .assertion]) [multiOnlineCommit] = some nativeBranches := by
  native_decide
def exactGuarantee := AriaJournalJavaArraySend.branchAudit_sound (log_exact.mp fromLog).2
""")
    print("Verified", len(edges), "online edges and", len(commits), "commit(s)")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
