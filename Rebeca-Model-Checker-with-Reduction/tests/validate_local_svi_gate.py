#!/usr/bin/env python3
"""Exercise the native isolated SVI gate and the unchecked-arithmetic fallback."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET

from run_cycle_barriers import ROOT, compile_run, prepare_full_control


def run_tool(command, directory, log_name):
    with (directory / log_name).open("w") as log:
        subprocess.run(
            command, cwd=directory, stdout=log, stderr=subprocess.STDOUT,
            check=True, timeout=60,
        )


def prepare_case(case, program, rmc, *, journal_fragment=False):
    case.mkdir()
    model = case / "ConditionalLocalSvi.rebeca"
    model.write_text(program)
    erdg = ROOT.parent / "ARIA/target/erdg-tool-0.1.0.jar"
    run_tool(["java", "-jar", erdg, "file", model], case, "export.log")
    dependency, = case.rglob("*_conditional.json")
    journal = case / "journal"
    journal.mkdir()
    run_tool([
        "java", "-jar", rmc, "-s", model, "-e", "TIMED_REBECA", "-v", "2.3",
        "-o", journal, "--aria", "--aria-json", dependency,
        *(["--journal-fragment"] if journal_fragment else []),
    ], case, "generate.log")
    full = case / "full"
    prepare_full_control(journal, full)
    return journal, full


def instrument_svi_restore(journal):
    template = journal / "TimedModelChecker.cpp"
    source = template.read_text()
    start = "                    do {\n                        changeOrder(r, alternativesCounter);"
    restore = (
        "                        nonDetTrans = executeRebec(r);\n"
        "                        unmarshalRebecs(current.state->rebsIndex, "
        "current.state->shiftTimes[current.stateActiveBundleNumber].shift);"
    )
    if source.count(start) != 1 or source.count(restore) != 1:
        raise ValueError("Expected one generated trial and restore path")
    source = '#include <sstream>\n#include <stdexcept>\n' + source
    source = source.replace(start, """                    const bool auditSviRestore =
                        std::string(candidate.proof) == "cond_inactive_local_svi";
                    const auto captureLocalState = [&]() {
                        std::ostringstream state;
                        for (int i = 0; i < REBEC_COUNT; ++i)
                            rebecs[i]->exportStateInXML(state, "");
                        return state.str();
                    };
                    do {
                        const std::string saved = auditSviRestore ? captureLocalState() : "";
                        changeOrder(r, alternativesCounter);""")
    source = source.replace(restore, restore + """
                        if (auditSviRestore) {
                            if (captureLocalState() != saved)
                                throw std::logic_error("SVI trial failed to restore the saved state");
                            std::cerr << "SVI_RESTORE_OK" << std::endl;
                        }""")
    template.write_text(source)


def svi_choices(log):
    guard = {}
    selected = []
    slots = {}
    for line in log.read_text().splitlines():
        if line.startswith("POR_COND_SVI "):
            row = dict(field.split("=", 1) for field in line.split()[1:])
            guard[row["state"], row["actor"]] = row["argument"], row["truth"]
        elif line.startswith("POR_ALTERNATIVE "):
            row = dict(field.split("=", 1) for field in line.split()[1:])
            if row["phase"] == "trial":
                slots[row["state"], row["actor"]] = int(row["alternative"])
        elif line.startswith("POR_TRIAL ") and "proof=cond_inactive_local_svi" in line:
            row = dict(field.split("=", 1) for field in line.split()[1:])
            if row["accepted"] == "1":
                key = row["state"], row["actor"]
                selected.append((row["state"], *guard[key], slots[key]))
    return selected


def scalar_expression_variant(source):
    fields = ("int x;", "int x; byte small; short wide; int boundary;\n"
              "        boolean first; boolean second; boolean third; boolean fourth; boolean fifth;\n"
              "        boolean sixth; boolean seventh; boolean eighth; boolean ninth;")
    seed = ("x = 0;", """x = 0;
        small = 127;
        wide = 32767;
        boundary = -2147483647 - 1;
        first = true; second = false; third = true; fourth = false;
        fifth = true; sixth = false; seventh = true; eighth = false; ninth = true;""")
    body = ("x = y;", """if (first && !second && (small < wide) && (boundary < wide) && ninth) {
                x = y;
            } else {
                x = boundary;
            }""")
    result = source
    for old, new in (fields, seed, body):
        if result.count(old) != 1:
            raise ValueError(f"Expected single replacement for {old!r}")
        result = result.replace(old, new)
    return result


def check_scalar_values(graph):
    expected = {"small": "127", "wide": "32767", "boundary": "-2147483648"}
    expected.update(dict(zip(
        ("first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth", "ninth"),
        ("true", "false") * 4 + ("true",),
    )))
    states = ET.parse(graph).getroot().findall("state")
    saw_active_result = False
    for state in states:
        fields = {v.attrib["name"].split(".")[-1]: v.text for v in state.findall(".//variable")}
        if any(fields.get(key) != value for key, value in expected.items()):
            raise ValueError(("scalar data changed across state storage", state.attrib, fields))
        if fields.get("x") == expected["boundary"]:
            raise ValueError(("active handler took the wrong scalar branch", state.attrib))
        saw_active_result |= fields.get("x") == "7"
    if not saw_active_result:
        raise ValueError("The active scalar handler's result was not observed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    os.environ.update(ARIA_PRUNE="1", ARIA_EXPORT="1")
    source = (ROOT / "tests/fixtures/ConditionalLocalSvi.rebeca").read_text()
    variants = {
        "certified": source,
        "scalar_expressions": scalar_expression_variant(source),
        # Here the first queued copy is active and only the later one
        # can be selected. This exercises the promoted payload.
        "late_inactive": source.replace("requested > 0", "requested < 1"),
        # No overflow is needed for this control. The scanner must reject
        # an operation whose result is unchecked for arbitrary input.
        "unchecked_arithmetic": source.replace("x = 3;", "x = x + 1;"),
    }
    if any(variants[name] == source for name in ("unchecked_arithmetic", "late_inactive")):
        raise ValueError("A control did not modify the fixture")
    flags = ["-DEXPORT_STATE_SPACE", "-DPOR_DIAGNOSTICS"]
    for name, program in variants.items():
        journal, full = prepare_case(output / name, program, args.rmc_jar.resolve())
        instrument_svi_restore(journal)
        with ThreadPoolExecutor(max_workers=2) as pool:
            reduced, complete = pool.map(lambda path: compile_run(path, flags), (journal, full))
        if name == "scalar_expressions":
            for run in (journal, full):
                check_scalar_values(run / "statespace.xml")
        log = journal / "errors.log"
        choices = svi_choices(log)
        restores = log.read_text().splitlines().count("SVI_RESTORE_OK")
        if restores < len(choices):
            raise ValueError(("restore checks missing", choices, restores))
        if reduced["result"] != "deadlock" or complete["result"] != "deadlock":
            raise ValueError((name, reduced, complete))
        initial_choices = [(arg, slot) for state, arg, _, slot in choices if state == "1"]
        if name in {"certified", "scalar_expressions"} and ("0", 0) not in initial_choices:
            raise ValueError(("inactive head was not exercised", choices))
        if name == "late_inactive" and ("1", 1) not in initial_choices:
            raise ValueError(("inactive frame after the head was not exercised", choices))
        inactive_arg = "1" if name == "late_inactive" else "0"
        if any((arg, truth) != (inactive_arg, "false") for _, arg, truth, _ in choices):
            raise ValueError(("active frame admitted", choices))
        if name == "unchecked_arithmetic" and initial_choices:
            raise ValueError(("queue with unchecked arithmetic admitted", choices))
        print(name, "journal", reduced, "full", complete, "SVI choices", choices, "restores", restores)


if __name__ == "__main__":
    main()
