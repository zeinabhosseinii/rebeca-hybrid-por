#!/usr/bin/env python3
"""Check that native first-error reporting can cut off a selected frame's siblings."""

import argparse
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from check_scalar_cpp_translation import ast_term, verify, write_certificate
from compare_handler_replay import extract_ast
from run_cycle_barriers import compile_run
from validate_local_svi_gate import ROOT, prepare_case


def generate_case(directory, jar, choices, certificate_module):
    source = (ROOT / "tests/fixtures/ExpansionCoverage.rebeca").read_text()
    old = "value = payload + ?(0, 1);"
    if source.count(old) != 1:
        raise ValueError("Unexpected handler fixture")
    body = f"""if (?({choices})) {{
            assertion(payload == 0);
        }} else {{
            value = payload;
        }}"""
    journal, full = prepare_case(directory, source.replace(old, body), jar)
    source_path = directory / "ConditionalLocalSvi.rebeca"
    handler = extract_ast(directory, source_path, jar)
    ast = json.loads((directory / "handler-ast.json").read_text())
    emitted = {generated.name: verify(generated, "Worker", "choose", ast)
               for generated in (full, journal)}
    write_certificate(directory / "ScalarTranslationExecution.lean", certificate_module, ast, "Worker", "choose", emitted,
                      rebeca=source_path)
    return journal, full, handler


def check_run(directory, expected):
    path = directory / "WorkerActor.cpp"
    source = path.read_text()
    declare = "bool nonDetUsed0 = false;"
    carry = "if (nonDetUsed0) {"
    if source.count(declare) != 1 or source.count(carry) != 1:
        raise ValueError("Expected one generated choice site")
    source = source.replace(
        declare, declare + '\nstd::cerr << "SCALAR_CURSOR " << nonDetIndex0 << std::endl;')
    source = source.replace(carry, 'std::cerr << "SCALAR_NORMAL " << _ref_value << std::endl;\n' + carry)
    path.write_text("#include <iostream>\n" + source)
    result = compile_run(directory)
    lines = (directory / "errors.log").read_text().splitlines()
    cursors = [int(line.split()[1]) for line in lines if line.startswith("SCALAR_CURSOR ")]
    values = [int(line.split()[1]) for line in lines if line.startswith("SCALAR_NORMAL ")]
    expected_cursors, expected_values = expected
    if (result["result"] != "assertion failed" or
            cursors != expected_cursors or values != expected_values):
        raise ValueError((directory, result, cursors, values, expected))
    return result, cursors, values


def write_witness(path, module, bodies):
    fault_first, success_first = map(ast_term, bodies)
    path.write_text(f"""import {module}

open AriaUntimedReplay AriaScalarAst AriaScalarNative

def faultFirst : Body := {fault_first}
def successFirst : Body := {success_first}

inductive Observation where
  | normal (value : Int)
  | assertion
  | rejected

def observations (body : Body) (stop : Bool) : List Observation :=
  let all := replay (compileBody (fun _ => 7) body (fun _ => 0))
  (if stop then untilStop all else all).map fun
    | .normal fields => .normal (fields 0)
    | .assertion => .assertion
    | .rejected => .rejected

theorem first_error_witness :
    observations faultFirst false = [.assertion, .normal 7] ∧
    observations faultFirst true = [.assertion] ∧
    observations successFirst false = [.normal 7, .assertion] ∧
    observations successFirst true = [.normal 7, .assertion] := by
  simp [observations, faultFirst, successFirst, compileBody, compileExpr,
    compileExpr.binaryTree, Tree.bind, replay, AriaUntimedNative.cursorPositions,
    AriaScalarAst.checkedInt, assignTo, assertValue, continueWith, untilStop]

#print axioms first_error_witness
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    parser.add_argument("--module", choices=("ScalarNativeRefinement", "AriaProofs.ScalarNativeRefinement"),
                        default="ScalarNativeRefinement")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    os.environ.update(ARIA_PRUNE="1", ARIA_EXPORT="1")
    jar = args.rmc_jar.resolve()
    certificate_module = args.module.replace("ScalarNativeRefinement", "ScalarCppText")
    with ThreadPoolExecutor(max_workers=2) as pool:
        cases = [(pool.submit(generate_case, output / name, jar, choices, certificate_module), expected)
                 for name, choices, expected in (("fault-first", "true, false", ([0], [])),
                                                 ("success-first", "false, true", ([0, 1], [7])))]
        cases = [(future.result(), expected) for future, expected in cases]
    with ThreadPoolExecutor(max_workers=4) as pool:
        runs = [(directory, pool.submit(check_run, directory, expected))
                for (journal, full, _), expected in cases for directory in (journal, full)]
        for directory, future in runs:
            print(directory.parent.name, directory.name, future.result())
    write_witness(output / "ScalarFirstErrorExecution.lean", args.module, [body for (_, _, body), _ in cases])


if __name__ == "__main__":
    main()
