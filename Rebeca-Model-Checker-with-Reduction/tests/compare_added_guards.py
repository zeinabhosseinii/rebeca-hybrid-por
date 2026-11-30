#!/usr/bin/env python3
"""Compare guarded benchmark variants, including a selective-send model."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import xml.etree.ElementTree as ET

from audit_hub_alternatives import export
from audit_online_por import run as audit_online
from run_cycle_barriers import ROOT, compile_run, export_json, generate, prepare_full_control

ARIA = ROOT.parent / 'ARIA'


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f'Expected exactly one occurrence of {old!r}')
    return source.replace(old, new)


def full_graph(directory):
    _, signatures, edges = export(directory)
    normalized_edges = {
        (signatures[source], action, signatures[target])
        for source, row in edges.items()
        for action, targets in row.items()
        for target in targets
    }
    return set(signatures.values()), normalized_edges


def compare(model, case, expect_assertion=False):
    key = model.stem
    os.environ.update(ARIA_PRUNE='1', ARIA_EXPORT='1', ARIA_DEBUG='1')
    export_json(model, key)
    metadata_path = ARIA / 'output' / f'{key}_pruned' / f'{key}_conditional.json'
    metadata = json.loads(metadata_path.read_text())
    os.environ.update(ARIA_PRUNE='0', ARIA_EXPORT='0', ARIA_DEBUG='0')
    export_json(model, key)
    static_model = ARIA / 'output' / key / f'{key}_annotated.rebeca'

    generate(model, key, 'aria_ast', case / 'aria_ast')
    generate(model, key, 'aria_json', case / 'aria_json')
    generate(static_model, key, 'baseline', case / 'static_legacy')
    prepare_full_control(case / 'aria_ast', case / 'full')

    def check(mode):
        flags = ['-fwrapv'] if expect_assertion else ['-DEXPORT_STATE_SPACE']
        if mode in ('aria_ast', 'aria_json'):
            flags.append('-DPOR_DIAGNOSTICS')
        result = compile_run(case / mode, flags)
        if expect_assertion:
            report = ET.parse(case / mode / 'report.xml')
            if result['result'] != 'assertion failed' or not report.findall('counter-example-trace/state'):
                raise ValueError((key, mode, 'Expected assertion failure with a trace', result))
        elif result['result'] != 'satisfied':
            raise ValueError((key, mode, result))
        return result

    modes = ('full', 'static_legacy', 'aria_ast', 'aria_json')
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = dict(zip(modes, pool.map(check, modes)))
    actions = {a['id']: (a['instance'], a['messageServer']) for a in metadata['actions']}
    conditional = [(actions[p['left']], actions[p['right']])
                   for p in metadata['actionDependencies'] if p['class'] == 'COND']
    print(key, results, 'COND pairs:', conditional, flush=True)
    return metadata, conditional


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True)
    case1 = ARIA / 'benchmarks/case1.rebeca'
    pipeline = ARIA / 'benchmarks/RequestPipeline.rebeca'
    case1_text = case1.read_text()
    variants = {
        'Case1CondGuard': replace_once(case1_text, 'value = newValue;',
            'if (value != newValue) {\n\t\t\tvalue = newValue;\n\t\t}'),
        'Case1NeverGuard': replace_once(case1_text, 'cell.store(id);',
            'cell.store(id);\n\t\tif (id == 0) {\n\t\t\tcell.store(0);\n\t\t}'),
        'Case1SelectiveSend': replace_once(case1_text, 'cell.store(id);',
            'if (id == 1) {\n\t\t\tcell.store(id);\n\t\t}'),
        'RequestPipelineCondGuard': replace_once(pipeline.read_text(), 'State = State * 2;',
            'if (State == 1) {\n            State = 2;\n        } else {\n            State = State * 2;\n        }'),
    }

    def run(name, source, expect_assertion=False):
        case = output / name
        case.mkdir()
        model = case / f'{name}.rebeca'
        model.write_text(source)
        return compare(model, case, expect_assertion)

    run('Case1GuardControl', case1_text)
    reference = full_graph(output / 'Case1GuardControl/full')
    for name in ('Case1CondGuard', 'Case1NeverGuard'):
        metadata, conditional = run(name, variants[name])
        if full_graph(output / name / 'full') != reference:
            raise ValueError(f'{name}: guard changed the full graph')
        if name == 'Case1CondGuard':
            pair = {('worker1', 'writeValue'), ('worker2', 'writeValue')}
            if not any(set(candidate) == pair for candidate in conditional):
                raise ValueError(f'{name}: missing expected COND pair')
        else:
            workers = [i for i in metadata['instances'] if i['name'] in ('worker1', 'worker2')]
            if len(workers) != 2 or any(
                sum(a['kind'] == 'SEND' for a in i['messageServers']['writeValue']['accesses']) != 1
                for i in workers
            ):
                raise ValueError(f'{name}: expected the NEVER send to be absent from JSON')
    # This variant changes the model: worker2 never sends. Use its own full graph.
    name = 'Case1SelectiveSend'
    run(name, variants[name])
    case = output / name
    audit_online(case / 'full', case / 'aria_json', case / f'{name}.rebeca',
                 case / 'aria_json-audit.json')

    run('RequestPipelineGuardControl', pipeline.read_text(), expect_assertion=True)
    run('RequestPipelineCondGuard', variants['RequestPipelineCondGuard'], expect_assertion=True)


if __name__ == '__main__':
    main()
