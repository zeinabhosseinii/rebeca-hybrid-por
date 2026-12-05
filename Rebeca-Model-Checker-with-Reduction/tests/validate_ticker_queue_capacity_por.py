#!/usr/bin/env python3
"""Validate per-actor finite queue bounds against TickerService2 and full search."""
import argparse
import os
from pathlib import Path

from run_cycle_barriers import ROOT, compile_run, export_json, generate, prepare_full_control


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    model = ROOT.parent / 'ARIA/benchmarks/TickerService2.rebeca'
    os.environ.update(ARIA_PRUNE='1', ARIA_EXPORT='1')
    export_json(model, 'TickerService2')

    for mode in ('aria_ast', 'aria_json'):
        generate(model, 'TickerService2', mode, output / mode)
    prepare_full_control(output / 'aria_ast', output / 'full')

    results = {
        mode: compile_run(output / mode, ['-DPOR_DIAGNOSTICS', '-DEXPORT_STATE_SPACE'])
        for mode in ('full', 'aria_ast', 'aria_json')
    }
    if results['full']['result'] != 'deadlock':
        raise ValueError(('Expected full search to find the model deadlock', results['full']))
    for mode in ('aria_ast', 'aria_json'):
        if results[mode]['result'] != results['full']['result']:
            raise ValueError((mode, 'Reduced search changed the reported result', results[mode]))
        if results[mode]['states'] >= results['full']['states']:
            raise ValueError((mode, 'Expected the certified finite queue bound to enable reduction', results[mode]))
    if results['aria_ast'] != results['aria_json']:
        raise ValueError(('AST and JSON dependency paths diverged', results))
    print(results, flush=True)


if __name__ == '__main__':
    main()
