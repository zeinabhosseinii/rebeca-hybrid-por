#!/usr/bin/env python3
"""Keep the RequestPipeline assertion visible in a reduced FTTS search."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import xml.etree.ElementTree as ET

from run_cycle_barriers import ROOT, compile_run, export_json, generate, prepare_full_control


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    out = parser.parse_args().output.resolve()
    out.mkdir(parents=True)
    model = ROOT.parent / 'ARIA/benchmarks/RequestPipeline.rebeca'
    os.environ.update(ARIA_PRUNE='1', ARIA_EXPORT='1')
    export_json(model, model.stem)
    modes = ('aria_ast', 'aria_json')
    for mode in modes:
        generate(model, model.stem, mode, out / mode)
    prepare_full_control(out / 'aria_ast', out / 'full')

    def check(mode):
        folder = out / mode
        # The model exercises signed integer wraparound on the path to the assertion.
        result = compile_run(folder, ['-fwrapv'])
        trace = ET.parse(folder / 'report.xml').getroot()
        if result['result'] != 'assertion failed' or not trace.findall('counter-example-trace/state'):
            raise ValueError((mode, 'Expected an assertion failure with a trace', result))
        print(mode, result, flush=True)
        return result

    with ThreadPoolExecutor(max_workers=2) as pool:
        full, *reduced = pool.map(check, ('full', *modes))
    if any(run['states'] >= full['states'] for run in reduced):
        raise ValueError('Expected fewer states before the assertion with POR enabled')


if __name__ == '__main__':
    main()
