#!/usr/bin/env python3
"""Check that private queues reduce without hiding overflow at the shared server."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import xml.etree.ElementTree as ET

from run_cycle_barriers import ROOT, compile_run, export_json, generate, prepare_full_control


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True)
    model = ROOT.parent / 'ARIA/benchmarks/GradientSync.rebeca'
    os.environ.update(ARIA_PRUNE='1', ARIA_EXPORT='1')
    export_json(model, model.stem)
    generate(model, model.stem, 'aria_json', output / 'aria_json')
    prepare_full_control(output / 'aria_json', output / 'full')

    def check(mode):
        directory = output / mode
        result = compile_run(directory, ['-fwrapv', '-DPOR_DIAGNOSTICS'])
        trace = ET.parse(directory / 'report.xml').find('counter-example-trace')
        if result['result'] != 'queue overflow' or trace is None:
            raise ValueError((mode, 'Expected queue overflow with a trace', result))
        edge = trace.find("transition[@destination='queue overflow']")
        action = None if edge is None else edge.find('messageserver')
        if action is None or action.get('title') != 'SYNCGRADIENT':
            raise ValueError((mode, 'Expected the final gradient submission to overflow'))
        source = trace.find(f"state[@id='{edge.get('source')}']")
        server = source.findall("rebec[@name='Server']/queue/message")
        sender = source.findall(f"rebec[@name='{action.get('owner')}']/queue/message")
        if [msg.text for msg in server] != ['SubmitGradient()'] * 3 or [
            msg.text for msg in sender
        ] != ['SyncGradient(5)']:
            raise ValueError((mode, 'Expected a fourth submission to the full server queue'))
        print(mode, result, flush=True)
        return result

    with ThreadPoolExecutor(max_workers=2) as pool:
        full, reduced = pool.map(check, ('full', 'aria_json'))
    if reduced['states'] >= full['states']:
        raise ValueError('Expected fewer states before the overflow with POR enabled')


if __name__ == '__main__':
    main()
