#!/usr/bin/env python3
"""Check guarded private queue steps and fallback for extra incoming work."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import xml.etree.ElementTree as ET

from run_cycle_barriers import ROOT, compile_run, export_json, generate, prepare_full_control

PROOF = 'closed_single_frame_parameter_branch'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True)
    original = ROOT.parent / 'ARIA/benchmarks/GradientSync.rebeca'
    source = original.read_text()
    injected = '''reactiveclass External(5) {
    knownrebecs { TrainingAgent target; }
    External() { self.kick(); }
    msgsrv kick() { target.SyncGradient(0); }
}

main {
    External extra(Agent1):();'''
    variants = {
        'PrivateEpochCapacity4': source.replace('AggregationServer(3)', 'AggregationServer(4)'),
        'PrivateEpochDoubleSeed': source.replace('self.SyncGradient(0);',
            'self.SyncGradient(0);\n        self.SyncGradient(0);'),
        'PrivateEpochExternalSender': source.replace('main {', injected),
    }
    os.environ.update(ARIA_PRUNE='1', ARIA_EXPORT='1')

    def make(model):
        folder = output / model.stem
        folder.mkdir(exist_ok=True)
        export_json(model, model.stem)
        generate(model, model.stem, 'aria_json', folder / 'aria_json')
        return folder

    positive = {'GradientSync': 'queue overflow', 'PrivateEpochCapacity4': 'deadlock'}
    folders = {'GradientSync': make(original)}
    for name, text in variants.items():
        model = output / f'{name}.rebeca'
        model.write_text(text)
        folders[name] = make(model)

    for name in positive:
        folder = folders[name]
        prepare_full_control(folder / 'aria_json', folder / 'full')

    def check(job):
        name, mode = job
        directory = folders[name] / mode
        report = compile_run(directory, ['-fwrapv', '-DPOR_DIAGNOSTICS'])
        log = (directory / 'errors.log').read_text().splitlines()
        accepted = [line for line in log if line.startswith('POR_TRIAL ') and
                    'accepted=1' in line and f'proof={PROOF}' in line]
        if mode == 'aria_json' and not accepted:
            raise ValueError((name, 'Expected a certified parameter branch'))
        if report['result'] != positive[name]:
            raise ValueError((name, mode, report))
        trace = ET.parse(directory / 'report.xml').find('counter-example-trace')
        if name == 'GradientSync':
            edge = trace.find("transition[@destination='queue overflow']")
            sender = edge.find('messageserver').get('owner')
            state = trace.find(f"state[@id='{edge.get('source')}']")
            queue = state.findall("rebec[@name='Server']/queue/message")
            payload = state.findtext(f"rebec[@name='{sender}']/queue/message")
            if len(queue) != 3 or payload != 'SyncGradient(5)':
                raise ValueError((name, mode, 'Expected a fourth gradient submission'))
        else:
            count = trace.findall('state')[-1].findtext(
                "rebec[@name='Server']/statevariables/variable[@name='AggregationServer.AggregatedWeights']")
            if count != '4':
                raise ValueError((name, mode, 'Expected all four gradients to be recorded', count))
        print(name, mode, report, flush=True)
        return report['states']

    jobs = [(name, mode) for name in positive for mode in ('full', 'aria_json')]
    with ThreadPoolExecutor(max_workers=2) as pool:
        counts = dict(zip(jobs, pool.map(check, jobs)))
    for name in positive:
        if counts[name, 'aria_json'] >= counts[name, 'full']:
            raise ValueError((name, 'Expected fewer states with POR'))

    def certificate_actors(name):
        cpp = (folders[name] / 'aria_json/TimedModelChecker.cpp').read_text()
        initializer = (folders[name] / 'aria_json/AbstractTimedRebecaAnalyzer.cpp').read_text()
        actors = re.findall(r'new \w+Actor\(maxRebecID\+\+, "([^"]+)"', initializer)
        table = re.search(r'privateBranches\[\]\[3\] = \{(.*?)\};', cpp, re.S)
        rows = [] if table is None else re.findall(r'\{(\d+),\s*\d+,\s*-?\d+\}', table.group(1))
        return {actors[int(row)] for row in rows}

    if certificate_actors('PrivateEpochDoubleSeed'):
        raise ValueError('Two frames in the region must disable the certificate')
    if certificate_actors('PrivateEpochExternalSender') != {'Agent2', 'Agent3', 'Agent4'}:
        raise ValueError('An external frame must disable the certificate for Agent1 only')
    print('Both negative certificate controls passed', flush=True)


if __name__ == '__main__':
    main()
