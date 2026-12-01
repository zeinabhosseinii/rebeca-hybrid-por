#!/usr/bin/env python3
"""Check runtime COND decisions against a finite unprioritized graph."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path

from audit_online_por import run as audit_online
from run_cycle_barriers import ROOT, compile_run, export_json, generate, prepare_full_control


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True)
    fixture = ROOT / 'tests/fixtures/DynamicCondProbe.rebeca'
    os.environ.update(ARIA_PRUNE='1', ARIA_EXPORT='1')

    export_json(fixture, fixture.stem)
    generate(fixture, fixture.stem, 'aria_json', output / 'cond')
    prepare_full_control(output / 'cond', output / 'full')

    def check(mode):
        flags = ['-DEXPORT_STATE_SPACE', '-fwrapv']
        if mode == 'cond':
            flags.append('-DPOR_DIAGNOSTICS')
        report = compile_run(output / mode, flags)
        if report['result'] != 'satisfied':
            raise ValueError((mode, report))
        print(mode, report, flush=True)
        return report

    with ThreadPoolExecutor(max_workers=2) as pool:
        full, reduced = pool.map(check, ('full', 'cond'))
    if reduced['states'] >= full['states']:
        raise ValueError('Expected fewer states with COND enabled')

    truth = {}
    selected = set()
    for line in (output / 'cond/errors.log').read_text().splitlines():
        tokens = line.split()
        if not tokens:
            continue
        event, *tokens = tokens
        if event not in ('POR_COND_GUARD', 'POR_TRIAL'):
            continue
        row = dict(token.split('=', 1) for token in tokens)
        key = row['state'], row['actor']
        if event == 'POR_COND_GUARD':
            truth[key] = row['truth']
        elif row['accepted'] == '1' and row['proof'] == 'cond_inactive_closed_region':
            selected.add(key)
    if set(truth.values()) != {'true', 'false'} or not selected:
        raise ValueError('Expected enabled and disabled guards and an accepted COND candidate')
    if any(truth.get(key) != 'false' for key in selected):
        raise ValueError('An accepted COND candidate did not have a false guard')
    audit_online(output / 'full', output / 'cond', fixture, output / 'audit.json')

    source = fixture.read_text()
    negatives = {
        'DynamicCondTwoFrames': source.replace('self.check(initial);',
            'self.check(initial); self.check(0);'),
        'DynamicCondEffectOutsideGuard': source.replace(
            'if (requested > 0) { sink.accept(); self.again(); }',
            'sink.accept();\n        if (requested > 0) { sink.accept(); self.again(); }'),
    }
    for name, text in negatives.items():
        model = output / f'{name}.rebeca'
        model.write_text(text)
        export_json(model, name)
        folder = output / name
        generate(model, name, 'aria_json', folder)
        if 'condGuards' in (folder / 'TimedModelChecker.cpp').read_text():
            raise ValueError((name, 'Unexpected runtime COND certificate'))
    print('Both negative certificate controls passed', flush=True)


if __name__ == '__main__':
    main()
