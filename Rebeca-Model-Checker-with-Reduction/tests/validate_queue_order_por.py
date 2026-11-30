#!/usr/bin/env python3
"""Check that POR preserves conflicting enqueue and dequeue orders in case1."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path

from audit_hub_alternatives import export
from audit_online_por import run as audit_online
from run_cycle_barriers import ROOT, compile_run, export_json, generate, prepare_full_control


def check_orders(directory, *, full):
    states, _, edges = export(directory)
    write = ('worker2', 'WRITEVALUE')
    store = ('cell', 'STORE')

    def cell_state(state):
        cell = states[state].find("rebec[@name='cell']")
        return (
            cell.findtext("statevariables/variable[@name='Cell.value']"),
            tuple(message.text for message in cell.findall('queue/message')
                  if message.text.startswith('store(')),
        )

    def follow(source, first, second):
        return {cell_state(end) for mid in edges[source].get(first, ())
                for end in edges[mid].get(second, ())}

    if full:
        witnesses = [source for source, actions in edges.items()
                     if cell_state(source) == ('0', ('store(1)',))
                     and write in actions and store in actions]
        if not witnesses:
            raise ValueError(f'{directory}: missing state with competing WRITEVALUE and STORE')
        for source in witnesses:
            write_first = follow(source, write, store)
            store_first = follow(source, store, write)
            if write_first != {('1', ('store(2)',)), ('2', ('store(1)',))}:
                raise ValueError((directory, source, 'WRITEVALUE then STORE', write_first))
            if store_first != {('1', ('store(2)',))}:
                raise ValueError((directory, source, 'STORE then WRITEVALUE', store_first))
    finals = {cell_state(source)[0] for source, actions in edges.items()
              if set(actions) == {('cell', 'KEEPALIVE')} and not cell_state(source)[1]}
    if finals != {'1', '2'}:
        raise ValueError((directory, 'Expected both final Cell.value outcomes', finals))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True)
    source = (ROOT.parent / 'ARIA/benchmarks/case1.rebeca').read_text()
    os.environ.update(ARIA_PRUNE='1', ARIA_EXPORT='1')
    for name, model_text in (
        ('original', source),
        ('wide', source.replace('Worker(3)', 'Worker(5)').replace('Starter(4)', 'Starter(5)')),
    ):
        case = output / name
        case.mkdir()
        model = case / f'Case1QueueOrder_{name}.rebeca'
        model.write_text(model_text)
        export_json(model, model.stem)
        modes = ('aria_ast', 'aria_json')
        for mode in modes:
            generate(model, model.stem, mode, case / mode)
        prepare_full_control(case / 'aria_ast', case / 'full')

        def check(mode):
            directory = case / mode
            flags = ['-DEXPORT_STATE_SPACE']
            if mode != 'full':
                flags.append('-DPOR_DIAGNOSTICS')
            result = compile_run(directory, flags)
            check_orders(directory, full=mode == 'full')
            print(name, mode, result, flush=True)

        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(check, ('full', *modes)))
        for mode in modes:
            audit_online(case / 'full', case / mode, model, case / f'{mode}.json')


if __name__ == '__main__':
    main()
