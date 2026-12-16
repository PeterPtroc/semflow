#!/usr/bin/env python3
"""Run each finite TLA+ scenario, keeping the complete TLC logs."""

import argparse
import re
import subprocess
import sys
from pathlib import Path
from time import perf_counter


ROOT = Path(__file__).resolve().parents[2]
MODELS = ROOT / 'verification' / 'models'
CONFIGS = ('DualFlow.cfg', 'K3Multi.cfg', 'OnlyA.cfg', 'OnlyB.cfg', 'Zero.cfg')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jar', type=Path, required=True)
    parser.add_argument('--java', default='java')
    parser.add_argument('--workers', type=int, default=2)
    parser.add_argument('--config', choices=CONFIGS, action='append')
    args = parser.parse_args()
    if not args.jar.is_file():
        parser.error(f'TLC jar missing: {args.jar}. Set TLA_JAR=/path/to/tla2tools.jar.')
    if args.workers < 1:
        parser.error('workers must be positive')
    output = ROOT / 'build' / 'tlc'
    output.mkdir(parents=True, exist_ok=True)
    for config in args.config or CONFIGS:
        name = Path(config).stem
        log = output / (name + '.log')
        begin = perf_counter()
        print(f'TLC checking {name}', flush=True)
        command = [args.java, '-XX:+UseParallelGC', '-cp', str(args.jar.resolve()), 'tlc2.TLC',
                   '-workers', str(args.workers), '-metadir', str(output / name),
                   '-config', config, 'DualFlow']
        try:
            with log.open('wb') as sink:
                status = subprocess.run(command, cwd=MODELS, stdout=sink, stderr=subprocess.STDOUT).returncode
        except OSError as error:
            print(f'Could not start TLC: {error}', file=sys.stderr)
            return 1
        text = log.read_text(encoding='utf-8', errors='replace')
        counts = re.findall(r'([\d,]+) states generated, ([\d,]+) distinct states found, '
                            r'([\d,]+) states left on queue', text)
        if status != 0 or 'No error has been found' not in text or not counts or counts[-1][2] != '0':
            print(text, file=sys.stderr)
            print(f'FAIL {name}: exit={status}, log={log}', file=sys.stderr)
            return 1
        depth = re.search(r'depth of the complete state graph search is (\d+)', text)
        print(f'PASS {name}: generated={counts[-1][0]}, distinct={counts[-1][1]}, '
              f'depth={depth[1] if depth else "?"}, elapsed={perf_counter() - begin:.2f}s', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
