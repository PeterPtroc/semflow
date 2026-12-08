#!/usr/bin/env python3
"""Time legal zero-delay workloads and independently replay every CSV."""

import argparse
import math
import statistics
import sys
import tempfile
import time
from pathlib import Path

from stress import ROOT, execute
from validate import Case, Invalid, Task, replay, require


WORKLOADS = ((2, 1), (8, 1), (32, 1), (8, 4), (2, 8), (32, 8))
TASKS = 100


def measure(binary, case, source, output):
    output.unlink(missing_ok=True)
    start = time.perf_counter_ns()
    status, stdout, stderr = execute(binary, source, output, timeout=5)
    elapsed = (time.perf_counter_ns() - start) / 1e6
    require(status == 0 and not stdout and not stderr,
            f'{binary}: status {status}, stderr={stderr.decode(errors="replace").strip()}')
    report = replay(case, output)
    require(report.events == 5 * TASKS + sum(case.counts[2:]) + sum(case.counts),
            'incorrect event count')
    return elapsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, default=ROOT / 'shared_buffer')
    parser.add_argument('--baseline', type=Path)
    parser.add_argument('--runs', type=int, default=60)
    args = parser.parse_args()
    if args.runs < 30:
        parser.error('--runs must be at least 30')

    binaries = {'current': args.binary.resolve()}
    if args.baseline is not None:
        binaries['baseline'] = args.baseline.resolve()
    labels = tuple(binaries)
    print(f'# {args.runs} measured runs and 3 warm-ups per workload and binary')
    print('K  children  binary     median_ms   p95_ms    tasks/s  speedup', flush=True)
    with tempfile.TemporaryDirectory(prefix='dualflow-bench-') as tmp:
        source, output = (Path(tmp) / name for name in ('input.txt', 'output.csv'))
        for capacity, group_size in WORKLOADS:
            case = Case(capacity, (group_size,) * 4,
                        tuple(Task(str(301 - 3 * i), 'AB'[i % 2], i // 2 % group_size + 1,
                                   (i * 13) % 31 - 15) for i in range(TASKS)))
            source.write_text(case.text(), encoding='ascii')
            samples = {label: [] for label in labels}
            try:
                for i in range(-3, args.runs):
                    for label in (labels if i % 2 == 0 else labels[::-1]):
                        elapsed = measure(binaries[label], case, source, output)
                        if i >= 0:
                            samples[label].append(elapsed)
            except (Invalid, OSError, UnicodeError) as error:
                print(f'FAIL K={capacity}, children={4 * group_size}: {error}', file=sys.stderr)
                return 1
            baseline = statistics.median(samples['baseline']) if args.baseline else None
            for label, times in reversed(samples.items()):
                median = statistics.median(times)
                p95 = sorted(times)[math.ceil(.95 * len(times)) - 1]
                speedup = '—' if baseline is None else f'{baseline / median:.2f}x'
                print(f'{capacity:<3}{4 * group_size:<10}{label:<11}{median:9.3f}{p95:9.3f}'
                      f'{1000 * TASKS / median:11.0f}  {speedup}', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
