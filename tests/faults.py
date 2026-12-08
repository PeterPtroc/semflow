#!/usr/bin/env python3
"""Check retry and fail-fast cleanup paths via a separate test-only build."""

import argparse
import csv
import os
import re
import sys
import tempfile
from pathlib import Path

from stress import execute, failure
from validate import Invalid, read_case, replay, require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='dualflow-fault-') as tmp:
        source, output = Path(tmp) / 'input.txt', Path(tmp) / 'output.csv'
        source.write_text('CONFIG 2 1 1 2 1\nDELAY CA1 5 1\nTASK 7 A 1 4\nTASK 99 A 1 -4\n', encoding='ascii')
        for mode, count, message in (('retry', 5, ''), ('fork', 2, 'fork:'),
                                     ('locked_child', 5, 'status -9'), ('close_publish', 5, 'publish closure:')):
            output.unlink(missing_ok=True)
            env = dict(os.environ, DUALFLOW_TEST_FAULT=mode)
            code, stdout, stderr = execute(args.binary.resolve(), source, output, 5, env)
            try:
                match = re.search(rb'^test semid ([0-9]+)$', stderr, re.MULTILINE)
                require(match is not None, 'IPC test hook did not run')
                active = Path('/proc/sysvipc/sem').read_text().splitlines()[1:]
                require(all(s.split()[1] != match[1].decode() for s in active), 'semaphore set leaked')
                require(not stdout and code is not None, 'unexpected stdout or timeout')
                reaped = re.findall(rb'^test reap ([0-9]+) (-?[0-9]+)$', stderr, re.MULTILINE)
                require(len(reaped) == len(dict(reaped)) == count,
                        f'expected {count} distinct waitpid returns, saw {reaped}')
                if mode == 'retry':
                    require(code == 0, 'interrupted syscall did not retry')
                    replay(read_case(source), output)
                else:
                    require(code > 0 and message.encode() in stderr, f'expected controlled failure, exit={code}')
            except (Invalid, OSError, csv.Error, UnicodeError) as error:
                saved = failure(Path('failures').resolve(), mode, source, output, stderr, None, None, error)
                print(f'FAIL {mode}: {error}. Reproducer: {saved}', file=sys.stderr)
                return 1
            print(f'PASS {mode}: reaped={len(reaped)}, removed={match[1].decode()}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
