#!/usr/bin/env python3
"""Run boundary cases, reproducible random schedules and metamorphic cases on Linux."""

import argparse
import csv
import os
import random
import shutil
import signal
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

from validate import Case, Invalid, Task, read_case, replay, require


ROOT = Path(__file__).resolve().parents[1]


def deadline(case):
    delays = {actor: (start, work) for actor, start, work in case.delays}
    tasks = Counter(t.actor for t in case.tasks)
    deliberate_ms = sum(start for start, _ in delays.values())
    deliberate_ms += sum((n - 1) * delays.get(a, (0, 0))[1] for a, n in tasks.items())
    for kind in 'AB':
        slowest = max((work for a, (_, work) in delays.items() if a.startswith('C' + kind)), default=0)
        deliberate_ms += sum(t.kind == kind for t in case.tasks) * slowest
    return max(5.0, deliberate_ms * 0.00125 + 3.0)


def stop_timed_out(process):
    # Trigger normal parent cleanup by killing children first. Use the private
    # process group for a final fallback if the faulty parent cannot progress.
    try:
        children = Path(f'/proc/{process.pid}/task/{process.pid}/children').read_text().split()
        for pid in children:
            try:
                os.kill(int(pid), signal.SIGKILL)
            except ProcessLookupError:
                pass
        return process.communicate(timeout=1)
    except (OSError, subprocess.TimeoutExpired):
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        return process.communicate()


def execute(binary, input_path, output_path, timeout, env=None):
    with subprocess.Popen([binary, input_path, output_path], stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, start_new_session=True, env=env) as process:
        try:
            stdout, stderr = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            stdout, stderr = stop_timed_out(process)
            return None, stdout, stderr + f'\nTimed out after {timeout:.2f} s\n'.encode()
        return process.returncode, stdout, stderr


def failure(directory, name, input_path, output_path, stderr, seed, case_seed, message):
    directory.mkdir(parents=True, exist_ok=True)
    saved = Path(tempfile.mkdtemp(prefix=name + '-', dir=directory))
    shutil.copy(input_path, saved / 'input.txt')
    if output_path.exists() and output_path.is_file():
        shutil.copy(output_path, saved / 'output.csv')
    (saved / 'stderr.txt').write_bytes(stderr)
    (saved / 'reproduce.txt').write_text(
        f'case={name}\nseed={seed}\ncase_seed={case_seed}\nproblem={message}\n', encoding='utf-8')
    return saved


def run_case(args, directory, name, case, case_seed=None, original=None):
    source, output = directory / 'input.txt', directory / 'output.csv'
    if original is None:
        source.write_text(case.text(), encoding='ascii')
    else:
        shutil.copyfile(original, source)
    output.unlink(missing_ok=True)
    code, stdout, stderr = execute(args.binary, source, output, deadline(case))
    try:
        require(code == 0, f'program status {code}, stderr={stderr.decode(errors="replace").strip()}')
        require(not stdout and not stderr, 'successful run must only produce the CSV')
        return replay(case, output)
    except (Invalid, OSError, UnicodeError, csv.Error) as error:
        saved = failure(args.failure_dir, name, source, output, stderr, args.seed, case_seed, error)
        raise Invalid(f'{name}: {error}\nReproducer: {saved}') from error


def boundary_cases():
    for path in (ROOT / 'input.txt', *sorted((ROOT / 'tests/cases').glob('*.txt'))):
        yield ('official' if path.name == 'input.txt' else path.stem), read_case(path), path
    mix = tuple(Task(str(600 - 3 * i), 'A' if i < 31 else 'B', 1, i - 33) for i in range(32))
    yield 'k32_shared', Case(32, (1, 1, 1, 1), mix, (('CA1', 170, 0), ('CB1', 170, 0))), None
    yield 'zero_tasks_32_children', Case(2, (8, 8, 8, 8)), None
    for kind, delays in (('A', (('CA1', 3, 10), ('CA2', 4, 8))),
                         ('B', (('PB1', 5, 6), ('PB2', 0, 8)))):
        tasks = tuple(Task(str(3 * i + 1), kind, i % 2 + 1, -(i % 3)) for i in range(15))
        yield f'only_{kind}', Case(4, (2, 2, 2, 2), tasks, delays), None
    r = random.Random(2202)
    maximum = tuple(Task(str(task_id), 'A' if i % 2 == 0 else 'B', i // 2 % 8 + 1, i % 9 - 5)
                    for i, task_id in enumerate(r.sample(range(1, 2048), 100)))
    yield 'max_tasks_and_children_no_delays', Case(32, (8, 8, 8, 8), maximum), None


def random_case(r):
    k = r.choice((2, 2, 3, 4, 6, 32, r.randint(2, 32)))
    counts = tuple(r.randint(1, 8) if r.random() < 0.32 else r.randint(1, 3) for _ in range(4))
    kinds = r.choice(('A', 'B', 'AB', 'AB', 'AB', 'AB'))
    n = r.choice((0, 1, 100, r.randint(2, 30), r.randint(2, 60), r.randint(2, 60)))
    tasks = []
    for id_ in r.sample(range(1, 10_000_000), n):
        kind = r.choice(kinds)
        tasks.append(Task(str(id_), kind, r.randint(1, counts['AB'.index(kind)]),
                          r.choice((-1000, -3, 0, 0, 1000, r.randint(-1000, 1000)))))
    case = Case(k, counts, tuple(tasks))
    if r.random() < 0.20:
        delays = tuple((actor, r.randint(0, 3), r.randint(0, 2)) for actor in sorted(case.actors)
                       if r.random() < 0.5)
        case = Case(k, counts, case.tasks, delays)
    return case


def metamorphic(seed):
    r = random.Random(seed)
    counts = (r.randint(1, 3), r.randint(1, 3), 1, 1)
    tasks = []
    for i, id_ in enumerate(r.sample(range(1, 60_000), 16)):
        kind = 'AB'[i % 2]
        tasks.append(Task(str(id_), kind, r.randint(1, counts[i % 2]), r.randint(-1000, 1000)))
    base = Case(r.randint(2, 5), counts, tuple(tasks))
    delay = tuple((actor, r.randint(0, 6), r.randint(1, 5)) for actor in sorted(base.actors))
    larger = Case(base.capacity, (counts[0] + 1, counts[1] + 2, 3, 4), base.tasks)
    jitter = tuple((actor, r.randint(0, 5), r.randint(1, 4)) for actor in sorted(larger.actors))
    return (base, Case(base.capacity, counts, base.tasks, delay),
            Case(larger.capacity, larger.counts, larger.tasks, jitter))


def negative_inputs(args, directory):
    config = b'CONFIG 2 1 1 1 1\n'
    cases = {
        'no_config': b'\n',
        'second_config': config * 2,
        'small_capacity': b'CONFIG 1 1 1 1 1\n',
        'too_many_actors': b'CONFIG 2 1 1 1 9\n',
        'bad_delay': config + b'DELAY PA1 3001 0\n',
        'unknown_actor': config + b'DELAY CB2 0 0\n',
        'duplicate_id': config + b'TASK +07 A 1 4\nTASK 7 B 1 -5\n',
        'invalid_id': config + b'TASK -7 A 1 1\n',
        'bad_type': config + b'TASK 1 C 1 3\n',
        'unknown_producer': config + b'TASK 1 B 2 3\n',
        'bad_value': config + b'TASK 1 B 1 -1001\n',
        'embedded_nul': config + b'TASK 1 A 1 1\0\n',
        'too_many_tasks': config + b''.join(f'TASK {i} A 1 0\n'.encode() for i in range(1, 102)),
        'extra_field': config + b'TASK 1 A 1 3 extra\n',
    }
    source, output = directory / 'input.txt', directory / 'output.csv'
    for name, data in cases.items():
        source.write_bytes(data)
        output.write_bytes(b'old output\n')
        code, _, stderr = execute(args.binary, source, output, 5.0)
        if code is None or code <= 0 or output.read_bytes() != b'old output\n':
            saved = failure(args.failure_dir, name, source, output, stderr, args.seed, None, f'exit={code}')
            raise Invalid(f'{name}: expected rejection without touching output; artifacts: {saved}')
    source.write_bytes(config)
    output.unlink()
    os.link(source, output)
    code, _, stderr = execute(args.binary, source, output, 5.0)
    if code is None or code <= 0 or source.read_bytes() != config:
        saved = failure(args.failure_dir, 'output_alias', source, output, stderr, args.seed, None, f'exit={code}')
        raise Invalid(f'output_alias: expected rejection without touching input; artifacts: {saved}')
    output.unlink()
    return len(cases) + 1


def validator_controls(args, directory):
    case = read_case(ROOT / 'input.txt')
    run_case(args, directory, 'validator_control_source', case, original=ROOT / 'input.txt')
    output = directory / 'output.csv'
    base = [line.split(',') for line in output.read_text(encoding='ascii').splitlines()]

    def edit(event, column, value, occurrence=0):
        rows = [line.copy() for line in base]
        row = [line for line in rows if line[1] == event][occurrence]
        row[column] = value
        return rows

    first_a_get = next(i for i, row in enumerate(base) if row[1] == 'GET' and row[5] == 'A')
    fifo = [row.copy() for row in base]
    fifo[first_a_get][4] = '5'
    overlap = [row.copy() for row in base]
    get = overlap[first_a_get]
    overlap.insert(first_a_get + 1, ['0', 'REQ_GET', get[2], get[3], '-', 'A', '-', '-', '-'])
    for seq, row in enumerate(overlap[1:], 1):
        row[0] = str(seq)
    invalid = {
        'seq': edit('PUT', 0, '1'),
        'pid': edit('PUT', 3, '1'),
        'snapshot': edit('PUT', 6, '9'),
        'result': edit('DONE', 8, '-123'),
        'reap_status': edit('REAP', 8, '-9'),
        'producer_order': edit('REQ_PUT', 4, '5'),
        'dash': edit('REQ_GET', 4, ''),
        'fifo': fifo,
        'overlap': overlap,
    }
    premature = [row.copy() for row in base]
    row = next(row for row in premature if row[1] == 'REAP' and row[2] == 'CA1')
    premature.remove(row)
    premature.insert(first_a_get, row)
    for seq, row in enumerate(premature[1:], 1):
        row[0] = str(seq)
    invalid['premature_reap'] = premature

    def write(rows):
        output.write_text(''.join(','.join(row) + '\n' for row in rows), encoding='ascii')

    for name, rows in invalid.items():
        write(rows)
        try:
            replay(case, output)
        except Invalid:
            continue
        raise Invalid(f'validator accepted the {name} mutation')
    write([base[0], *reversed(base[1:])])
    replay(case, output)
    return len(invalid)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, default=ROOT / 'shared_buffer')
    parser.add_argument('--seed', type=int, default=20261208)
    parser.add_argument('--rounds', type=int, default=1000)
    parser.add_argument('--metamorphic', type=int, default=12, help='number of three-run case families')
    parser.add_argument('--skip-boundary', action='store_true')
    parser.add_argument('--failure-dir', type=Path, default=ROOT / 'failures')
    args = parser.parse_args()
    args.binary = args.binary.resolve()
    if min(args.rounds, args.metamorphic) < 0:
        parser.error('test counts must be nonnegative')
    if not os.access(args.binary, os.X_OK):
        parser.error(f'cannot execute {args.binary}; run make first')
    seeds = random.Random(args.seed)
    try:
        with tempfile.TemporaryDirectory(prefix='dualflow-') as tmp:
            directory = Path(tmp)
            if not args.skip_boundary:
                count = 0
                for name, case, original in boundary_cases():
                    report = run_case(args, directory, name, case, original=original)
                    print(f'PASS {name}: {report.events} events, peak={report.peak}, '
                          f'DONE differs from GET order={report.done_out_of_order}', flush=True)
                    count += 1
                negative = negative_inputs(args, directory)
                controls = validator_controls(args, directory)
                print(f'PASS {count} boundary cases, {negative} input/output rejections, '
                      f'{controls} invalid traces rejected plus reordered trace accepted', flush=True)
            for i in range(args.rounds):
                seed = seeds.getrandbits(64)
                run_case(args, directory, f'random-{i + 1}', random_case(random.Random(seed)), seed)
                if (i + 1) % 250 == 0:
                    print(f'PASS {i + 1}/{args.rounds} random runs so far (seed {args.seed})', flush=True)
            for i in range(args.metamorphic):
                seed = seeds.getrandbits(64)
                reports = [run_case(args, directory, f'metamorphic-{i + 1}-{j + 1}', case, seed)
                           for j, case in enumerate(metamorphic(seed))]
                require(all(r.results == reports[0].results for r in reports),
                        f'metamorphic task results changed; case seed={seed}')
    except (Invalid, OSError) as error:
        print(f'FAIL: {error}', file=sys.stderr)
        return 1
    print(f'PASS {args.rounds} random runs and {args.metamorphic} metamorphic families '
          f'({args.metamorphic * 3} runs), seed {args.seed}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
