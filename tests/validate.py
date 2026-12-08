#!/usr/bin/env python3
"""Replay a successful DualFlow trace, independently of its C/IPC implementation."""

import argparse
import csv
import re
import sys
from collections import defaultdict, deque
from dataclasses import dataclass
from pathlib import Path


HEADER = 'seq,event,actor,pid,id,type,na,nb,value'
GROUPS = ('PA', 'PB', 'CA', 'CB')
POSITIVE_ID = re.compile(r'[1-9][0-9]*')
# Required fields among id, type, na, nb, value.
FIELDS = {
    'REQ_PUT': (True, True, False, False, False),
    'PUT': (True, True, True, True, False),
    'REQ_GET': (False, True, False, False, False),
    'GET': (True, True, True, True, False),
    'DONE': (True, True, False, False, True),
    'REAP': (False, False, False, False, True),
}


class Invalid(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Invalid(message)


def integer(text, low=None, high=None):
    require(re.fullmatch(r'[+-]?[0-9]+', text), f'not a decimal integer: {text!r}')
    try:
        value = int(text.lstrip('+-').lstrip('0') or '0')
    except ValueError as error:
        raise Invalid('integer exceeds the supported field range') from error
    if text.startswith('-'):
        value = -value
    require((low is None or value >= low) and (high is None or value <= high),
            f'integer outside [{low}, {high}]: {value}')
    return value


@dataclass(frozen=True)
class Task:
    id: str
    kind: str
    producer: int
    value: int

    @property
    def actor(self):
        return f'P{self.kind}{self.producer}'


@dataclass(frozen=True)
class Case:
    capacity: int
    counts: tuple
    tasks: tuple = ()
    delays: tuple = ()  # (actor, startup ms, work ms)

    @property
    def actors(self):
        return {f'{role}{i}' for role, count in zip(GROUPS, self.counts)
                for i in range(1, count + 1)}

    def text(self):
        lines = ['CONFIG ' + ' '.join(map(str, (self.capacity, *self.counts)))]
        lines.extend(f'DELAY {actor} {start} {work}' for actor, start, work in self.delays)
        lines.extend(f'TASK {t.id} {t.kind} {t.producer} {t.value}' for t in self.tasks)
        return '\n'.join(lines) + '\n'


def input_records(path):
    arity = {'CONFIG': 6, 'DELAY': 4, 'TASK': 5}
    fields = []
    with path.open(encoding='ascii', newline='\n') as source:
        for lineno, line in enumerate(source, 1):
            require('\0' not in line, f'input line {lineno}: embedded NUL')
            for token in re.findall(r'[^ \t\r\n\v\f]+', line):
                if not fields:
                    start_line = lineno
                    require(token in arity, f'input line {lineno}: unknown record {token!r}')
                fields.append(token)
                if len(fields) == arity[fields[0]]:
                    yield start_line, fields
                    fields = []
    require(not fields, 'input ends in an incomplete record')


def read_case(path):
    config = None
    tasks, ids, delays = [], set(), {}
    for lineno, words in input_records(path):
        try:
            if config is None:
                require(words[0] == 'CONFIG', 'expected CONFIG')
                config = Case(integer(words[1], 2, 32), tuple(integer(w, 1, 8) for w in words[2:]))
            elif words[0] == 'DELAY':
                require(words[1] in config.actors, 'invalid DELAY actor')
                delays[words[1]] = tuple(integer(w, 0, 3000) for w in words[2:])
            elif words[0] == 'TASK':
                require(len(tasks) < 100 and words[2] in ('A', 'B'), 'invalid TASK')
                _, raw_id, kind, producer, raw_value = words
                id_ = raw_id.removeprefix('+').lstrip('0')
                require(POSITIVE_ID.fullmatch(id_) and id_ not in ids, 'invalid or duplicate task ID')
                limit = config.counts[0 if kind == 'A' else 1]
                tasks.append(Task(id_, kind, integer(producer, 1, limit), integer(raw_value, -1000, 1000)))
                ids.add(id_)
            else:
                raise Invalid('expected either DELAY or TASK')
        except Invalid as error:
            raise Invalid(f'input line {lineno}: {error}') from error
    require(config is not None, 'input is missing CONFIG')
    return Case(config.capacity, config.counts, tuple(tasks), tuple((a, *d) for a, d in delays.items()))


@dataclass(frozen=True)
class Replay:
    results: dict
    events: int
    peak: tuple
    done_out_of_order: bool


def replay(case, path):
    actors = case.actors
    tasks = {task.id: task for task in case.tasks}
    producer_plan = defaultdict(deque)
    for task in case.tasks:
        producer_plan[task.actor].append(task.id)
    producers = {t: {a for a in actors if a.startswith('P' + t)} for t in 'AB'}
    with path.open(encoding='ascii', newline='') as source:
        require(source.readline().rstrip('\r\n') == HEADER, 'CSV header does not match the specification')
        # Task IDs have no machine-integer width restriction. Bound field length by file size.
        csv.field_size_limit(max(csv.field_size_limit(), path.stat().st_size))
        rows = []
        for line, row in enumerate(csv.reader(source, strict=True), 2):
            require(len(row) == 9, f'CSV record {line} does not have nine fields')
            rows.append((integer(row[0], 1), row[1:]))
    rows.sort(key=lambda item: item[0])

    actor_pid, pid_actor = {}, {}
    reaped, waiting = set(), set()
    putting, handling = {}, {}
    stage = {task_id: 'new' for task_id in tasks}
    queues = {t: deque() for t in 'AB'}
    results = {}
    get_orders = {}
    last_done_get = 0
    inversion = False
    peaks = (0, 0, 0)

    for expected_seq, (seq, row) in enumerate(rows, 1):
        event, actor, pid_text, id_, kind, na, nb, value = row
        try:
            require(seq == expected_seq, f'expected seq {expected_seq}')
            require(event in FIELDS, f'unknown event {event!r}')
            require(actor in actors and actor not in reaped, f'invalid or already reaped actor {actor!r}')
            pid = integer(pid_text, 1)
            require(actor_pid.setdefault(actor, pid) == pid and pid_actor.setdefault(pid, actor) == actor,
                    'actor/PID mapping changed or is not one-to-one')
            for field, required in zip(row[3:], FIELDS[event]):
                require(field != '' and (field != '-') == required, f'wrong field presence in {event}')
            if kind != '-':
                require(kind == actor[1], 'event type does not match the actor')
            if id_ != '-':
                require(id_ in tasks and tasks[id_].kind == kind, f'unknown or wrong-class task {id_!r}')

            if event == 'REQ_PUT':
                require(actor[0] == 'P' and actor == tasks[id_].actor, 'wrong producer')
                require(actor not in putting and stage[id_] == 'new', 'duplicate or overlapping REQ_PUT')
                require(producer_plan[actor] and producer_plan[actor][0] == id_, 'producer order changed')
                putting[actor] = id_
                stage[id_] = 'requested'
            elif event == 'PUT':
                require(putting.get(actor) == id_ and stage[id_] == 'requested', 'PUT without matching REQ_PUT')
                producer_plan[actor].popleft()
                del putting[actor]
                queues[kind].append(id_)
                stage[id_] = 'queued'
            elif event == 'REQ_GET':
                require(actor[0] == 'C' and actor not in waiting and actor not in handling,
                        'consumer has a pending request or unfinished task')
                waiting.add(actor)
            elif event == 'GET':
                require(actor in waiting and actor not in handling and stage[id_] == 'queued', 'GET without a legal request')
                require(queues[kind] and queues[kind][0] == id_, f'{kind} FIFO order changed')
                waiting.remove(actor)
                queues[kind].popleft()
                handling[actor] = id_
                stage[id_] = 'processing'
                get_orders[id_] = seq
            elif event == 'DONE':
                require(handling.get(actor) == id_ and stage[id_] == 'processing', 'DONE without matching GET')
                result = integer(value, -1999, 2001)
                require(result == 2 * tasks[id_].value + 1, 'incorrect processing result')
                results[id_] = result
                stage[id_] = 'done'
                del handling[actor]
                inversion |= get_orders[id_] < last_done_get
                last_done_get = max(last_done_get, get_orders[id_])
            else:  # REAP
                require(integer(value) == 0, f'{actor} exited with status {value}')
                if actor[0] == 'P':
                    require(not producer_plan[actor] and actor not in putting, f'{actor} reaped before its last PUT')
                else:
                    t = actor[1]
                    require(actor not in handling and not queues[t] and producers[t] <= reaped,
                            f'{actor} reaped before its type drained or closed')
                    # A final REQ_GET without GET is the exit request in DualFlow.
                    waiting.discard(actor)
                reaped.add(actor)

            if event in ('PUT', 'GET'):
                a, b = len(queues['A']), len(queues['B'])
                require(a < case.capacity and b < case.capacity and a + b <= case.capacity,
                        f'capacity exceeded: ({a}, {b}) with K={case.capacity}')
                require((integer(na, 0), integer(nb, 0)) == (a, b), f'bad snapshot, expected ({a}, {b})')
                peaks = tuple(max(x, y) for x, y in zip(peaks, (a, b, a + b)))
        except Invalid as error:
            raise Invalid(f'seq {seq} ({event}, {actor}): {error}') from error

    require(reaped == actors, f'missing REAP: {sorted(actors - reaped)}')
    require(results.keys() == tasks.keys(), 'some ordinary tasks did not reach DONE')
    require(not (queues['A'] or queues['B'] or putting or waiting or handling), 'unfinished queue, request or work')
    return Replay(results, len(rows), peaks, inversion)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('csv', type=Path)
    args = parser.parse_args()
    try:
        report = replay(read_case(args.input), args.csv)
    except (Invalid, OSError, UnicodeError, csv.Error) as error:
        print(f'FAIL: {error}', file=sys.stderr)
        return 1
    print(f'PASS: {report.events} events, {len(report.results)} tasks, peak (A, B, total) = {report.peak}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
