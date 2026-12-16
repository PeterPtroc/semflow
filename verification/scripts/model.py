#!/usr/bin/env python3
"""Independent explicit-state checker, with shortest traces for broken protocols."""

import argparse
import sys
from collections import Counter, deque
from dataclasses import dataclass, replace
from enum import IntEnum, auto
from time import perf_counter


A, B = range(2)
NONE = -1
PARENT = -2


class Phase(IntEnum):
    WAIT = auto()
    PUT_RESERVED = auto()
    PUT_STORED = auto()
    GET_RESERVED = auto()
    GET_TAKEN = auto()
    WORK = auto()
    EXIT_PERMIT = auto()
    EXITED = auto()
    REAPED = auto()
    LOCK_FIRST = auto()  # Split-acquisition mutant only.
    QUOTA_FIRST = auto()


class Close(IntEnum):
    IDLE = 0
    LOCKED = 1
    MARKED = 2


@dataclass(frozen=True, slots=True)
class State:
    phase: tuple
    submitted: tuple
    held: tuple
    queue: tuple
    puts: tuple
    gets: tuple
    done: tuple
    owner: int
    mutex: int
    empty: int
    quota: tuple
    ready: tuple
    closed: tuple
    pending: int
    close: Close


def set_at(items, index, value):
    return items[:index] + (value,) + items[index + 1:]


def add(items, index, increment):
    return set_at(items, index, items[index] + increment)


class Protocol:
    def __init__(self, k, plans_a, plans_b, consumers_a, consumers_b, mutation=None):
        self.k = k
        self.mutation = mutation
        self.plans = (*plans_a, *plans_b)
        nprod, ncons = len(self.plans), consumers_a + consumers_b
        self.producers = range(nprod)
        self.consumers = range(nprod, nprod + ncons)
        self.children = range(nprod + ncons)
        self.names = tuple(f'{group}{i + 1}' for group, n in
                           (('PA', len(plans_a)), ('PB', len(plans_b)), ('CA', consumers_a), ('CB', consumers_b))
                           for i in range(n))
        self.kinds = (A,) * len(plans_a) + (B,) * len(plans_b) + (A,) * consumers_a + (B,) * consumers_b
        self.prod_by_type = tuple(tuple(p for p in self.producers if self.kinds[p] == t) for t in (A, B))
        self.cons_by_type = tuple(tuple(c for c in self.consumers if self.kinds[c] == t) for t in (A, B))
        self.task_types = {task: self.kinds[p] for p in self.producers for task in self.plans[p]}
        self.done_index = {task: i for i, task in enumerate(self.task_types)}

    def initial(self):
        limit = self.k if self.mutation == 'quota_k' else self.k - 1
        return State((Phase.WAIT,) * len(self.children), (0,) * len(self.producers),
                     (0,) * len(self.children), ((), ()), ((), ()), ((), ()),
                     (0,) * len(self.task_types), NONE, 1, self.k, (limit, limit), (0, 0),
                     (False, False), NONE, Close.IDLE)

    @staticmethod
    def terminal(s):
        return all(p == Phase.REAPED for p in s.phase) and all(s.closed) and s.pending == NONE

    def advance(self, s):
        """All enabled state-changing actions. Final idling is handled by the driver."""
        for p in self.producers:
            t, phase, progress = self.kinds[p], s.phase[p], s.submitted[p]
            if phase == Phase.WAIT:
                if progress == len(self.plans[p]):
                    yield f'ProducerExit({self.names[p]})', replace(s, phase=set_at(s.phase, p, Phase.EXITED))
                elif s.mutex == 1:
                    if self.mutation == 'split':
                        yield f'LockFirst({self.names[p]})', replace(s, owner=p, mutex=0,
                                                                    phase=set_at(s.phase, p, Phase.LOCK_FIRST))
                    elif s.quota[t] and s.empty:
                        yield f'PutAcquire({self.names[p]})', replace(s, owner=p, mutex=0, empty=s.empty - 1,
                                                                     quota=add(s.quota, t, -1),
                                                                     phase=set_at(s.phase, p, Phase.PUT_RESERVED))
            elif phase == Phase.LOCK_FIRST and s.quota[t]:
                yield f'TakeQuota({self.names[p]})', replace(s, quota=add(s.quota, t, -1),
                                                           phase=set_at(s.phase, p, Phase.QUOTA_FIRST))
            elif phase == Phase.QUOTA_FIRST and s.empty:
                yield f'TakeEmpty({self.names[p]})', replace(s, empty=s.empty - 1,
                                                           phase=set_at(s.phase, p, Phase.PUT_RESERVED))
            elif phase == Phase.PUT_RESERVED:
                task = self.plans[p][progress]
                yield f'PutCommit({self.names[p]}, {task})', replace(
                    s, submitted=add(s.submitted, p, 1), phase=set_at(s.phase, p, Phase.PUT_STORED),
                    queue=set_at(s.queue, t, (*s.queue[t], task)), puts=set_at(s.puts, t, (*s.puts[t], task)))
            elif phase == Phase.PUT_STORED:
                yield f'PutPublish({self.names[p]})', replace(s, owner=NONE, mutex=1, ready=add(s.ready, t, 1),
                                                             phase=set_at(s.phase, p, Phase.WAIT))

        for c in self.consumers:
            t, phase, q = self.kinds[c], s.phase[c], s.queue[self.kinds[c]]
            if phase == Phase.WAIT and s.ready[t] and s.mutex == 1:
                yield f'GetAcquire({self.names[c]})', replace(s, owner=c, mutex=0, ready=add(s.ready, t, -1),
                                                             phase=set_at(s.phase, c, Phase.GET_RESERVED))
            elif phase == Phase.GET_RESERVED:
                if q:
                    choices = (-1,) if self.mutation == 'non_fifo' else (0,)
                    for i in choices:
                        task, rest = (q[0], q[1:]) if i == 0 else (q[-1], q[:-1])
                        yield f'GetCommit({self.names[c]}, {task})', replace(
                            s, held=set_at(s.held, c, task), phase=set_at(s.phase, c, Phase.GET_TAKEN),
                            queue=set_at(s.queue, t, rest), gets=set_at(s.gets, t, (*s.gets[t], task)))
                elif s.closed[t]:
                    yield f'ExitCommit({self.names[c]})', replace(s, phase=set_at(s.phase, c, Phase.EXIT_PERMIT))
            elif phase == Phase.GET_TAKEN:
                yield f'GetRelease({self.names[c]})', replace(
                    s, owner=NONE, mutex=1, empty=s.empty + 1, quota=add(s.quota, t, 1),
                    phase=set_at(s.phase, c, Phase.WORK))
            elif phase == Phase.WORK and s.mutex == 1:
                task = s.held[c]
                yield f'Done({self.names[c]}, {task})', replace(
                    s, done=add(s.done, self.done_index[task], 1), held=set_at(s.held, c, 0),
                    phase=set_at(s.phase, c, Phase.WAIT))
            elif phase == Phase.EXIT_PERMIT:
                yield f'ConsumerExit({self.names[c]})', replace(s, owner=NONE, mutex=1,
                                                               phase=set_at(s.phase, c, Phase.EXITED))

        if s.pending == NONE and s.mutex == 1:
            for a in self.children:
                if s.phase[a] == Phase.EXITED:
                    t = self.kinds[a]
                    last = all(p == a or s.phase[p] == Phase.REAPED for p in self.prod_by_type[t])
                    close = a in self.producers and not s.closed[t] and (last or self.mutation == 'early_close')
                    yield f'Reap({self.names[a]})', replace(s, pending=t if close else NONE,
                                                         phase=set_at(s.phase, a, Phase.REAPED))
        elif s.pending != NONE:
            t = s.pending
            if s.close == Close.IDLE and s.mutex == 1:
                yield f'CloseAcquire({"AB"[t]})', replace(s, owner=PARENT, mutex=0, close=Close.LOCKED)
            elif s.close == Close.LOCKED:
                yield f'CloseCommit({"AB"[t]})', replace(s, closed=set_at(s.closed, t, True), close=Close.MARKED)
            elif s.close == Close.MARKED:
                yield f'ClosePublish({"AB"[t]})', replace(
                    s, owner=NONE, mutex=1, ready=add(s.ready, t, len(self.cons_by_type[t])),
                    pending=NONE, close=Close.IDLE)

    def invariants(self, s):
        """Yield the names of all violated safety properties."""
        worker_phases = {Phase.WAIT, Phase.EXITED, Phase.REAPED}
        put_phases = {Phase.PUT_RESERVED, Phase.PUT_STORED, Phase.LOCK_FIRST, Phase.QUOTA_FIRST}
        get_phases = {Phase.GET_RESERVED, Phase.GET_TAKEN, Phase.WORK, Phase.EXIT_PERMIT}
        a, b = map(len, s.queue)
        if (s.mutex not in (0, 1) or s.owner not in (*self.children, NONE, PARENT)
                or s.pending not in (A, B, NONE) or (s.close != Close.IDLE and s.pending == NONE)
                or not 0 <= s.empty <= self.k or any(n < 0 for n in s.quota + s.ready)
                or any(count not in (0, 1) for count in s.done)
                or any(not 0 <= s.submitted[p] <= len(self.plans[p]) or s.held[p] != 0
                       or s.phase[p] not in worker_phases | put_phases for p in self.producers)
                or any(s.phase[c] not in worker_phases | get_phases or
                       (s.held[c] != 0) != (s.phase[c] in (Phase.GET_TAKEN, Phase.WORK)) for c in self.consumers)):
            yield 'TypeInvariant'
        if a >= self.k or b >= self.k or a + b > self.k:
            yield 'CapacityInvariant'
        locks = {a for a in self.children if s.phase[a] in put_phases or
                 s.phase[a] in get_phases - {Phase.WORK}}
        if s.close != Close.IDLE:
            locks.add(PARENT)
        if (s.mutex == 1 and (s.owner != NONE or locks)) or (s.mutex == 0 and locks != {s.owner}):
            yield 'MutualExclusion'
        counts = Counter(s.queue[A] + s.queue[B])
        counts.update(t for t in s.held if t)
        counts.update(t for p in self.producers for t in self.plans[p][s.submitted[p]:])
        for task, count in zip(self.task_types, s.done):
            counts[task] += count
        if counts.keys() != self.task_types.keys() or any(n != 1 for n in counts.values()):
            yield 'TaskConservation'
        if any(len(log) != len(set(log)) for log in s.puts):
            yield 'NoDuplicatePut'
        if any(len(log) != len(set(log)) for log in s.gets):
            yield 'NoDuplicateGet'
        if any(count > 1 for count in s.done):
            yield 'NoDuplicateDone'
        if any(self.task_types.get(task) != t for t in (A, B) for task in s.queue[t] + s.gets[t] + s.puts[t]) or any(
                s.held[c] and self.task_types.get(s.held[c]) != self.kinds[c] for c in self.consumers):
            yield 'TypeIsolation'
        if any(s.puts[t] != s.gets[t] + s.queue[t] for t in (A, B)):
            yield 'FIFOInvariant'
        if any(tuple(t for t in s.puts[self.kinds[p]] if t in self.plans[p]) != self.plans[p][:s.submitted[p]]
               for p in self.producers):
            yield 'ProducerOrder'

        exits = (Phase.EXIT_PERMIT, Phase.EXITED, Phase.REAPED)
        debits = []
        for t in (A, B):
            p = Counter(s.phase[p] for p in self.prod_by_type[t])
            c = Counter(s.phase[c] for c in self.cons_by_type[t])
            debit = len(s.queue[t]) + p[Phase.PUT_RESERVED] + c[Phase.GET_TAKEN]
            debits.append(debit)
            published = s.closed[t] and not (s.pending == t and s.close == Close.MARKED)
            issued = len(self.cons_by_type[t]) if published else 0
            burns = sum(c[f] for f in exits)
            if (s.quota[t] + debit + p[Phase.QUOTA_FIRST] != self.k - 1 or
                    s.ready[t] + c[Phase.GET_RESERVED] != len(s.queue[t]) - p[Phase.PUT_STORED] + issued - burns):
                yield 'ResourceConservation'
        if s.empty + sum(debits) != self.k:
            yield 'ResourceConservation'
        if (any(s.closed[t] and any(s.phase[p] != Phase.REAPED for p in self.prod_by_type[t]) for t in (A, B))
                or any(s.phase[p] in exits and s.submitted[p] != len(self.plans[p]) for p in self.producers)
                or any(s.phase[c] in exits and (not s.closed[self.kinds[c]] or s.queue[self.kinds[c]] or s.held[c])
                       for c in self.consumers)):
            yield 'NoPrematureExit'

    def rank(self, s):
        """Strictly increases on each original (non-stuttering) transition."""
        p_offset = {Phase.WAIT: 0, Phase.PUT_RESERVED: 1, Phase.PUT_STORED: -1,
                    Phase.EXITED: 1, Phase.REAPED: 2}
        c_offset = {Phase.WAIT: 0, Phase.GET_RESERVED: 1, Phase.GET_TAKEN: 2, Phase.WORK: 3,
                    Phase.EXIT_PERMIT: 2, Phase.EXITED: 3, Phase.REAPED: 4}
        published = sum(s.closed[t] and not (s.pending == t and s.close == Close.MARKED) for t in (A, B))
        return (3 * sum(s.submitted) + sum(p_offset[s.phase[p]] for p in self.producers)
                + 4 * sum(s.done) + sum(c_offset[s.phase[c]] for c in self.consumers)
                + 3 * published + s.close)

    def status(self, s):
        phases = ','.join(f'{self.names[a]}={s.phase[a].name}' for a in self.children)
        owner = 'free' if s.owner == NONE else 'parent' if s.owner == PARENT else self.names[s.owner]
        return (f'[{phases}] q={s.queue} put={s.puts} get={s.gets} mutex={s.mutex}/{owner} '
                f'empty={s.empty} quota={s.quota} ready={s.ready} closed={s.closed} '
                f'pending={s.pending}/{s.close.name}')


def search(name, model, expected=None, target=None):
    start = perf_counter()
    initial = model.initial()
    parents = {initial: (None, 'Init', 0)}
    agenda = deque([initial])
    checked = edges = finished = depth = 0
    while agenda:
        state = agenda.popleft()
        checked += 1
        depth = max(depth, parents[state][2])
        terminal = model.terminal(state)
        successors = list(model.advance(state))
        violations = set(model.invariants(state))
        if not successors and not terminal:
            violations.add('NoNonterminalDeadlock')
        if terminal:
            finished += 1
            if successors or any(count != 1 for count in state.done):
                violations.add('TerminalCompletion')
        if expected is None and any(model.rank(next_state) <= model.rank(state) for _, next_state in successors):
            violations.add('NonIncreasingEdge')
        if target is not None:
            violations &= {target}
        if violations:
            verdict = 'EXPECTED FAIL' if expected in violations else 'UNEXPECTED FAIL'
            print(f'{verdict} {name}: {", ".join(sorted(violations))}; '
                  f'states examined={checked}, elapsed={perf_counter() - start:.2f}s')
            trace = []
            while state is not None:
                previous, action, step = parents[state]
                trace.append((step, action, model.status(state)))
                state = previous
            for step, action, description in reversed(trace):
                print(f'  {step:2}: {action} {description}')
            return expected in violations
        for action, next_state in successors:
            edges += 1
            if next_state not in parents:
                parents[next_state] = (state, action, parents[state][2] + 1)
                agenda.append(next_state)
    if expected or not finished:
        print(f'FAIL {name}: expected {expected or "terminal state"} missing after {checked} states')
        return False
    print(f'PASS {name}: distinct={checked}, edges={edges}, depth={depth}, '
          f'terminal={finished}, elapsed={perf_counter() - start:.2f}s')
    return True


SCENARIOS = {
    'DualFlow': (2, ((7, 5),), ((3,),), 1, 1),
    'K3Multi': (3, ((7, 5), (11,)), ((3,),), 2, 1),
    'OnlyA': (3, ((7, 5),), ((),), 1, 1),
    'OnlyB': (2, ((),), ((3, 5),), 1, 2),
    'Zero': (2, ((),), ((),), 2, 1),
}
MUTANTS = (
    ('DualFlow', 'quota_k', 'ResourceConservation', None),
    ('DualFlow', 'quota_k', 'CapacityInvariant', 'CapacityInvariant'),
    ('OnlyA', 'non_fifo', 'FIFOInvariant', None),
    ('K3Multi', 'early_close', 'NoPrematureExit', None),
    ('DualFlow', 'split', 'NoNonterminalDeadlock', None),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--scenario', choices=SCENARIOS, help='check only this correct protocol')
    group.add_argument('--mutations-only', action='store_true')
    args = parser.parse_args()
    ok = True
    if not args.mutations_only:
        for name in (args.scenario,) if args.scenario else SCENARIOS:
            ok = search(name, Protocol(*SCENARIOS[name])) and ok
    if not args.scenario:
        for name, mutation, expected, target in MUTANTS:
            ok = search(f'{name}/{mutation}', Protocol(*SCENARIOS[name], mutation), expected, target) and ok
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
