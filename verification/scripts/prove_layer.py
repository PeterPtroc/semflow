#!/usr/bin/env python3
"""Rebuild and audit one proof layer. Only prove.py implements the full gate."""

import argparse
import concurrent.futures as futures
import graphlib
import hashlib
import json
import shlex
import shutil
import sys
import tempfile
from pathlib import Path

import prove
from prove import ProofError


ROOTS = {
    'normal': ('ProductionNormalSafety',),
    'rejection': ('ProductionRejection',),
    'linux': ('ProductionNormalSafety', 'ProductionRejection'),
    'buffer-linked': (*prove.BUFFER_MODULES, 'BufferVSU', 'ProgramLink'),
    'buffer-interruption': ('BufferCheckExecution', 'BufferInterruptedGet', 'BufferInterruptedView'),
    'buffer-execution': ('ProductionAssertion', 'ProductionBufferCheck', 'ProductionBufferPut',
                         'ProductionBufferGet', 'ProductionBufferScan', 'ProductionBufferShift',
                         'ProductionBufferRemove', 'ProductionGetCopy', 'ProductionGetReturn',
                         'ProductionGetProjection', 'ProductionPutReturn', 'ProductionPutProjection'),
}
# The combined pass shares a single recursive kernel traversal. It deliberately
# contains no theorem purporting to discharge recoverable failure safety.
STAGE2_LAYERS = ('linux', 'buffer-linked', 'buffer-interruption', 'buffer-execution')
ROOTS['stage2'] = tuple(dict.fromkeys(m for name in STAGE2_LAYERS for m in ROOTS[name]))
CLIGHT = {unit.title() + 'Clight' for unit in prove.UNITS}
SCRIPT = Path(__file__).resolve().relative_to(prove.ROOT)
WHITELIST = 'verification/vst/axioms.txt'
WHITELIST_SHA256 = '81bcbc9ac07ee0481a9afe57d24d02ad9dba762183b2bfd60e98ecf775724a8c'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + '\n', encoding='utf-8')


def closure(output, roots):
    # coqdep emits local .vo names relative to the flat compilation directory.
    # VST and CompCert objects come from the absolute paths fixed by toolchain().
    graph = {}
    for line in output.splitlines():
        left, _, right = line.partition(':')
        targets = left.split()
        if targets and targets[0].endswith('.vo'):
            name = targets[0][:-3]
            graph[name] = {p[:-3] for p in right.split() if p.endswith('.vo') and not p.startswith('/')}
    if not CLIGHT <= graph.get('ProgramLink', set()):
        raise ProofError('ProgramLink must import all production Clight units')
    required = {}
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name in required:
            continue
        if name not in graph:
            raise ProofError(f'Missing dependency information for {name}')
        required[name] = graph[name]
        pending.extend(sorted(graph[name]))
    if 'ProgramLink' not in required:
        raise ProofError('Proof layer does not depend on ProgramLink')
    return required


def compile_graph(args, work, flags, graph):
    order = graphlib.TopologicalSorter(graph)
    order.prepare()
    active = {}
    with futures.ThreadPoolExecutor(args.jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                source = work / f'{name}.v'
                active[pool.submit(prove.build_proofs, work, [source], flags, args.coqc)] = name
            for job in futures.wait(active, return_when=futures.FIRST_COMPLETED).done:
                job.result()
                name = active.pop(job)
                order.done(name)
                print(f'Compiled {name}', flush=True)


def type_checks(layer):
    text = f'From SemFlow Require {" ".join(ROOTS[layer])}.\n'
    text += 'Check (ProgramLink.linked_exists : exists p, ProgramLink.linked = Some p).\n'
    if layer in ('normal', 'linux', 'stage2'):
        text += """Check (ProductionNormalSafety.linux_total_correctness :
  ProductionComposition.semflow_total_correctness ProductionMonitor.linux).
"""
    if layer in ('rejection', 'linux', 'stage2'):
        text += """Check (ProductionRejection.linux_integration_invalid_input_safety :
  forall points, ProductionComposition.semflow_invalid_input_safety
    (ProductionDiagnostics.linux_integration points)).
"""
    if layer in ('linux', 'stage2'):
        text += """Check (ProductionRejection.linux_integration_invalid_input_safety ProductionMonitor.points :
  ProductionComposition.semflow_invalid_input_safety ProductionMonitor.linux).
"""
    if layer in ('buffer-linked', 'stage2'):
        text += """From VST.floyd Require Import proofauto VSU.
#[local] Existing Instance Buffer.CompSpecs.
Check (Buffer.body_size : semax_body Buffer.Vprog Buffer.Gprog BufferClight.f_size Buffer.size_spec).
Check (Buffer.body_check : semax_body Buffer.Vprog Buffer.Gprog BufferClight.f_check Buffer.check_spec).
Check (Buffer.body_init : semax_body Buffer.Vprog Buffer.Gprog BufferClight.f_buffer_init Buffer.init_spec).
Check (Buffer.body_task_copy : semax_body Buffer.Vprog Buffer.Gprog BufferClight.f_task_copy Buffer.task_copy_spec).
Check (BufferPut.body_buffer_put : semax_body Buffer.Vprog Buffer.Gprog BufferClight.f_buffer_put Buffer.put_spec).
Check (BufferGet.body_buffer_get : semax_body Buffer.Vprog Buffer.Gprog BufferClight.f_buffer_get Buffer.get_spec).
Check (BufferUnit.buffer_translation_unit : forall Espec : OracleKind,
  @semax_func Espec Buffer.Vprog Buffer.Gprog Buffer.CompSpecs (Genv.globalenv BufferClight.prog)
    BufferUnit.buffer_internal_functions BufferUnit.buffer_internal_specs).
Check (@BufferVSU.buffer_verified_software_unit : forall Espec : OracleKind,
  @VSU Espec [] [] BufferVSU.buffer_qp BufferVSU.buffer_public_specs
    (InitGPred (Vardefs BufferVSU.buffer_qp))).
"""
    if layer in ('buffer-interruption', 'stage2'):
        text += r"""From Coq Require Import List ZArith.
From compcert Require Import AST Ctypes Clight Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore.
Import ListNotations.
Local Open Scope Z_scope.
Check (BufferInterruptedGet.interrupted_shift_marker : forall b m marked cut cap na nb (lane : bool),
  BufferCheckExecution.buffer_words m b cap na nb ->
  Mem.store Mint32 m b (if lane then 8 else 4) (Vint (Int.repr 32)) = Some marked ->
  BufferInterruptedGet.slot_stores b marked cut ->
  BufferInterruptedGet.marked_words cut b (if lane then na else 32) (if lane then 32 else nb)).
Check (BufferInterruptedGet.linked_marked_get_exits : forall program b m na nb k lane task,
  ProgramLink.linked = Some program -> BufferInterruptedGet.marked_words m b na nb ->
  exists cont, ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Callstate (Internal BufferInterruptedGet.linked_get) [Vptr b Ptrofs.zero; lane; task] k m)
    (Callstate BufferCheckExecution.marker_exit [Vint Int.one] cont m)).
Check (BufferInterruptedGet.linked_marked_put_exits : forall program b m na nb k task,
  ProgramLink.linked = Some program -> BufferInterruptedGet.marked_words m b na nb ->
  exists cont, ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Callstate (Internal BufferInterruptedGet.linked_put) [Vptr b Ptrofs.zero; task] k m)
    (Callstate BufferCheckExecution.marker_exit [Vint Int.one] cont m)).
Check (BufferInterruptedGet.marked_check_exits : forall program w pid p b raw m na nb k f args,
  ProgramLink.linked = Some program -> BufferInterruptedGet.buffer_attempt b f args ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (Callstate (Internal f) args k raw) ->
  import_shared (mapping w) raw = Some m -> BufferInterruptedGet.marked_words m b na nb ->
  exists before, MainMmap.linux_c_steps (globalenv program) pid w before /\
    schedule MmapGuard.linux_step (globalenv program) before pid (Exited Int.one)
      (update_life (exit_semantics w pid) pid p (Zombie (Int.repr 256)))).
Check (BufferInterruptedView.imported_interrupted_shift_exits : forall program w pid p b raw k f args
    m marked cut cap na nb (lane : bool) previous,
  ProgramLink.linked = Some program -> BufferInterruptedGet.buffer_attempt b f args ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (Callstate (Internal f) args k raw) ->
  BufferCheckExecution.buffer_words m b cap na nb ->
  Mem.store Mint32 m b (if lane then 8 else 4) (Vint (Int.repr 32)) = Some marked ->
  BufferInterruptedGet.slot_stores b marked cut ->
  12 <= Z.of_nat (length previous) ->
  export_shared (Some (shared_view b previous)) cut = Some (mapping w) ->
  Mem.range_perm raw b 0 (Z.of_nat (length previous)) Cur Writable ->
  exists before,
    MainMmap.linux_c_steps (globalenv program) pid w before /\
    schedule MmapGuard.linux_step (globalenv program) before pid (Exited Int.one)
      (update_life (exit_semantics w pid) pid p (Zombie (Int.repr 256)))).
"""
    if layer in ('buffer-execution', 'stage2'):
        text += r"""From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import BufferCheckExecution ProductionBufferGap ProductionBufferGet
  ProductionBufferRemove ProductionBufferScan ProductionSharedPath ProductionTaskImage.
Local Open Scope Z_scope.
Check (ProductionBufferRemove.mapped_remove : forall program k te m b n lane x cap na nb live i,
  ProgramLink.linked = Some program -> is_call_cont k -> scan_regs te b lane x (na+nb) i ->
  Buffer.buffer_ok cap na nb live -> Buffer.first_in_lane lane live i -> buffer_words m b cap na nb ->
  live_image m b live -> 784 <= n -> Mem.range_perm m b 0 784 Cur Writable ->
  let rest := remove_Znth i live in let a := reduced na lane false in let d := reduced nb lane true in
  exists after, Buffer.buffer_ok cap a d rest /\ buffer_words after b cap a d /\ live_image after b rest /\
    Mem.unchanged_on (away_from b 4 780) m after /\
    mapped_path (globalenv program) b n (queue_values rest) (get_copied k te m) (Returnstate (Vint Int.one) k after)).
"""
    return text


def selected_inputs(digests, graph):
    return {path: value for path, value in digests.items()
            if not path.endswith('.v') or Path(path).stem in graph}


def run_layer(args, base):
    roots = ROOTS[args.layer]
    for name in roots:
        if name not in prove.SOURCE_MODULES or not prove.THEOREMS.get(name):
            raise ProofError(f'Missing source or theorem registration for {name}')
    project, work = base / 'inputs', base / 'source'
    work.mkdir()
    snapshot = prove.input_manifest('source', project)
    if snapshot[WHITELIST] != WHITELIST_SHA256:
        raise ProofError('The seven-entry axiom whitelist changed')
    shutil.copyfile(prove.ROOT / SCRIPT, project / SCRIPT)
    snapshot[SCRIPT.as_posix()] = digest(project / SCRIPT)
    prove.check_coq(args, base)
    generator, env, flags = prove.toolchain(args, work)
    if {p.stem for p in (project / 'src').glob('*.c')} != set(prove.UNITS):
        raise ProofError('Production translation-unit set changed')
    driver = [generator, '-std=c18', '-fstruct-passing', '-normalize',
              '-Xpreprocessor', '-O2', '-D_DEFAULT_SOURCE', '-Iinclude']
    for unit in prove.UNITS:
        prove.generate_unit(args, work, project, unit, driver, env)
    for path in snapshot:
        if path.endswith('.v'):
            shutil.copyfile(project / path, work / Path(path).name)
    sources = sorted(p.name for p in work.glob('*.v'))
    dep = prove.run([args.coqdep, *flags, *sources], work / 'coqdep.log', cwd=work)
    graph = closure(dep.stdout, roots)
    print(f'{args.layer} requires {len(graph)} modules', flush=True)
    before = selected_inputs(snapshot, graph)
    save(base / 'input-digests.json', before)
    manifest = {
        'layer': args.layer,
        'inputs': before,
        'theorems': [f'{m}.{t}' for m in roots for t in prove.THEOREMS[m]],
        'dependencies': {m: sorted(deps) for m, deps in graph.items()},
        'sources': {f'{m}.v': digest(work / f'{m}.v') for m in graph},
    }
    if args.recheck:
        previous = json.loads((args.recheck / 'compiled.json').read_text(encoding='utf-8'))
        if not isinstance(previous, dict) or any(previous.get(k) != v for k, v in manifest.items()):
            raise ProofError('Recheck requires an identical layer, source snapshot and Clight')
        for name in graph:
            if digest(args.recheck / f'{name}.v') != manifest['sources'][f'{name}.v']:
                raise ProofError(f'Recheck source mismatch for {name}')
            shutil.copyfile(args.recheck / f'{name}.vo', work / f'{name}.vo')
    else:
        compile_graph(args, work, flags, graph)
    manifest['objects'] = {f'{m}.vo': digest(work / f'{m}.vo') for m in graph}
    if args.recheck and manifest != previous:
        raise ProofError('Recheck object hashes differ from the compilation manifest')
    save(work / 'compiled.json', manifest)
    checks = work / 'LayerTypes.v'
    checks.write_text(type_checks(args.layer), encoding='utf-8')
    prove.build_proofs(work, [checks], flags, args.coqc)
    log = work / 'dependencies.log'
    prove.run([args.coqchk, '-silent', '-o', *flags, *(f'SemFlow.{m}' for m in roots)], log, cwd=work)
    prove.check_context(log, None)
    prove.source_assumptions(work, flags, args.coqc, roots, project / WHITELIST)
    current = prove.input_manifest('source')
    current[SCRIPT.as_posix()] = digest(prove.ROOT / SCRIPT)
    if selected_inputs(current, graph) != before:
        raise ProofError('Layer inputs changed during this run')
    for key in ('sources', 'objects'):
        for path, expected in manifest[key].items():
            if digest(work / path) != expected:
                raise ProofError(f'{path} changed during this run')
    mode = 'recheck' if args.recheck else 'fresh build'
    print(f'PASS {args.layer} only ({mode}), recursive kernel and {len(manifest["theorems"])} theorem checks '
          f'[{work}]', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--layer', choices=ROOTS, required=True)
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--recheck', type=Path, help='previous source/ directory with compiled.json')
    parser.add_argument('--coqc', default='coqc')
    parser.add_argument('--coqdep', default='coqdep')
    parser.add_argument('--coqchk', default='coqchk')
    parser.add_argument('--compcert', type=Path)
    parser.add_argument('--vst', type=Path)
    parser.add_argument('--cc', default='gcc')
    parser.add_argument('--flags', default=shlex.join(prove.PINNED_FLAGS))
    parser.add_argument('--ldflags', default='')
    parser.add_argument('--ldlibs', default='')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    base = prove.ROOT / 'build/proof'
    base.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix=f'{args.layer}-', dir=base))
    print(f'Checking {args.layer} [{run}]', flush=True)
    try:
        run_layer(args, run)
    except (ProofError, OSError, ValueError) as error:
        print(f'FAIL {args.layer} layer: {error} [{run}]', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
