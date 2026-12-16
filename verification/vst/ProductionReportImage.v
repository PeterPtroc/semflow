From Coq Require Import List Strings.String ZArith.
From compcert Require Import AST Clight Globalenvs Integers Maps Memory Values.
From SemFlow Require Import MainClight MainMmap ProductionDiagnostics ProductionDiagnosticFrame ProductionExecution StartupWrites.
From SemFlow Require ConfigLibc ConfigWords MainClose.
Import ListNotations.
Local Close Scope string_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition worker_format := ConfigWords.bytes "%s: %s"%string ++ newline.

Definition report_image program call run b cell stream fmt original :=
  Genv.find_symbol (globalenv program) _stderr = Some cell /\
  Genv.find_symbol (globalenv program) (main_rename ___stringlit_13) = Some fmt /\
  current_channel (at_state run O) = Some (root_pid call,ptr stream) /\
  stream <> b /\ cell <> b /\ fmt <> b /\
  Mem.load Mptr original cell 0 = Some (ptr stream) /\ Mem.valid_pointer original stream 0 = true /\
  ConfigLibc.dry_cstring original (ptr fmt) worker_format.

(* Before fork the three blocks carry the same contents as at mmap.
   Their separation from errno and the active stack is needed only by
   executions in which a failure can trigger diagnostics. *)
Definition report_frame program call run ep b m avoid :=
  failure_seen run ->
  exists cell stream fmt original, report_image program call run b cell stream fmt original /\
    forall a, a = cell \/ a = stream \/ a = fmt ->
      Mem.valid_block m a /\ (forall pos, ep <> Vptr a pos) /\
      ~ In a avoid /\ Mem.unchanged_on (fun x _ => x = a) original m.

Definition mapping_report program call run ep (le : env) m :=
  forall rb b, PTree.get _run le = Some (rb,MainClose.t_run) -> ~ Mem.valid_block m b ->
    report_frame program call run ep b m [rb;b].

Lemma forward_report program call run ep b m after avoid targets next :
  report_frame program call run ep b m avoid -> writes_only targets m after ->
  (forall a, Mem.valid_block m a -> ~ In a avoid -> ~ In a targets /\ ~ In a next) ->
  report_frame program call run ep b after next.
Proof.
  intros Frame Writes Apart Failed.
  destruct (Frame Failed) as (cell & stream & fmt & original & Image & Safe).
  exists cell,stream,fmt,original. split; [exact Image|]. intros a Which.
  destruct (Safe _ Which) as (V & E & N & Old). destruct (Apart _ V N) as (X & Y).
  pose proof (Writes a V X) as Keep.
  exact (conj (Mem.valid_block_unchanged_on _ _ _ _ Keep V)
    (conj E (conj Y (Mem.unchanged_on_trans _ _ _ _ Old Keep)))).
Qed.
