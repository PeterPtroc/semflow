From Coq Require Import ZArith Lia Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import TraceClight TraceRecordProof SysV.
From SemFlow Require Ipc.

Local Close Scope string_scope.

Definition unlock_diagnostic : list byte :=
  map (fun c => Byte.repr (Z.of_nat (Ascii.nat_of_ascii c)))
      (list_ascii_of_string "unlock after trace failure"%string).
Lemma unlock_diagnostic_literal : gvar_init v___stringlit_12 =
  map (fun c => Init_int8 (Int.repr (Byte.unsigned c))) (unlock_diagnostic ++ [Byte.zero]).
Proof. reflexivity. Qed.

(* Only the text and errno effects of stderr diagnostics are relevant here. *)
Definition perror_spec := DECLARE _perror
  WITH text : list byte, p : val, ep : val, e : int
  PRE [ tptr tuchar ] PROP () PARAMS (p)
    SEP (cstring Ers text p; errno_at ep e)
  POST [ tvoid ] EX e' : int, PROP () RETURN ()
    SEP (cstring Ers text p; errno_at ep e').

Inductive event_result sid i past : Z -> int -> list Ipc.Attempt -> bool -> Prop :=
| LockFailed e n : Ipc.final_result (-1) e ->
    event_result sid i past (-1) e (Ipc.after_apply sid lock_batch n (-1) e past) false
| RecordOverflow e n u eu m : trace_cap <= i -> Ipc.final_result u eu ->
    event_result sid i past (-1) (Int.repr 75)
      (Ipc.after_apply sid unlock_batch m u eu (Ipc.after_apply sid lock_batch n 0 e past)) false
| RecordStored e n u eu m : i < trace_cap -> Ipc.final_result u eu ->
    event_result sid i past u eu
      (Ipc.after_apply sid unlock_batch m u eu (Ipc.after_apply sid lock_batch n 0 e past)) true.

Definition semid_cell sid run := field_at Tsh t_run [StructField _semid] (Vint sid) run.
Definition completed_record p actor b j pid ev result na nb i gv (appended : bool) :=
  if appended then
    (trace_count p (i + 1) *
     record_slot p i actor (record_id j (gv ___stringlit_1)) pid ev result
       (kind_byte ev (record_kind j b)) na nb)%logic
  else (trace_count p i * uncommitted p i)%logic.

(* The callable contract checks control flow with access to the log memory.
   Establishing that the scheduled process holds these resources at the
   critical section is a separate process invariant. *)
Definition trace_event_spec := DECLARE _trace_event
  WITH sid : int, run : val, p : val, actor : val, b : bool, j : option LoggedTask, pid : int,
       ev : Z, result : int, na : Z, nb : Z, i : Z, ep : val, e : int, gv : globals,
       past : list Ipc.Attempt
  PRE [ tptr t_run, tint, tptr t_actor, tint, tptr t_task, tint ]
    PROP (0 <= i <= Int.max_unsigned; 0 <= ev <= 5; 0 <= na <= 32; 0 <= nb <= 32;
          match j with Some x => isptr (id_ptr x) | None => True end)
    PARAMS (run; vint ev; actor; Vint pid; task_param j; Vint result) GLOBALS (gv)
    SEP (semid_cell sid run; trace_count p i; uncommitted p i; errno_at ep e;
         fold_right_sepcon (fixed_inputs run p actor b j na nb gv);
         cstring Ers unlock_diagnostic (gv ___stringlit_12); Ipc.history past)
  POST [ tint ] EX r : Z, EX final_error : int, EX hist : list Ipc.Attempt, EX appended : bool,
    PROP (event_result sid i past r final_error hist appended) RETURN (vint r)
    SEP (semid_cell sid run; completed_record p actor b j pid ev result na nb i gv appended;
         errno_at ep final_error; fold_right_sepcon (fixed_inputs run p actor b j na nb gv);
         cstring Ers unlock_diagnostic (gv ___stringlit_12); Ipc.history hist).

Definition Gprog : funspecs :=
  ltac:(with_library prog [Ipc.lock_spec; Ipc.unlock_spec; trace_locked_spec;
    errno_spec; perror_spec; trace_event_spec]).

#[local] Instance ipc_to_trace : change_composite_env Ipc.CompSpecs CompSpecs.
Proof. make_cs_preserve Ipc.CompSpecs CompSpecs. Defined.

Lemma identical_errno ep e : Ipc.errno_at ep e = errno_at ep e.
Proof.
  unfold Ipc.errno_at, errno_at.
  pose proof (@data_at_change_composite Ipc.CompSpecs CompSpecs ipc_to_trace Tsh tint
    (Vint e) (Vint e) (JMeq_refl (Vint e)) eq_refl) as Same.
  now rewrite Same.
Qed.

Theorem body_trace_event : semax_body TraceRecordProof.Vprog Gprog f_trace_event trace_event_spec.
Proof.
  start_function.
  unfold semid_cell.
  forward.
  rewrite <- identical_errno.
  forward_call (sid, ep, e, past).
  Intros ret. destruct ret as [[r err] nr]. Intros. cbn [fst snd] in *.
  rewrite identical_errno.
  forward_if.
  - assert (r = -1) as Failed.
    { destruct H4 as [[-> | ->] _]; try reflexivity; discriminate. }
    subst r. forward.
    Exists (-1) err (Ipc.after_apply sid lock_batch nr (-1) err past) false.
    unfold completed_record, semid_cell, vint. entailer!. now constructor.
  - assert (r = 0) as Locked.
    { destruct H4 as [[-> | ->] _]; try reflexivity; exfalso; apply H5; reflexivity. }
    subst r. set (locked := Ipc.after_apply sid lock_batch nr 0 err past).
    forward_call (run, p, actor, b, j, pid, ev, result, na, nb, i, ep, err, gv).
    destruct (zlt i trace_cap) as [Space | Full].
    + repeat progress flatten_sepcon_in_SEP. unfold vint in *.
      forward_if.
      * discriminate.
      * forward. rewrite <- identical_errno.
        forward_call (sid, ep, err, locked).
        Intros ret. destruct ret as [[u eu] nu]. Intros. cbn [fst snd] in *.
        rewrite identical_errno. forward.
        Exists u eu (Ipc.after_apply sid unlock_batch nu u eu locked) true.
        unfold completed_record, semid_cell, vint, locked. entailer!. now constructor.
    + repeat progress flatten_sepcon_in_SEP. unfold vint in *.
      forward_if.
      * forward_call (ep, Int.repr 75).
        unfold errno_at. forward. fold (errno_at ep (Int.repr 75)).
        forward. rewrite <- identical_errno.
        forward_call (sid, ep, Int.repr 75, locked).
        Intros ret. destruct ret as [[u eu] nu]. Intros. cbn [fst snd] in *.
        rewrite identical_errno.
        set (unlocked := Ipc.after_apply sid unlock_batch nu u eu locked).
        forward_if (EX now : int,
          PROP () LOCAL (temp _saved (Vint (Int.repr 75)))
          SEP (trace_count p i; uncommitted p i; errno_at ep now;
               fold_right_sepcon (fixed_inputs run p actor b j na nb gv);
               Ipc.history unlocked; semid_cell sid run;
               cstring Ers unlock_diagnostic (gv ___stringlit_12))).
        -- forward_call (unlock_diagnostic, gv ___stringlit_12, ep, eu).
           Intros now. Exists now. unfold semid_cell. entailer!.
        -- forward. Exists eu. unfold semid_cell. entailer!.
        -- Intros now. forward_call (ep, now).
           unfold errno_at. forward. fold (errno_at ep (Int.repr 75)).
           forward.
           Exists (-1) (Int.repr 75) unlocked false.
           unfold completed_record, vint, unlocked, locked. entailer!.
           apply RecordOverflow; [lia | assumption].
      * exfalso. apply H6. reflexivity.
Qed.
