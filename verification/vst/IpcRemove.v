From Coq Require Import Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_extspec.
From SemFlow Require Import IpcClight Ipc Protocol.
From SemFlow Require ProcessCore.

#[local] Existing Instance Ipc.CompSpecs.
Local Close Scope string_scope.

Definition set_at (state : option (int * Semaphores)) := has_ext state.
Definition removal_reply (r : Z) := r = 0 \/ r = -1.
Definition removal_state (sid : int) (values : Semaphores) r := if Z.eq_dec r 0 then None else Some (sid, values).
Definition ord r := Vint (Int.repr r).

(* IPC_RMID uses exactly the fixed arguments of the variadic libc declaration. *)
Definition semctl_remove_spec : ident * funspec :=
  (_semctl,
   NDmk_funspec ([tint; tint; tint], tint)
     {| cc_vararg := Some 3; cc_unproto := false; cc_structret := false |}
     (int * Semaphores * val * int)
     (fun '(sid, values, ep, old) =>
       PROP () PARAMS (Vint sid; ord 0; ord 0) GLOBALS ()
       SEP (set_at (Some (sid, values)); errno_at ep old))%argsassert
     (fun '(sid, values, ep, _) =>
       EX r : Z, EX e : int, PROP (removal_reply r) RETURN (ord r)
       SEP (set_at (removal_state sid values r); errno_at ep e))).

Definition ipc_remove_spec := DECLARE _ipc_remove
  WITH sid : int, values : Semaphores, ep : val, old : int
  PRE [ tint ] PROP () PARAMS (Vint sid)
    SEP (set_at (Some (sid, values)); errno_at ep old)
  POST [ tint ] EX r : Z, EX e : int, PROP (removal_reply r) RETURN (ord r)
    SEP (set_at (removal_state sid values r); errno_at ep e).

Definition Gprog : funspecs := ltac:(with_library prog [semctl_remove_spec; ipc_remove_spec]).

Theorem body_ipc_remove : semax_body Vprog Gprog f_ipc_remove ipc_remove_spec.
Proof.
  start_function. forward_call (sid, values, ep, old).
  Intros reply. destruct reply as [r e]. Intros. cbn [fst snd] in *.
  forward. Exists r e. entailer!.
Qed.

Theorem semctl_remove_matches_core transition ge self pr host sid values sg args cc k m op l host' :
  ProcessCore.semaphore_set host = Some (sid, values) ->
  ProcessCore.reduce transition ge self pr host
    (ProcessCore.syscall "semctl"%string sg args tint cc [Vint sid; ord 0; ord 0] k m) op l host' ->
  exists r m', removal_reply r /\ l = ProcessCore.Running (Clight.Returnstate (ord r) k m') /\
    ProcessCore.semaphore_set host' = removal_state sid values r /\
    (r = 0 -> op = ProcessCore.SemaphoreRemoved /\ m' = m /\ ProcessCore.adjustments host' = Maps.PTree.empty Semaphores) /\
    (r = -1 -> op = ProcessCore.SemaphoreCallFailed /\ host' = host /\
               exists e, ProcessCore.set_errno pr m e = Some m').
Proof.
  intros Live Step. inversion Step; subst; cbn [ProcessCore.local_c_state] in *; try contradiction.
  - exists 0, m. split; [now left |]. split; [reflexivity |]. split; [reflexivity |].
    split; [intros _; repeat split; reflexivity | intro Bad; exfalso; lia].
  - exists (-1), m'. split; [now right |]. split; [reflexivity |]. split; [exact Live |].
    split; [intro Bad; exfalso; lia | intros _; repeat split; eauto].
Qed.
