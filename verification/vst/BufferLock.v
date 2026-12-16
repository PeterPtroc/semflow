From Coq Require Import List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From VST.msl Require Import predicates_hered.
From compcert Require Import Maps.
From SemFlow Require Import ProcessCore ProcessMutex SysV.
From SemFlow Require Buffer BufferGet BufferClight.

#[local] Existing Instance Buffer.CompSpecs.
Local Open Scope logic.

(* The pool invariant is interpreted on the current backing bytes. It is
   joined with the selected process's private frame at the same step index.
   The successful semop returns with exactly this synchronized memory. *)
Theorem acquire_installs_resources w sid owner pid batch w' pr s synced pool frame P F :
  mutex_refines w sid owner -> acquire_batch batch ->
  clight_production_fragment w pid (SemopEnded batch Committed) w' ->
  Maps.PTree.get pid (processes w) = Some pr -> life pr = Running s ->
  import_shared (mapping w) (state_mem s) = Some (m_dry synced) ->
  sepalg.join pool frame (m_phi synced) -> app_pred P pool -> app_pred F frame ->
  owner = None /\ mutex_refines w' sid (Some pid) /\ mapping w' = mapping w /\
  app_pred (P * F)%logic (m_phi synced) /\
  exists k, Maps.PTree.get pid (processes w') =
    Some (process (parent_pid pr) (errno_cell pr) (Running (Clight.Returnstate (int_arg 0) k (m_dry synced)))).
Proof.
  intros Mutex Batch Step Present Live Imported Joined Pool Frame.
  destruct (mutex_acquire_simulates _ _ _ _ _ _ Mutex Batch Step) as (StartedFree & Held & Map).
  destruct (committed_semop_resumes_synced _ _ _ _ _ _ Step Present Live) as (k & mem & Imported' & Resumed).
  assert (mem = m_dry synced) as -> by congruence.
  split; [exact StartedFree |]. split; [exact Held |]. split; [exact Map |].
  split; [|now exists k]. exists pool, frame. auto.
Qed.

(* This is an instance of the verified body, with an arbitrary private
   caller frame. Both assertions come directly from the existing funspec. *)
Definition buffer_get_pre ts x := Pre_of_funspec (snd Buffer.get_spec) ts x.
Definition buffer_get_post ts x := Post_of_funspec (snd Buffer.get_spec) ts x.
Definition get_body_pre ts x rho :=
  close_precondition (map fst (fn_params BufferClight.f_buffer_get)) (buffer_get_pre ts x) rho *
    stackframe_of BufferClight.f_buffer_get rho.
Definition get_body_post ts x :=
  frame_ret_assert (function_body_ret_assert tbool (buffer_get_post ts x)) (stackframe_of BufferClight.f_buffer_get).

Theorem buffer_get_verified_with_frame {Espec : OracleKind} ts x F :
  semax (func_tycontext BufferClight.f_buffer_get Buffer.Vprog Buffer.Gprog nil)
    (fun rho => get_body_pre ts x rho * F) (fn_body BufferClight.f_buffer_get)
    (frame_ret_assert (get_body_post ts x) (fun _ => F)).
Proof.
  apply semax_frame.
  - intros ? ? _. reflexivity.
  - exact ((proj2 (proj2 BufferGet.body_buffer_get)) Espec ts x).
Qed.

(* Compatibility specimen for the consumer's GET acquisition. The VST
   triple is for the generated buffer translation unit. The separate
   caller-side obligations are evaluating the call operands and building
   its argument environment and callee stack. *)
Theorem begin_get_resources_use_verified_buffer {Espec : OracleKind}
    w sid owner pid lane w' pr s synced pool frame ts x args P C F :
  mutex_refines w sid owner ->
  clight_production_fragment w pid (SemopEnded (begin_get_batch lane) Committed) w' ->
  Maps.PTree.get pid (processes w) = Some pr -> life pr = Running s ->
  import_shared (mapping w) (state_mem s) = Some (m_dry synced) ->
  sepalg.join pool frame (m_phi synced) ->
  app_pred P pool -> app_pred (C * F)%logic frame ->
  (P * C |-- buffer_get_pre ts x args)%logic ->
  owner = None /\ mutex_refines w' sid (Some pid) /\ mapping w' = mapping w /\
  app_pred (buffer_get_pre ts x args * F)%logic (m_phi synced) /\
  (exists k, Maps.PTree.get pid (processes w') =
    Some (process (parent_pid pr) (errno_cell pr) (Running (Clight.Returnstate (int_arg 0) k (m_dry synced))))) /\
  semax (func_tycontext BufferClight.f_buffer_get Buffer.Vprog Buffer.Gprog nil)
    (fun rho => get_body_pre ts x rho * F) (fn_body BufferClight.f_buffer_get)
    (frame_ret_assert (get_body_post ts x) (fun _ => F)).
Proof.
  intros Mutex Step Present Live Imported Joined Pool Frame BuildPre.
  destruct (acquire_installs_resources _ _ _ _ _ _ _ _ _ _ _ _ _ Mutex (AcquireGet lane)
    Step Present Live Imported Joined Pool Frame) as (Free & Held & Map & Owned & Resume).
  split; [exact Free |]. split; [exact Held |]. split; [exact Map |].
  split.
  - rewrite <- sepcon_assoc in Owned.
    destruct Owned as (body & rest & Parts & Pre & FrameAt).
    exists body, rest. split; [exact Parts |]. split; [exact (BuildPre _ Pre) | exact FrameAt].
  - split; [exact Resume | apply buffer_get_verified_with_frame].
Qed.
