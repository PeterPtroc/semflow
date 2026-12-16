From VST.floyd Require Import proofauto VSU.
From SemFlow Require Import BufferClight Buffer BufferGet BufferPut BufferUnit ProgramLink.
From SemFlow Require WorkerClight.

#[local] Existing Instance Buffer.CompSpecs.

Definition buffer_qp := ltac:(QPprog BufferClight.prog).
Definition buffer_public_specs : funspecs := [init_spec; put_spec; get_spec].

Theorem buffer_verified_software_unit {Espec : OracleKind} :
  @VSU Espec [] [] buffer_qp buffer_public_specs (InitGPred (Vardefs buffer_qp)).
Proof.
  unfold buffer_qp, buffer_public_specs.
  mkVSU BufferClight.prog Gprog.
  - solve_SF_internal body_size.
  - solve_SF_internal body_check.
  - solve_SF_internal body_init.
  - solve_SF_internal body_task_copy.
  - solve_SF_internal body_buffer_put.
  - solve_SF_internal body_buffer_get.
Qed.

#[local] Instance worker_cs : compspecs. make_compspecs WorkerClight.prog. Defined.
Definition buffer_scoped := scope_private (ceiling units) 1 BufferClight.prog.
Definition worker_scoped := scope_private (ceiling units) 6 WorkerClight.prog.
Definition buffer_qp_scoped := @QPprog Buffer.CompSpecs buffer_scoped.
Definition worker_qp_scoped := @QPprog worker_cs worker_scoped.

(* Compare the resolved exports against the existing six-unit link. *)
Theorem scoped_buffer_worker_link_matches_production :
  match QPlink_progs buffer_qp_scoped worker_qp_scoped, linked with
  | Errors.OK qp, Some program =>
      forall id, In id (map fst buffer_public_specs) ->
        Maps.PTree.get id (QP.prog_defs qp) = Maps.PTree.get id (prog_defmap program)
  | _, _ => False
  end.
Proof.
  vm_compute. intros id [<- | [<- | [<- | []]]]; reflexivity.
Qed.

Theorem scoped_buffer_worker_match_imports :
  Fundefs_match buffer_qp_scoped worker_qp_scoped [] [put_spec; get_spec].
Proof. apply compute_FDM_e. vm_compute. reflexivity. Qed.
