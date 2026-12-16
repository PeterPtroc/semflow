From VST.floyd Require Import proofauto.
From SemFlow Require Import BufferClight Buffer BufferPut BufferGet.

Definition buffer_internal_functions :=
  filter (fun d => match snd d with Internal _ => true | External _ _ _ _ => false end)
         (prog_funct prog).
Definition buffer_internal_specs := [size_spec; check_spec; init_spec; task_copy_spec; put_spec; get_spec].

Theorem buffer_translation_unit :
  forall Espec : OracleKind,
    @semax_func Espec Vprog Gprog CompSpecs (Genv.globalenv prog) buffer_internal_functions buffer_internal_specs.
Proof.
  intros Espec.
  semax_func_cons body_size.
  semax_func_cons body_check.
  semax_func_cons body_init.
  semax_func_cons body_task_copy.
  semax_func_cons body_buffer_put.
  semax_func_cons body_buffer_get.
Qed.
