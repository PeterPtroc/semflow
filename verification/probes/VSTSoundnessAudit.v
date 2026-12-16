(* Optional dependency probe for the installed VST 2.15 soundness route.
   Source proofs are checked with the allowlist in vst/axioms.txt. *)
From Coq Require Import Classical_Prop.
From compcert Require Import Clight Maps.
From VST.floyd Require Import proofauto VSU SeparationLogicAsLogicSoundness.
From VST.veric Require Import SeparationLogicSoundness.
From VST.veric Require SequentialClight SequentialClight2 semax_call semax_prog.
From SemFlow Require BufferUnit BufferVSU ConfigClight ConfigNumber ConfigReadEndStep ProgramLink.
From SemFlow Require WorkerClight WorkerDelay.

Module ExposedSoundness := DeepEmbeddedSoundness VericDef VericMinimumSeparationLogic VericSound.

(* The directly applied functor exposes the lemma. Its input belongs to
   the new module, while proofauto uses MainTheorem's sealed interface. *)
Check ExposedSoundness.semax_body_sound.
Fail Check (@ExposedSoundness.semax_body_sound WorkerDelay.Vprog WorkerDelay.Gprog
  WorkerDelay.CompSpecs WorkerClight.f_delay_ms WorkerDelay.delay_spec WorkerDelay.body_delay_ms).

(* The production private name is scoped at the program level. The ordinary
   body of number itself names only a local variable and public externals. *)
Theorem linked_number_vst_body :
  exists program,
    ProgramLink.linked = Some program /\
    PTree.get (ConfigReadEndStep.config_global ConfigClight._number) (prog_defmap program) =
      Some (Gfun (Ctypes.Internal ConfigClight.f_number)) /\
    @semax_body ConfigNumber.Vprog ConfigNumber.Gprog ConfigNumber.CompSpecs
      ConfigClight.f_number ConfigNumber.number_spec.
Proof.
  destruct ProgramLink.linked_exists as [program Linked]. exists program. split; [exact Linked |].
  split.
  - assert (option_map
      (fun p : Clight.program => PTree.get (ConfigReadEndStep.config_global ConfigClight._number) (prog_defmap p))
      ProgramLink.linked = Some (Some (Gfun (Ctypes.Internal ConfigClight.f_number)))) as Symbol
      by (vm_compute; reflexivity).
    rewrite Linked in Symbol. now injection Symbol.
  - exact ConfigNumber.body_number.
Qed.

Print Assumptions ConfigNumber.body_number.
Print Assumptions linked_number_vst_body.
Print Assumptions BufferUnit.buffer_translation_unit.
Print Assumptions BufferVSU.buffer_verified_software_unit.
Print Assumptions WholeComponent_semax_prog.
Print Assumptions semax_prog.semax_prog_entry_point.
Print Assumptions MainTheorem.CSHL_Sound.semax_prog_rule.
Print Assumptions SequentialClight.whole_program_sequential_safety_ext.
Print Assumptions SequentialClight2.whole_program_sequential_safety.
Print Assumptions SequentialClight2.juicy_dry_ext_spec.
Print Assumptions SequentialClight2.juicy_dry_ext_spec_make.
Print Assumptions semax_call.eval_exprlist_relate.
Print Assumptions ExposedSoundness.semax_body_sound.
Print Assumptions Classical_Prop.proof_irrelevance.
