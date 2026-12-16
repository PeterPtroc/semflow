From VST.floyd Require Import proofauto.
From compcert Require Import Clight.
From SemFlow Require Import ProductionWorkerIdentity WorkerClight.
From SemFlow Require ProgramLink WorkerGet.

Local Notation scoped := (ProgramLink.renamed_global WorkerClight.prog (ProgramLink.ceiling ProgramLink.units) 6).
Definition produce_code := ProgramLink.rename_func scoped f_produce.

Lemma linked_dispatch : match ProgramLink.linked with Some program =>
    let ge := globalenv program in
    (exists fn, Genv.find_symbol ge _getpid = Some fn /\ Genv.find_funct_ptr ge fn = Some getpid_external) /\
    (exists fn, Genv.find_symbol ge (scoped _produce) = Some fn /\ Genv.find_funct_ptr ge fn = Some (Ctypes.Internal produce_code)) /\
    (exists fn, Genv.find_symbol ge (scoped _consume) = Some fn /\ Genv.find_funct_ptr ge fn = Some (Ctypes.Internal WorkerGet.consume_code))
  | None => False end.
Proof. vm_compute. split; [|split]; eexists; split; reflexivity. Qed.
