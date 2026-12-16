From Coq Require Import Bool Strings.String List ZArith.
From compcert Require Import AST Clight Globalenvs Integers Memory Values.
From SemFlow Require Import ProductionExecution ProductionReaderLiterals ProductionTraceStorage
  ProductionDiagnostics MainClight MainMmap.
From SemFlow Require ConfigLibc ConfigWords ProductionStoredLiteral ProgramLink.
Import ListNotations.

Definition main_texts :=
  [(___stringlit_4, ConfigWords.bytes "initialize output"%string);
   (___stringlit_5, literal_bytes InputOutputAlias);
   (___stringlit_6, literal_bytes OutputNotRegular);
   (___stringlit_7, ConfigWords.bytes "stat output"%string);
   (___stringlit_8, ConfigWords.bytes "close output"%string);
   (___stringlit_9, ConfigWords.bytes "kill child"%string);
   (___stringlit_10, ConfigWords.bytes "waitpid during cleanup"%string);
   (___stringlit_11, ConfigWords.bytes "trace REAP during cleanup"%string);
   (___stringlit_12, ConfigWords.bytes "fork"%string);
   (___stringlit_13, ConfigWords.bytes "%s: %s"%string ++ newline);
   (___stringlit_14, ConfigWords.bytes "waitpid"%string);
   (___stringlit_15, literal_bytes UnknownChild);
   (___stringlit_16, ConfigWords.bytes "trace REAP"%string);
   (___stringlit_17, ConfigWords.bytes "%s exited with status %d"%string ++ newline);
   (___stringlit_18, ConfigWords.bytes "publish closure"%string);
   (___stringlit_19, ConfigWords.bytes "usage: %s input.txt output.csv"%string ++ newline);
   (___stringlit_20, ConfigWords.bytes "configure SIGCHLD"%string);
   (___stringlit_21, ConfigWords.bytes "mmap"%string);
   (___stringlit_22, ConfigWords.bytes "initialize semaphores"%string);
   (___stringlit_23, ConfigWords.bytes "remove semaphores"%string);
   (___stringlit_24, ConfigWords.bytes "write output"%string);
   (___stringlit_25, ConfigWords.bytes "munmap"%string)].
Local Lemma checked : match ProgramLink.linked with Some p =>
  forallb (fun entry => ProductionReaderLiterals.reader_literal_initialized p
    (main_rename (fst entry),snd entry)) main_texts = true | None => False end.
Proof. vm_compute. reflexivity. Qed.
Local Lemma listed : forall id xs, In (id,xs) main_texts -> In (main_rename id) trace_ids.
Proof.
  intros id xs InList. apply in_or_app. right. apply in_or_app. left. apply in_map.
  change (In id (map fst main_texts)). exact (in_map fst _ _ InList).
Qed.
Definition text_block p id := reader_literal_block p (main_rename id).
Definition text_ptr p id := Vptr (text_block p id) Ptrofs.zero.
Theorem main_literal p ep m id xs : ProgramLink.linked = Some p -> trace_image p ep m ->
  In (id,xs) main_texts ->
  Genv.find_symbol (globalenv p) (main_rename id) = Some (text_block p id) /\
  ConfigLibc.dry_cstring m (text_ptr p id) xs /\
  Mem.valid_block m (text_block p id) /\
  (forall eb eo, ep = Vptr eb eo -> text_block p id <> eb).
Proof.
  intros Link Image Listed. pose proof checked as Facts. rewrite Link in Facts.
  pose proof (listed _ _ Listed) as InList.
  destruct (ProductionStoredLiteral.stored_literal _ _ _ _ _ Image InList
    (proj1 (forallb_forall _ _) Facts _ Listed)) as [Symbol String].
  destruct (proj2 Image _ InList) as (_ & Valid & Apart & _).
  exact (conj Symbol (conj String (conj Valid Apart))).
Qed.
