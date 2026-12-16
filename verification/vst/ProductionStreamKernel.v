From Coq Require Import List ZArith.
From compcert Require Import AST Ctypes Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev ProductionExecution ProductionStreamStack
  ProductionStreamHeap ProductionStreamReader ProductionStreamExternal ProductionSoloSafety ProductionSingleProcessSafety.
From SemFlow Require MmapGuard ProductionDiagnostics ProductionClockFrame.

Local Lemma reduced b ge pid p w st op l w' :
  reduce MmapGuard.linux_step ge pid p w st op l w' -> held b st ->
  match l with Running after => held b after | Zombie _ => True end.
Proof.
  destruct 1; intro Keep; try exact I; try exact Keep;
    try solve [match goal with S : MmapGuard.linux_step _ _ _ |- _ => destruct S; [eapply ordinary_preserves_stream; eassumption|exact Keep] end];
    destruct Keep as [L Stack]; split; try exact Stack; try exact L;
    try solve [eapply after_store; [eassumption|exact L]];
    try solve [eapply Mem.perm_storebytes_1; [eassumption|]; eapply Mem.perm_alloc_1; eassumption].
  destruct result; unfold errno_after_semop in *; intuition subst; try assumption;
    (eapply after_store; [eassumption|exact L]).
Qed.
Local Lemma internal b ge pid w kind next ids : mapping w = None ->
  schedule MmapGuard.linux_step ge w pid kind next -> protected b pid w ids -> protected b pid next ids.
Proof.
  intros Map Step. destruct Step as [w w' pid p st m op l view At Life Import Step Export].
  rewrite Map in Import. injection Import as <-.
  replace (with_mem st (state_mem st)) with st in Step by (destruct st;reflexivity).
  intro Before. destruct (Before _ _ At Life) as [L Heap]. pose proof (reduced _ _ _ _ _ _ _ _ _ Step L) as R.
  destruct l; [apply publish; exact (conj R Heap)|].
  intros q st' Found Live. cbn [update_life replace_processes processes] in Found. rewrite PTree.gss in Found.
  injection Found as <-. discriminate Live.
Qed.
Local Lemma wake_live b p req time m kind after : wake_sleep p req time m kind after ->
  live b m -> frames b (continuation req) -> held b after.
Proof.
  destruct 1; intros L K; (split; [|exact K]); try exact L; eapply after_store; [eassumption| |eassumption|exact L].
  match goal with W : write_timespec _ _ _ _ = _ |- _ =>
    unfold write_timespec in W; destruct Mem.storev eqn:S in W; [|discriminate W];
    eapply after_store; [exact W|]; eapply after_store; eassumption end.
Qed.
Local Lemma writer_live b p fd out st result after bytes : regular_file_writev p fd out st result after bytes ->
  held b st -> held b after.
Proof.
  destruct 1 as [sg args ret cc table offset count k m m' vectors result return_value out' _ _ Transfer].
  destruct Transfer; intros [L K]; (split; [|exact K]); try exact L; eapply after_store; eassumption.
Qed.
Theorem step_preserves_stream b points program call s event s' :
  production_step program (ProductionDiagnostics.linux_integration points) s event s' ->
  mapping (host_of s) = None -> only_root_process call s -> solo_requests s ->
  stream_at b (root_pid call) s -> stream_at b (root_pid call) s'.
Proof.
  intros Step Map Only Sleep Guard.
  pose proof (fun who => ProductionSoloSafety.solo_actor _ _ _ _ _ _ who Only Step) as Actor.
  destruct Step as [s timed next Timed |s out next out' reply Active Step|
    s s' pid reply p ef args ret cc operands k m Found Running Idle Clock External|
    s pid p st Queued Other Found Parent Running].
  - rewrite (ProductionClockFrame.runtime_for_unmapped _ _ Map) in Timed.
    remember (runtime s) as rt eqn:Runtime in Timed.
    destruct Timed as [w now rs future Later | w now rs kind who after Free Step |
      w now rs who proc st memory req Free Present Running Import Enter |
      w now rs who proc st memory req wake after view Ticket Present Running Import Wake Export];
      assert (Original : w = host_of s) by (unfold host_of; now rewrite <- Runtime); subst w; try exact Guard.
    + destruct Step as (linked & Link & Step).
      rewrite <- (Actor who eq_refl) in Guard |- *.
      exact (internal _ _ _ _ _ _ _ Map Step Guard).
    + assert (Eq : who = root_pid call) by (eapply Only; exact Present). subst who.
      destruct (Sleep (root_pid call) req ltac:(rewrite <- Runtime; exact Ticket)) as (q & source & imported & At & Live & Read & Request).
      assert (q = proc) as -> by (pose proof (eq_trans (eq_sym At) Present) as Eq; now injection Eq).
      rewrite Running in Live. injection Live as <-. rewrite Map in Import. injection Import as <-.
      rewrite Map in Read. injection Read as <-. replace (with_mem st (state_mem st)) with st in Request by (destruct st;reflexivity).
      destruct (Guard _ _ Present Running) as [L Heap]. apply publish. split; [|exact Heap].
      eapply wake_live; [exact Wake| |]; inversion Request; subst; exact (proj1 L) || exact (proj2 L).
  - rewrite (ProductionClockFrame.runtime_for_unmapped _ _ Map) in Step.
    inversion Step; subst.
    match goal with R : timed_host _ _ _ = runtime s |- _ =>
      let Eq := fresh in pose proof (f_equal timed_process_host R) as Eq; cbn in Eq; fold (host_of s) in Eq; subst end.
    match goal with P : PTree.get _ (processes (host_of s)) = Some ?p, Life : life ?p = Running ?st,
      I : import_shared _ _ = _, Write : regular_file_writev _ _ _ _ _ _ _ |- _ =>
      pose proof (Only _ _ P) as Eq; rewrite <- Eq in Guard |- *; destruct (Guard _ _ P Life) as [L Heap];
      rewrite Map in I; injection I as <-; replace (with_mem st (state_mem st)) with st in Write by (destruct st;reflexivity);
      pose proof (writer_live _ _ _ _ _ _ _ _ Write L) as Result end.
    unfold project_output,write_output_bytes. destruct (aliased_paths _); apply publish; exact (conj Result Heap).
  - rewrite <- (Only _ _ Found) in Guard |- *. exact (external_preserves_stream _ _ _ _ _ _ _ Map External Guard).
  - rewrite <- (Only _ _ Found). intros q st' At Life. cbn [deliver_sigkill host_of runtime merge_runtime host_mapping timed_process_host update_life replace_processes processes] in At.
    rewrite PTree.gss in At. injection At as <-. discriminate Life.
Qed.
