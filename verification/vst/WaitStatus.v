From Coq Require Import ZArith Lia.
From compcert Require Import Integers Zbits Maps.
From SemFlow Require Import ProcessCore.
Local Open Scope Z_scope.

(* Linux waitpid, options 0, on a child of this parent. A terminal wait
   status encodes either the low byte of _exit's argument or a fatal signal. *)
Inductive Termination := ExitedWith (code : int) | KilledBy (signal : Z) (core_dumped : bool).
Definition valid_termination why :=
  match why with ExitedWith _ => True | KilledBy sig _ => 1 <= sig <= 64 end.
Definition wait_word why :=
  match why with
  | ExitedWith code => ProcessCore.encoded_exit_status code
  | KilledBy signal core_dumped => Int.repr (signal + if core_dumped then 128 else 0)
  end.
Definition report_code why :=
  match why with
  | ExitedWith code => Int.and code (Int.repr 255)
  | KilledBy signal _ => Int.repr (-signal)
  end.

Definition linux_status_code raw :=
  if Int.eq (Int.and raw (Int.repr 127)) Int.zero
  then Int.shr (Int.and raw (Int.repr 65280)) (Int.repr 8)
  else Int.neg (Int.and raw (Int.repr 127)).

Lemma mask_exit_width code : 0 <= Int.unsigned (Int.and code (Int.repr 255)) < 256.
Proof.
  unfold Int.and. change (Int.unsigned (Int.repr 255)) with (Z.ones 8).
  rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  pose proof (Z.mod_pos_bound (Int.unsigned code) 256 ltac:(lia)) as Bounds.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). exact Bounds.
Qed.

Lemma word_normal_unsigned code :
  Int.unsigned (wait_word (ExitedWith code)) = Int.unsigned (report_code (ExitedWith code)) * 256.
Proof.
  change (Int.unsigned (Int.shl (Int.and code (Int.repr 255)) (Int.repr 8)) =
          Int.unsigned (Int.and code (Int.repr 255)) * 256).
  pose proof (mask_exit_width code) as Bound.
  rewrite Int.shl_mul_two_p. change (two_p (Int.unsigned (Int.repr 8))) with 256.
  unfold Int.mul. change (Int.unsigned (Int.repr 256)) with 256.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). reflexivity.
Qed.

Lemma signal_mask signal dumped : 1 <= signal <= 64 ->
  Int.and (wait_word (KilledBy signal dumped)) (Int.repr 127) = Int.repr signal.
Proof.
  intros Bound. unfold Int.and. change (Int.unsigned (Int.repr 127)) with (Z.ones 7).
  rewrite Z.land_ones by lia.
  change (Int.repr (Int.unsigned (Int.repr (signal + if dumped then 128 else 0)) mod 128) = Int.repr signal).
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; destruct dumped; lia).
  f_equal. destruct dumped.
  - replace (signal + 128) with (signal + 1 * 128) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small; lia.
  - rewrite Z.add_0_r. apply Z.mod_small; lia.
Qed.

Theorem linux_status_decodes why : valid_termination why -> linux_status_code (wait_word why) = report_code why.
Proof.
  destruct why as [code | signal dumped]; intro Valid.
  - unfold linux_status_code.
    pose proof (mask_exit_width code) as Bound.
    assert (Int.and (wait_word (ExitedWith code)) (Int.repr 127) = Int.zero) as Low.
    { unfold Int.and. rewrite word_normal_unsigned.
      change (Int.unsigned (Int.repr 127)) with (Z.ones 7). rewrite Z.land_ones by lia.
      change (2 ^ 7) with 128. replace (Int.unsigned (report_code (ExitedWith code)) * 256)
        with ((Int.unsigned (report_code (ExitedWith code)) * 2) * 128) by lia.
      now rewrite Z.mod_mul. }
    rewrite Low, Int.eq_true.
    assert (Int.and (wait_word (ExitedWith code)) (Int.repr 65280) = wait_word (ExitedWith code)) as High.
    { unfold Int.and at 1. rewrite word_normal_unsigned.
      change (Int.unsigned (Int.repr 65280)) with (Z.shiftl (Z.ones 8) 8).
      replace (Int.unsigned (report_code (ExitedWith code)) * 256)
        with (Z.shiftl (Int.unsigned (report_code (ExitedWith code))) 8)
        by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
      rewrite <- Z.shiftl_land. rewrite Z.land_ones by lia.
      change (2 ^ 8) with 256. rewrite Z.mod_small by exact Bound.
      rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
      rewrite <- word_normal_unsigned. apply Int.repr_unsigned. }
    rewrite High, Int.shr_div_two_p, Int.signed_eq_unsigned.
    + rewrite word_normal_unsigned. change (two_p (Int.unsigned (Int.repr 8))) with 256.
      rewrite Z.div_mul by lia. apply Int.repr_unsigned.
    + rewrite word_normal_unsigned. cbn [report_code]. change Int.max_signed with 2147483647. lia.
  - cbn [valid_termination] in Valid. unfold linux_status_code. rewrite signal_mask by exact Valid.
    rewrite Int.eq_false.
    + cbn [report_code]. apply Int.neg_repr.
    + intro Bad. apply (f_equal Int.unsigned) in Bad.
      rewrite Int.unsigned_repr, Int.unsigned_zero in Bad by (change Int.max_unsigned with 4294967295; lia).
      lia.
Qed.

(* ProcessCore creates zombies only via _exit. The signal word above describes
   the ABI used by the C handler for future signal-delivery transitions. *)
Definition normal_zombies w :=
  forall pid p raw, PTree.get pid (processes w) = Some p ->
    life p = Zombie raw -> exists code, raw = wait_word (ExitedWith code).

Theorem no_zombies_have_normal_words w :
  (forall pid p, PTree.get pid (processes w) = Some p -> exists s, life p = Running s) -> normal_zombies w.
Proof.
  intros RunningOnly pid p raw Present ZombieLife.
  destruct (RunningOnly _ _ Present) as [s RunningLife]. congruence.
Qed.

Lemma reduction_preserves_normal_zombies transition ge pid p w s event l w' :
  reduce transition ge pid p w s event l w' -> normal_zombies w -> normal_zombies w'.
Proof.
  intros R Old query proc raw Present Terminal. inversion R; subst;
    try solve [eapply Old; eassumption].
  - cbn [after_fork processes] in Present.
    destruct (Pos.eq_dec query child) as [-> | Other].
    + rewrite PTree.gss in Present. inversion Present; subst. discriminate.
    + rewrite PTree.gso in Present by exact Other. exact (Old query proc raw Present Terminal).
  - cbn [after_reap replace_processes processes] in Present.
    destruct (Pos.eq_dec query child) as [-> | Other].
    + rewrite PTree.grs in Present. discriminate.
    + rewrite PTree.gro in Present by exact Other. exact (Old query proc raw Present Terminal).
Qed.

Lemma reduction_exit_word transition ge pid p w s event raw w' :
  reduce transition ge pid p w s event (Zombie raw) w' ->
  exists code, raw = wait_word (ExitedWith code).
Proof. intro R. inversion R; subst; eexists; reflexivity. Qed.

Theorem fragment_preserves_normal_zombies transition w pid event w' :
  production_fragment_step transition w pid event w' -> normal_zombies w -> normal_zombies w'.
Proof.
  intros [pr [_ S]] Old query proc raw Present Terminal.
  inversion S as [before reduced actor snapshot original synced op l region Found Active Import R Export]; subst.
  cbn [update_life replace_processes processes] in Present.
  destruct (Pos.eq_dec query pid) as [-> | Other].
  - rewrite PTree.gss in Present. inversion Present; subst proc.
    cbn [life] in Terminal. subst l. eapply reduction_exit_word; eassumption.
  - rewrite PTree.gso in Present by exact Other.
    eapply (reduction_preserves_normal_zombies _ _ _ _ _ _ _ _ _ R Old); eassumption.
Qed.

Theorem fragment_reaped_status_is_real transition w pid child raw w' :
  production_fragment_step transition w pid (Reaped child raw) w' -> normal_zombies w ->
  PTree.get child (processes w') = None /\
  exists code, raw = wait_word (ExitedWith code) /\
    linux_status_code raw = report_code (ExitedWith code).
Proof.
  intros [pr [_ S]] Old. inversion S; subst.
  match goal with R : reduce _ _ _ _ _ _ (Reaped _ _) _ _ |- _ => inversion R; subst end.
  split.
  - cbn [update_life replace_processes processes]. rewrite PTree.gso by assumption. apply PTree.grs.
  - assert (exists code, raw = wait_word (ExitedWith code)) as Code by (eapply Old; eassumption).
    destruct Code as [code ->]. exists code. split; [reflexivity | apply linux_status_decodes; exact I].
Qed.
