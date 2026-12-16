From Coq Require Import List ZArith.
From compcert Require Import AST Ctypes Clight Cop Integers Maps Memory Values.
From SemFlow Require Import ClightProjection ProcessCore ProcessSleep ProductionClightFrame ProductionSourceFrame.
From SemFlow Require MmapGuard SysV.

Import ListNotations.
Local Open Scope Z_scope.

Definition keeps_block (b : block) := Mem.unchanged_on (fun a _ => a = b).
Definition away b v := match v with Vptr a _ => a <> b | _ => True end.
Definition private_reply b op s := match op, s with
  | Reaped _ _, Callstate _ (_ :: dst :: _) _ _ => away b dst
  | CStep, Callstate (External _ _ _ _) (dst :: _ :: _ :: nil) _ _ => away b dst
  | _, _ => True
  end.

Lemma private_storev b ch m addr v after : away b addr -> Mem.storev ch m addr v = Some after -> keeps_block b m after.
Proof.
  destruct addr; cbn [Mem.storev away]; try discriminate. intros Apart Write.
  eapply Mem.store_unchanged_on; [exact Write|]. intros; assumption.
Qed.

Lemma private_errno b p m err after : away b (errno_cell p) -> set_errno p m err = Some after -> keeps_block b m after.
Proof. unfold set_errno. apply private_storev. Qed.

Lemma private_clight ge b s t : MmapGuard.linux_step ge s t -> ~ edited_block ge s b ->
  keeps_block b (state_mem s) (state_mem t).
Proof.
  intros Step. unfold keeps_block. destruct Step as [s t Step|]; [|intros; apply Mem.unchanged_on_refl].
  destruct Step; intro Away; cbn [state_mem]; try apply Mem.unchanged_on_refl.
  { assert (Different : loc <> b) by (intros ->; apply Away; exists ofs, bf; assumption).
    match goal with Assign : assign_loc _ _ _ _ _ _ _ _ |- _ => destruct Assign end.
    - eapply private_storev; [|eassumption]. exact Different.
    - eapply Mem.storebytes_unchanged_on; [eassumption|]. intros; assumption.
    - match goal with Bits : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inversion Bits; subst end.
      eapply private_storev; [|eassumption]. exact Different. }
  all: try solve [eapply ClightProjection.entry_keeps_old_bytes; eassumption].
  all: eapply Mem.unchanged_on_implies; [eapply private_frees with (j := fun a => if Pos.eqb a b then Some (b,0) else None);
    [eassumption|intros blk In; destruct (Pos.eqb_spec blk b) as [->|Other]; [exfalso; apply Away; cbn [edited_block]; auto|reflexivity]]|
    intros blk z -> _; unfold mapped_source; rewrite Pos.eqb_refl; discriminate].
Qed.

Theorem private_reduction ge w pid p s op result after b :
  reduce MmapGuard.linux_step ge pid p w s op (Running result) after -> mapping w <> None ->
  ~ edited_block ge s b -> away b (errno_cell p) -> private_reply b op s ->
  keeps_block b (state_mem s) (state_mem result).
Proof.
  intros Step Active Edit Err Args. inversion Step; subst; cbn [state_mem syscall];
    try apply Mem.unchanged_on_refl; try contradiction; try solve [eapply private_errno; eassumption].
  - eapply private_clight; eassumption.
  - eapply private_storev; [|eassumption]. exact Args.
  - eapply private_storev; [|eassumption]. exact Args.
  - match goal with Eq : errno_after_semop _ _ ?r _ _ |- _ => destruct r; cbn [errno_after_semop] in Eq;
      [subst; apply Mem.unchanged_on_refl|destruct Eq as [_ Store]|destruct Eq as [_ [_ Store]]] end;
      eapply private_errno; eassumption.
Qed.

Lemma private_wake b p req time m reason next :
  wake_sleep p req time m reason next -> away b (errno_cell p) -> away b (timespec_address req) ->
  keeps_block b m (state_mem next).
Proof.
  intros Wake Err Dest. destruct Wake; cbn [state_mem]; [apply Mem.unchanged_on_refl| |eapply private_errno; eassumption].
  match goal with Write : write_timespec _ _ _ _ = _ |- _ =>
    unfold write_timespec in Write; destruct (Mem.storev _ _ _ _) as [middle|] eqn:First in Write; [|discriminate Write];
    assert (D : away b (add_byte_offset (timespec_address req) 8)) by (destruct (timespec_address req); exact Dest);
    eapply Mem.unchanged_on_trans; [eapply private_storev; [|exact First]; exact Dest|];
    eapply Mem.unchanged_on_trans; [eapply private_storev; [|exact Write]; exact D|eapply private_errno; eassumption] end.
Qed.

Lemma private_export b bytes m synced after :
  import_shared (Some (shared_view b bytes)) m = Some synced -> keeps_block b synced after ->
  export_shared (Some (shared_view b bytes)) after = Some (Some (shared_view b bytes)).
Proof.
  intros Import Frame. pose proof (imported_view_is_current _ _ _ Import) as Read.
  cbn [export_shared shared_block shared_bytes] in Read |- *.
  rewrite (Mem.loadbytes_unchanged_on _ _ _ _ _ _ _ Frame (fun _ _ => eq_refl) Read). reflexivity.
Qed.
