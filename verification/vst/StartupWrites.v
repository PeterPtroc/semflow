From Coq Require Import List.
From compcert Require Import AST Clight Memory Values.
Import ListNotations.

(* A source frame covering the blocks which already existed at the
   start of the fragment. Fresh stack and mmap blocks are not callers. *)
Definition writes_only (targets : list block) before after := forall a,
  Mem.valid_block before a -> ~ In a targets -> Mem.unchanged_on (fun x _ => x = a) before after.

Lemma writes_refl targets m : writes_only targets m m.
Proof. intros a Valid Away. apply Mem.unchanged_on_refl. Qed.

Lemma writes_join targets m mid after :
  writes_only targets m mid -> writes_only targets mid after -> writes_only targets m after.
Proof.
  intros First Second a Valid Away. specialize (First a Valid Away).
  eapply Mem.unchanged_on_trans; [exact First|]. apply Second; [eapply Mem.valid_block_unchanged_on;eassumption|exact Away].
Qed.

Lemma writes_alloc targets m lo hi next b : Mem.alloc m lo hi = (next,b) -> writes_only targets m next.
Proof. intros A a V N. eapply Mem.alloc_unchanged_on. exact A. Qed.

Lemma writes_stack targets ge e m vars e' after :
  alloc_variables ge e m vars e' after -> writes_only targets m after.
Proof.
  induction 1 as [|e m id ty vars mid b e' after A _ IH]; [apply writes_refl|].
  eapply writes_join; [eapply writes_alloc;exact A|exact IH].
Qed.

Lemma writes_store targets chunk m b z v after :
  Mem.store chunk m b z v = Some after -> In b targets -> writes_only targets m after.
Proof.
  intros Store Here a Valid Away. eapply Mem.store_unchanged_on; [exact Store|].
  intros pos Range ->. contradiction.
Qed.

Lemma writes_fresh targets slots m mid after :
  writes_only targets m mid -> writes_only slots mid after ->
  (forall a, Mem.valid_block m a -> ~ In a targets -> ~ In a slots) -> writes_only targets m after.
Proof.
  intros Start Finish Fresh a V N. specialize (Start a V N).
  eapply Mem.unchanged_on_trans; [exact Start|]. apply Finish; [eapply Mem.valid_block_unchanged_on;eassumption|now apply Fresh].
Qed.

Lemma writes_one b targets m after : writes_only [b] m after -> In b targets -> writes_only targets m after.
Proof. intros One Here a V N. apply One; [exact V|intros [<-|[]];contradiction]. Qed.
