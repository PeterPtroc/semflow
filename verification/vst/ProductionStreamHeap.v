From Coq Require Import List ZArith.
From compcert Require Import AST Ctypes Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessInput ProductionStreamStack ConfigOwned ConfigGetlineBuffer ConfigGetline.
From SemFlow Require ConfigGetlineCall ConfigHeap ConfigLibc ConfigNumberMemory ConfigTask ConfigTokenMemory.
Import ListNotations.
Local Open Scope Z_scope.

Definition separate_heap b := Forall (fun a => id_block a <> b).
Definition guarded b st ids := held b st /\ separate_heap b ids.
Lemma after_store b chunk m addr value m' : Mem.storev chunk m addr value = Some m' -> live b m -> live b m'.
Proof.
  destruct addr; cbn [Mem.storev]; try discriminate. intros Store.
  unfold live,Mem.perm. now rewrite (Mem.store_access _ _ _ _ _ _ Store).
Qed.
Lemma after_alloc b m lo hi next slot : Mem.alloc m lo hi = (next,slot) -> live b m ->
  live b next /\ slot <> b.
Proof.
  intros A L. split; [eapply Mem.perm_alloc_1; eassumption|].
  intros ->. eapply Mem.fresh_block_alloc; [exact A|eapply Mem.perm_valid_block; exact L].
Qed.
Lemma after_free b before pending after returned :
  ConfigHeap.free_call before pending after returned -> guarded b pending before -> guarded b returned after.
Proof.
  destruct 1 as [ids ids' k m m' ptr Free]. destruct Free as [|left a right m m' Size Free].
  - exact (fun h => h).
  - intros [[L Stack] Heap]. unfold separate_heap in Heap. apply Forall_app in Heap as [A B].
    inversion B as [|? ? Apart Tail]; subst. split.
    + split; [|exact Stack]. eapply Mem.perm_free_1; [exact Free|left;congruence|exact L].
    + apply Forall_app. auto.
Qed.
Local Lemma resize b m old new m' other : resize_line_buffer old m new m' ->
  live b m -> separate_heap b (line_heap old other) -> live b m' /\ separate_heap b (line_heap new other).
Proof.
  destruct 1 as [| |old cap m m' slot Size Alloc|a cap m released m' slot Size Free Alloc];
    cbn [line_heap buffer_members app]; intros L Heap; try solve [auto].
  - destruct (after_alloc _ _ _ _ _ _ Alloc L) as [L' Apart]. split; [exact L'|]. constructor; assumption.
  - inversion Heap as [|? ? Diff Tail]; subst.
    assert (R : live b released) by (eapply Mem.perm_free_1; [exact Free|left;congruence|exact L]).
    destruct (after_alloc _ _ _ _ _ _ Alloc R) as [L' Apart]. split; [exact L'|]. constructor; assumption.
Qed.
Theorem getline_preserves_stream b p line cap f before initial old pending reply status buffer state current returned other :
  ConfigGetlineCall.libc_getline p line cap f before initial old pending reply status buffer state current returned ->
  guarded b pending (line_heap before other) -> guarded b returned (line_heap buffer other).
Proof.
  destruct 1 as [k m m1 m2 m3 m4 m5 reply status buffer state bytes current _ _ _ _ _ Resize _ _ Write S1 S2 S3].
  intros [[L Stack] Heap]. destruct (resize _ _ _ _ _ _ Resize L Heap) as [L1 Heap1].
  split; [split; [|exact Stack]|exact Heap1]. eapply after_store; [exact S3|]. eapply after_store; [exact S2|].
  eapply after_store; [exact S1|]. destruct bytes,buffer; cbn [write_line_prefix] in Write;
    try discriminate Write; try solve [now injection Write as <-]. eapply Mem.perm_storebytes_1; eassumption.
Qed.
Theorem input_memory_preserves_stream b p kind pending returned ids ids' :
  input_memory_call p kind pending returned -> input_memory_heaps kind ids ids' ->
  guarded b pending ids -> guarded b returned ids'.
Proof.
  destruct kind; cbn [input_memory_call input_memory_heaps]; intros Step Eq;
    try solve [subst ids'; destruct Step; exact (fun h => h)].
  - subst ids'. destruct Step as [m m' m'' arg delims ctx ptr k rest reply _ _ _ _ Write Store].
    intros [[L Stack] Heap]. split; [split; [|exact Stack]|exact Heap].
    eapply after_store; [exact Store|]. destruct reply; cbn [ConfigTokenMemory.delimiter_write] in Write;
      try solve [now injection Write as <-]; eapply after_store; eassumption.
  - subst ids'. destruct Step as [src endp k m m1 m2 token cut value err _ _ _ _ Store Write].
    intros [[L Stack] Heap]. split; [split; [|exact Stack]|exact Heap].
    unfold ConfigNumberMemory.strtol_write_errno in Write. destruct Int.eq in Write.
    + injection Write as <-. eapply after_store; eassumption.
    + eapply after_store; [exact Write|]. eapply after_store; eassumption.
  - destruct Eq as [-> ->]. exact (after_free _ _ _ _ _ Step).
  - destruct Eq as [-> ->]. destruct Step as [sg args cc k m m' src result Dup].
    destruct Dup as [m xs allocated fresh ready Bytes Alloc Store |m xs failed Bytes Errno];
      intros [[L Stack] Heap]; split; try split; try assumption.
    + eapply Mem.perm_storebytes_1; [exact Store|]. eapply Mem.perm_alloc_1; eassumption.
    + apply Forall_app. split; [exact Heap|]. constructor; [exact (proj2 (after_alloc _ _ _ _ _ _ Alloc L))|constructor].
    + eapply after_store; [exact Errno|exact L].
Qed.
