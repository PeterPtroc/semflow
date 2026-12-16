From Coq Require Import Lists.List.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ConfigOwned ConfigHeap ConfigHeapCalls ConfigReadFields ConfigReadFree
  ProcessCore ProcessDiagnostics ProcessInput.
From SemFlow Require ConfigTask.

Local Transparent mpred Nveric Sveric.

(* A live block occurs at exactly one position in the authoritative heap. *)
Local Lemma heap_split_unique left a right pre b post :
  left ++ a :: right = pre ++ b :: post -> NoDup (map id_block (left ++ a :: right)) ->
  id_block a = id_block b -> left = pre /\ a = b /\ right = post.
Proof.
  revert pre. induction left as [|x left IH]; destruct pre as [|y pre]; cbn [app map];
    intros Same Distinct Block.
  - now injection Same as -> ->.
  - injection Same as Head Tail. subst y. exfalso.
    inversion Distinct as [|? ? NotIn _].
    apply NotIn. rewrite Tail, Block, map_app. apply in_or_app. right. cbn. now left.
  - injection Same as Head Tail. subst x. exfalso.
    inversion Distinct as [|? ? NotIn _].
    apply NotIn. rewrite <- Block. rewrite map_app. apply in_or_app. right. cbn. now left.
  - injection Same as <- Tail. inversion Distinct as [|? ? _ NoDupTail].
    destruct (IH pre Tail NoDupTail Block) as (-> & -> & ->). auto.
Qed.

Local Lemma libc_free_functional ids m ptr left m1 right m2 :
  NoDup (map id_block ids) ->
  libc_free ids m ptr left m1 -> libc_free ids m ptr right m2 ->
  left = right /\ m1 = m2.
Proof.
  intros Distinct A B. inversion A; inversion B; subst; try solve [split; reflexivity];
    try solve [match goal with H : nullval = id_pointer _ |- _ => discriminate H end];
    try solve [match goal with H : id_pointer _ = nullval |- _ => discriminate H end].
  match goal with Eq : id_pointer ?a = id_pointer ?b |- _ =>
    assert (id_block a = id_block b) by now injection Eq
  end.
  match goal with Eq : _ ++ _ :: _ = _ ++ _ :: _ |- _ =>
    destruct (heap_split_unique _ _ _ _ _ _ Eq ltac:(congruence) ltac:(congruence)) as (-> & -> & ->)
  end.
  split; congruence.
Qed.

Lemma free_call_functional ids pending xs s ys t :
  NoDup (map id_block ids) -> free_call ids pending xs s -> free_call ids pending ys t ->
  xs = ys /\ s = t.
Proof.
  intros Distinct A B. inversion A; inversion B; subst.
  unfold free_request in *.
  match goal with E : Clight.Callstate _ _ _ _ = Clight.Callstate _ _ _ _ |- _ => inversion E; subst end.
  match goal with
  | X : libc_free ?ids ?m ?ptr ?xs _, Y : libc_free ?ids ?m ?ptr ?ys _ |- ?xs = ?ys /\ _ =>
      destruct (libc_free_functional _ _ _ _ _ _ _ Distinct X Y) as (-> & ->); auto
  end.
Qed.

(* Every release event uses the state's actual table. In particular, even
   a schedulable dry free cannot deallocate an address outside that table. *)
Theorem scheduled_release_uses_current_heap ge src dst pid before after :
  input_step ge src (InputMemory pid (ReleaseReaderAllocation before after)) dst ->
  input_heap src = before /\ input_heap dst = after /\
  exists w log p f state pending returned,
    src = input_host (diagnostic_host w log) pid f state before /\
    PTree.get pid (processes w) = Some p /\ life p = Running pending /\
    dst = replace_input_life w log pid p f state after returned /\ free_call before pending after returned.
Proof.
  inversion 1; subst.
  match goal with H : input_memory_heaps _ _ _ |- _ => destruct H as [-> ->] end.
  cbn [input_heap]. repeat split; try reflexivity.
  do 7 eexists. repeat split; try reflexivity; eassumption.
Qed.

(* A reply selected by the semantics agrees with the existing ownership
   theorem for the actual pending free, including the free(NULL) case. *)
Theorem scheduled_release_realizes_contract ge w log pid p f state jm a left right k (R : mpred) after dst :
  let before := left ++ allocation_member a ++ right in
  let pending := free_request (ConfigTask.duplicate_address a) k (m_dry jm) in
  allocation_size_positive a -> heap_matches before jm ->
  (optional_allocation a * (heap_ids before * R))%logic (m_phi jm) ->
  input_step ge (replace_input_life w log pid p f state before pending)
    (InputMemory pid (ReleaseReaderAllocation before after)) dst ->
  exists jm', after = left ++ right /\
    dst = replace_input_life w log pid p f state (left ++ right) (Clight.Returnstate Vundef k (m_dry jm')) /\
    heap_matches (left ++ right) jm' /\ (heap_ids (left ++ right) * R)%logic (m_phi jm').
Proof.
  cbn zeta. intros Size Heap Owned Step.
  destruct (reader_free_realizes_contract jm a left right R k Size Heap Owned)
    as (m' & jm' & Expected & Dry & NewHeap & Post).
  destruct (scheduled_release_uses_current_heap _ _ _ _ _ _ Step)
    as (_ & _ & w' & log' & p' & f' & state' & pending & returned & Host & At & Live & -> & Actual).
  unfold replace_input_life in Host. injection Host as <- <- <- <-.
  unfold update_life, replace_processes in At. cbn [processes] in At. rewrite PTree.gss in At. injection At as <-.
  cbn [life] in Live. injection Live as <-.
  destruct (free_call_functional _ _ _ _ _ _ (proj2 (proj2 Heap)) Actual Expected) as (-> & ->).
  exists jm'. rewrite Dry. unfold replace_input_life.
  now rewrite replace_current_life.
Qed.
