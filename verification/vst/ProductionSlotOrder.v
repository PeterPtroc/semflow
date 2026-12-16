From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionBalanceSection ProductionCritical
  ProductionExecution ProductionFairEvent ProductionFiled ProductionMutexInterval ProductionRound ProductionRowCut
  ProductionRowReceipt ProductionSectionScan ProductionSections ProductionSemop ProductionTraceRelease SysV TraceRecordProof.
From SemFlow Require ConfigTask Input Observation ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

Lemma receipt_unique run b t stop i last j : receipt run b t stop i -> receipt run b t last j -> i = j.
Proof.
  intros (I & (p & jm & _ & _ & _ & _ & view & Map & _ & Import & Reads) & _)
    (J & (q & raw & _ & _ & _ & _ & other & Next & _ & _ & Images) & _).
  rewrite Map in Next. injection Next as <-.
  pose proof (proj1 (Reads _ _ Import)) as Count. pose proof (proj1 (Images _ _ Import)) as Other.
  rewrite Count in Other. injection Other as Eq. change (Int.unsigned (Int.repr (i+1)) = Int.unsigned (Int.repr (j+1))) in Eq.
  unfold trace_cap in I,J. rewrite !Int.unsigned_repr in Eq by rep_lia. lia.
Qed.

Definition together run t u := forall j pid batch, (t < j < u)%nat ->
  action_at run j <> Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed))).

Section Ordered.
Context points program call run (b : block) (sid : int) (conf : Input.Configuration) (tasks : list ConfigTask.TaskEntry)
  (start stop : nat) (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Initial : free_pool conf tasks (at_state run start) b sid 0 0 nil 0) (Client : client_interval program b run start stop).

Local Lemma at_prefix t a d live i : history run b sid conf tasks start t a d live i -> (t <= stop)%nat ->
  (start <= t)%nat /\ 0 <= i <= trace_cap /\ free_pool conf tasks (at_state run t) b sid a d live i.
Proof.
  intros H Time. destruct (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (L & P & B).
  split; [exact L|]. split; [unfold trace_cap in *; lia|].
  eapply sections_free; [exact Linked|exact Exec|exact Initial|exact H|]. intros z e Z; apply Client; lia.
Qed.

Theorem compare_slots owner peer t u op next r s : (t < u)%nat ->
  filed run owner b conf tasks start t op -> receipt run b t stop r ->
  segment_row run b sid conf tasks start stop owner t op r -> segment_row run b sid conf tasks start stop peer u next s ->
  r < s \/ together run t u /\ (r = s \/ owner = peer /\ op = Observation.RequestGet /\ exists job v, next = Observation.Result job v).
Proof.
  intros Order File Row (first & last & a & d & live & i & x & y & out & j & Time & Prefix & Round & Shape)
    (lo & hi & na & nb & xs & k & xa & xb & items & l & Range & Before & Other & Form).
  destruct (at_prefix _ _ _ _ _ Prefix ltac:(lia)) as (Early & I & Free).
  destruct (at_prefix _ _ _ _ _ Before ltac:(lia)) as (Lower & K & Idle).
  destruct (Nat.lt_ge_cases t lo) as [Lt|Le].
  { destruct (filed_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Before
      ltac:(intros z e Z; apply Client; lia) Lt File) as (r' & Bound & Written & _).
    pose proof (receipt_unique _ _ _ _ _ _ _ Row Written). left. destruct Form as [[Eq _]|[_ Eq]]; [lia|].
    destruct next; try contradiction; lia. }
  assert (first = lo).
  { destruct (Nat.lt_trichotomy first lo) as [A|[E|D]]; [|exact E|]; exfalso.
    - eapply section_excludes_free; [exact Exec| |exact Free|exact Round|exact Idle|lia]. intros z e Z; apply Client; lia.
    - eapply section_excludes_free; [exact Exec| |exact Idle|exact Other|exact Free|lia]. intros z e Z; apply Client; lia. }
  subst lo. pose proof (free_index_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Free Idle ltac:(lia) ltac:(lia)) as ->.
  pose proof Round as (Lt & Locked & ac & rel & bytes & base & m & edit & dest & raw & final & Begin & End & _ & _ & Edit & _).
  pose proof Other as (Gt & Held & take & give & bs & src & mem & changed & dst & root & fin & Take & Give & _).
  assert (owner = peer) by (pose proof (proj1 Begin); pose proof (proj1 Take); congruence). subst peer.
  pose proof (release_time_unique _ _ _ _ _ _ _ _ Lt Locked End Gt Held Give) as ->.
  destruct (at_prefix _ _ _ _ _ (sections_release _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix Round) ltac:(lia))
    as (_ & J & Post).
  destruct (at_prefix _ _ _ _ _ (sections_release _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before Other) ltac:(lia))
    as (_ & L & After).
  pose proof (free_index_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post After ltac:(lia) ltac:(lia)) as ->.
  destruct (Z_lt_ge_dec r s); [now left|]. right. split.
  - assert (Acquire : acquire_batch ac) by (destruct Edit; constructor).
    assert (Open : opened run b sid conf tasks start hi first owner ac a d live k)
      by exact (conj Prefix (conj Lt (conj Acquire (conj Begin Locked)))).
    intros z p op' Z. eapply held_excludes_commit; [exact Exec| |exact Open|exact Free|lia]. intros n e N; apply Client; lia.
  - destruct (Z.eq_dec r s); [now left|]. right. split; [reflexivity|].
    destruct Shape as [[A B]|[B A]], Form as [[C D]|[D C]]; try lia.
    destruct op; try contradiction; destruct next; try contradiction; try lia. split; [reflexivity|now do 2 eexists].
Qed.
End Ordered.
