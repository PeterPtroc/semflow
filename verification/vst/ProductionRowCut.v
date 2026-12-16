From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessMutex ProductionCritical ProductionExecution ProductionFairEvent
  ProductionFiled ProductionMutexInterval ProductionMutexSchedule ProductionPermitInterval ProductionRound
  ProductionRowReceipt ProductionRowPreservation ProductionSections ProductionSemop TraceRecordProof SysV.
From SemFlow Require Buffer ConfigTask Input ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

Lemma free_index_unique conf tasks s b sid a d live i actual x y out j :
  free_pool conf tasks s b sid a d live i -> free_pool conf tasks s b actual x y out j ->
  -1 <= i <= trace_cap+1 -> -1 <= j <= trace_cap+1 -> i = j.
Proof.
  intros Free (_ & _ & bytes & raw & m & v & Map & Import & _ & Count & _) I J.
  destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Import) as ((_ & Same) & _).
  rewrite Same in Count. injection Count as Eq.
  change (Int.unsigned (Int.repr i) = Int.unsigned (Int.repr j)) in Eq.
  assert (Int.repr i = Int.repr j) as E by (rewrite <- (Int.repr_unsigned (Int.repr i)), Eq; apply Int.repr_unsigned).
  apply (f_equal Int.signed) in E. unfold trace_cap in I,J. rewrite !Int.signed_repr in E by rep_lia. exact E.
Qed.

(* A free state cannot occur between the acquisition and the release, even
   if its pool description was obtained from another process's proof. *)
Lemma section_excludes_free points program call run b sid conf tasks first last owner a d live i x y out j t actual na nb xs r :
  execution program (linux points) call run -> client_interval program b run (S first) t ->
  free_pool conf tasks (at_state run first) b sid a d live i ->
  section run owner b sid conf tasks first last a d live i x y out j ->
  free_pool conf tasks (at_state run t) b actual na nb xs r -> (first < t <= last)%nat -> False.
Proof.
  intros Exec Client (Attached & Free & _) (_ & Quiet & ac & rel & bytes & base & m & after & next & raw & final &
    Begin & _ & _ & _ & Edit & _) (_ & Live & _) Time.
  assert (Acquire : acquire_batch ac) by (destruct Edit; constructor).
  destruct (critical_prefix _ _ _ _ first t _ _ _ _ Exec ltac:(lia) Attached Free Acquire Begin Client
    ltac:(intros z p ev Z; apply Quiet; lia)) as (_ & _ & _ & Held).
  pose proof (proj2 (holds_iff _ _ _ owner (proj1 Held)) eq_refl) as Hold.
  pose proof (proj1 (holds_iff _ _ _ owner (proj1 Live)) Hold) as Bad. discriminate Bad.
Qed.

Section History.
Context points program call run (b : block) (sid : int) (conf : Input.Configuration) (tasks : list ConfigTask.TaskEntry)
  (start : nat) (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Initial : free_pool conf tasks (at_state run start) b sid 0 0 nil 0).

(* Split at an independently witnessed acquisition. The suffix starts in
   the actual post-release state, including all the preceding records. *)
Theorem cut_section first last owner actual a d live i x y out j stop na nb xs r :
  free_pool conf tasks (at_state run first) b actual a d live i ->
  section run owner b actual conf tasks first last a d live i x y out j ->
  free_pool conf tasks (at_state run (S last)) b actual x y out j ->
  -1 <= i <= trace_cap+1 -> -1 <= j <= trace_cap+1 ->
  history run b sid conf tasks start stop na nb xs r -> client_interval program b run start stop ->
  (start <= first < stop)%nat -> exists p q before u v after,
    history run b sid conf tasks start first p q before i /\
    section run owner b sid conf tasks first last p q before i u v after j /\
    sections run b sid conf tasks (S last) u v after j stop na nb xs r.
Proof.
  intros Pre Witness Post I J Steps. pose proof Witness as (Lt & Locked & ac & rel & bytes & base & m & edit & next & raw & final & Begin & End & _).
  induction Steps as [|t w na nb xs r Steps IH Le Quiet|lo hi pid na nb xs r xa xb items index Steps IH Round];
    intros Client Time; [lia| |].
  - assert (Early : (first < t)%nat).
    { destruct (Nat.lt_ge_cases first t); [assumption|].
      destruct (Quiet first owner _ ltac:(lia) (proj1 Begin)) as (p & Bad & _). discriminate Bad. }
    destruct (IH ltac:(intros z e Z; apply Client; lia) ltac:(lia)) as (p & q & before & u & v & after & Prefix & Same & Tail).
    exists p,q,before,u,v,after. split; [exact Prefix|]. split; [exact Same|]. eapply sections_idle; eassumption.
  - pose proof (proj1 Round) as Order.
    assert (Earlier : client_interval program b run start lo) by (intros z e Z; apply Client; lia).
    destruct (Nat.lt_ge_cases first lo) as [Early|Late].
    + destruct (IH Earlier ltac:(lia)) as (p & q & before & u & v & after & Prefix & Same & Tail).
      exists p,q,before,u,v,after. split; [exact Prefix|]. split; [exact Same|]. eapply sections_release; eassumption.
    + pose proof (sections_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Steps Earlier) as Free.
      destruct (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps) as (Lo & R & Upper).
      assert (first = lo).
      { destruct (Nat.eq_dec first lo); [assumption|]. exfalso.
        eapply section_excludes_free; [exact Exec| |exact Free|exact Round|exact Pre|lia]. intros z e Z; apply Client; lia. }
      subst lo. pose proof Round as (_ & Held & take & give & bs & src & peer & changed & dest & root & fin & Take & Give & _).
      assert (owner = pid /\ actual = sid).
      { destruct Begin as (A & sem & _ & V & _). destruct Take as (B & sem' & _ & W & _). split; congruence. }
      destruct H as [-> ->]. pose proof (release_time_unique _ _ _ _ _ _ _ _ Lt Locked End Order Held Give) as ->.
      pose proof (sections_release _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps Round) as Whole.
      pose proof (sections_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Whole Client) as Final.
      destruct (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Whole) as (_ & N & Limit).
      assert (0 <= trace_cap) by (unfold trace_cap; lia).
      pose proof (free_index_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pre Free I ltac:(lia)) as ->.
      pose proof (free_index_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post Final J ltac:(lia)) as ->.
      exists na,nb,xs,xa,xb,items. split; [exact Steps|]. split; [exact Round|constructor].
Qed.
End History.

Definition segment_row run b sid conf tasks start stop owner event op r :=
  exists first last a d live i x y out j,
    (first < event < last /\ last < stop)%nat /\ history run b sid conf tasks start first a d live i /\
    section run owner b sid conf tasks first last a d live i x y out j /\
    (r = i /\ j = i+1 \/ j = i+2 /\ match op with
      | Observation.Result _ _ => r = i | Observation.RequestGet => r = i+1 | _ => False end).

Theorem filed_cut points program call run b sid conf tasks start owner event op stop na nb xs count :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  free_pool conf tasks (at_state run start) b sid 0 0 nil 0 ->
  history run b sid conf tasks start stop na nb xs count -> client_interval program b run start stop ->
  (event < stop)%nat -> filed run owner b conf tasks start event op ->
  exists r, r < count /\ receipt run b event stop r /\ segment_row run b sid conf tasks start stop owner event op r.
Proof.
  intros Linked Exec Initial Steps Client Time (first & last & off & amount & Range &
    (actual & a & d & live & i & x & y & out & Pre & Round & Post & Row) & Shape).
  assert (Limits : 0 <= off < amount /\ amount <= 2).
  { destruct Shape as [(-> & ->)|(-> & H)]; [lia|]. destruct op; try contradiction; lia. }
  pose proof (proj1 Row) as Fit.
  destruct (cut_section points program call run b sid conf tasks start Linked Exec Initial first last owner actual
    a d live i x y out (i+amount) stop na nb xs count Pre Round Post ltac:(lia) ltac:(lia) Steps Client ltac:(lia))
    as (p & q & before & u & v & after & Prefix & Same & Tail).
  destruct (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail) as (Order & Bound & _).
  exists (i+off). split; [lia|]. split.
  - destruct Row as (_ & Pub & Keep). split; [exact Fit|]. split; [exact Pub|].
    pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix)) as Early.
    pose proof (sections_release _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix Same) as Before.
    pose proof (sections_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Before
      ltac:(intros z e Z; apply Client; lia)) as Free.
    intros actor id pid ev result kind na' nb' Image.
    exact (sections_row points program call run b sid conf tasks Linked Exec (i+off) actor id pid ev result kind na' nb'
      _ _ _ _ _ _ _ _ _ _ Free Tail ltac:(intros z e Z; apply Client; lia) ltac:(lia) ltac:(lia) (Keep _ _ _ _ _ _ _ _ Image)).
  - exists first,last,p,q,before,i,u,v,after,(i+amount). split; [lia|]. split; [exact Prefix|]. split; [exact Same|].
    destruct Shape as [(-> & ->)|(-> & H)]; [left; lia|]. right. split; [reflexivity|]. destruct op; try contradiction; lia.
Qed.
