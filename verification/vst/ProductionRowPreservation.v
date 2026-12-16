From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAdmission ProductionCritical ProductionExecution
  ProductionMutexInterval ProductionPermitInterval ProductionQueuePool ProductionRecordImage ProductionRound
  ProductionRowFrame ProductionSections ProductionSemop SysV TraceRecordProof.
From SemFlow Require Input ConfigTask ProductionDiagnostics ProgramLink.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).
Local Notation backing b bytes := (Some (shared_view b bytes)).

(* Rows are read through a fresh synchronization. The reader need not
   have participated in the critical section that made the record. *)
Definition shared_row view b r actor id pid ev result kind na nb := forall bytes raw peer,
  view = backing b bytes -> import_shared (backing b bytes) raw = Some peer ->
  image_at peer b r actor id pid ev result kind na nb.

Lemma free_row conf tasks s b sid a d live i bytes raw m r actor id pid ev result kind na nb :
  free_pool conf tasks s b sid a d live i -> mapping (host_of s) = backing b bytes ->
  import_shared (backing b bytes) raw = Some m -> 0 <= r < trace_cap ->
  image_at m b r actor id pid ev result kind na nb ->
  shared_row (mapping (host_of s)) b r actor id pid ev result kind na nb.
Proof.
  intros ((_ & (actual & Map & Size) & _) & _) View From Range Image next base peer Same To.
  rewrite View in Map, Same. injection Map as <-. injection Same as <-.
  change (Z.of_nat (length bytes) = 18328) in Size.
  eapply image_import; [exact From|exact To|lia|unfold row_offset; unfold trace_cap in Range; lia|exact Image].
Qed.

Section Preservation.
Context points program call run (b : block) (sid : int) (conf : Input.Configuration) (tasks : list ConfigTask.TaskEntry)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run).
Context (r : Z) (actor id : val) (pid : int) (ev : Z) (result : int) (kind na nb : Z).
Let saved t := shared_row (mapping (host run t)) b r actor id pid ev result kind na nb.

Theorem section_row first last owner a d live i x y out index :
  client_interval program b run (S first) last -> free_pool conf tasks (at_state run first) b sid a d live i ->
  section run owner b sid conf tasks first last a d live i x y out index ->
  0 <= r < i -> r < trace_cap -> saved first -> saved (S last).
Proof.
  intros Client Free Round Range Fit Read.
  pose proof (proj1 (section_free_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Client Free Round)) as Post.
  destruct Round as (Order & Quiet & ac & rel & bytes & base & m & after & next & raw & final &
    Begin & End & Map & Import & Edit & Rows & View & Direct).
  destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Import) as (Image & Size & v & Values & Good & Balance).
  pose proof (proj2 (committed_values _ _ _ _ _ _ Values Begin)) as Check.
  pose proof (edit_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r Image Balance Good Check Edit (proj1 Range)) as Keep.
  assert (Acquire : acquire_batch ac) by (destruct Edit; constructor).
  assert (Release : release_batch rel) by (destruct Edit; constructor).
  destruct (critical_prefix _ _ _ _ _ _ _ _ _ _ Exec Order (proj1 Free) (proj1 (proj2 Free)) Acquire Begin Client Quiet)
    as (_ & _ & Attached & Held).
  destruct (attached_commit _ _ _ _ _ _ _ _ _ Exec Attached End) as (_ & Stock).
  destruct (mutex_release_simulates _ _ _ _ _ (proj1 Held) Release Stock) as (_ & Equal).
  eapply free_row; [exact Post|exact (eq_trans Equal View)|exact Direct|lia|].
  eapply suffix_image; [exact Rows|exact Range|]. eapply image_frame; [exact Keep|exact (Read _ _ _ Map Import)].
Qed.

Theorem sections_row start a d queue count stop x y out index :
  free_pool conf tasks (at_state run start) b sid a d queue count ->
  sections run b sid conf tasks start a d queue count stop x y out index ->
  client_interval program b run start stop -> 0 <= r < count -> r < trace_cap -> saved start -> saved stop.
Proof.
  intros Initial Steps. induction Steps as [|t u x y live i Steps IH Le Quiet|
    first last owner x y live i xa xb out index Steps IH Round]; intros Client Range Fit Read; [exact Read| |].
  - pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)) as Lo.
    assert (Prefix : client_interval program b run start t) by (intros j e T; apply Client; lia).
    destruct (sections_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Steps Prefix) as (Full & Free & _).
    destruct (quiet_mapping _ _ _ _ _ _ _ _ _ Linked Exec Le Full Free ltac:(intros j e T; apply Client; lia) Quiet)
      as (Map & _); [intros j op p _ _ _ Eq; discriminate Eq|].
    unfold saved. rewrite Map. exact (IH Prefix Range Fit Read).
  - destruct (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps) as (Lo & Count & _).
    pose proof (proj1 Round) as Lt. assert (Prefix : client_interval program b run start first) by (intros j e T; apply Client; lia).
    eapply section_row; [|exact (sections_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Steps Prefix)|
      exact Round|lia|exact Fit|exact (IH Prefix Range Fit Read)]. intros j e T; apply Client; lia.
Qed.
End Preservation.
