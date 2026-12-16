From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Values.
From SemFlow Require Import ProcessCore ProductionCollectLoop ProductionCollectStart ProductionConsumerRecord ProductionExecution
  ProductionFiled ProductionHeldRow ProductionProducerRecord ProductionPublicRows ProductionPublicText ProductionRecordImage
  ProductionRowCount ProductionRowPreservation ProductionRowReceipt ProductionTraceFields ProductionTraceRelease
  ProductionWorkerDispatch ProductionWorkerLog TraceRecordProof.
From SemFlow Require ConfigActors ConfigTask ConfigTaskRefinement Input Observation ProgramLink.
#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition log_code op : Z := match op with
  | Observation.RequestPut _ => 0 | Observation.Enqueue _ _ _ => 1 | Observation.RequestGet => 2
  | Observation.Dequeue _ _ _ => 3 | Observation.Result _ _ => 4 | Observation.Reaped _ => 5 | _ => -1 end.
Definition log_owner call child op := match op with Observation.Reaped _ => root_pid call | _ => child end.
Definition log_value op := match op with Observation.Result _ v => Int.repr v | _ => Int.zero end.
Definition log_kind a op := kind_byte (log_code op) (lane_bit (match op with
  | Observation.RequestPut job | Observation.Enqueue job _ _ | Observation.Dequeue job _ _ | Observation.Result job _ => Input.task_kind job
  | _ => Input.kind (ConfigActors.actor_key a) end)).
Definition log_text program conf tasks op id := match op with
  | Observation.RequestPut job | Observation.Enqueue job _ _ | Observation.Dequeue job _ _ | Observation.Result job _ =>
    exists j, 0 <= j < Zlength tasks /\ ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job /\ id = task_text tasks j
  | _ => exists dash, dash_symbol program = Some dash /\ id = ptr dash end.
Definition log_counts op x y := 0 <= x <= 32 /\ 0 <= y <= 32 /\ match op with
  | Observation.Enqueue _ a d | Observation.Dequeue _ a d => a = Z.to_nat x /\ d = Z.to_nat y | _ => True end.

Definition encoded program conf tasks a op id x y :=
  log_text program conf tasks op id /\ log_counts op x y /\
  match op with Observation.Reaped status => status = 0 | _ => True end /\
  (0 <= log_code op <= 5 /\ 0 <= log_kind a op <= 255).

Definition log_image program call run c actors tasks conf cell child start t op :=
  let b := shared_addr c in let actor := Znth cell actors in
  filed run (log_owner call child op) b conf tasks start t op /\
  exists i id x y, encoded program conf tasks actor op id x y /\
    published_image (host_of (at_state run (S t))) b i (actor_at (config_addr c) cell) id
      (Int.repr (Z.pos child)) (log_code op) (log_value op) (log_kind actor op) x y.

Local Lemma code_bounds a op : 0 <= log_code op -> 0 <= log_code op <= 5 /\ 0 <= log_kind a op <= 255.
Proof.
  intro Pos. split; [destruct op; cbn [log_code] in *; lia|]. unfold log_kind, kind_byte.
  destruct (Z.eqb _ _); [lia|]. destruct (lane_bit _); lia.
Qed.

Theorem occurrence_image program call run c actors tasks conf cell child start records t op :
  ProgramLink.linked = Some program -> occurrence program call run c actors tasks conf cell child start records t op ->
  0 <= log_code op -> log_image program call run c actors tasks conf cell child start t op.
Proof.
  intros Linked Ev. destruct Ev as [t Launch|t op (Put & File & _)|t op (Get & File & _)|t sid job Commit|t sid Commit|
    t Exit Empty|t j jm index na nb Time Wait Row]; intro Visible; try solve [change (0 <= -1) in Visible; lia].
  - destruct Put as (j & job & put & index & jm & na & nb & Range & Matches & _ & -> & Space & A & B & Pub & Write & Own).
    destruct put; split; try exact File;
      exists index,(task_text tasks j),na,nb; (split;
      [split; [exists j; auto|split; [unfold log_counts; cbn [put_milestone]; auto|split; [exact I|apply code_bounds; exact Visible]]]
      |eapply publication_image; [exact Space|discriminate|discriminate|exact Pub|exact Write|exact Own]]).
  - destruct Get as (index & jm & na & nb & [(-> & Slot)|(j & job & x & Range & Matches & Lane & [(-> & Slot)|(-> & Slot)])]);
      destruct Slot as (prog & dash & Link & Dash & Space & A & B & Pub & Write & Own);
      rewrite Linked in Link; injection Link as <-; split; [exact File| |exact File| |exact File| ].
    + exists index,(ptr dash),na,nb. split.
      * split; [exists dash; auto|]. split; [unfold log_counts; cbn [put_milestone]; auto|split; [exact I|apply code_bounds; exact Visible]].
      * eapply publication_image; [exact Space|discriminate|discriminate|exact Pub|exact Write|exact Own].
    + exists index,(task_text tasks j),na,nb. split.
      * split; [exists j; auto|]. split; [unfold log_counts; cbn [put_milestone]; auto|split; [exact I|apply code_bounds; exact Visible]].
      * eapply publication_image; [exact Space|discriminate|discriminate|exact Pub|exact Write|exact Own].
    + exists index,(task_text tasks j),na,nb. split.
      * split; [exists j; auto|]. split; [unfold log_counts; cbn [put_milestone]; auto|split; [exact I|apply code_bounds; exact Visible]].
      * eapply publication_image; [exact Space|discriminate|discriminate|exact Pub|exact Write|exact Own].
  - destruct Row as [(dash & Dash & A & B & (Space & Pub & Write & _) & Own) File]. split; [exact File|].
    exists index,(ptr dash),na,nb. split.
    + split; [exists dash; auto|]. split; [unfold log_counts; cbn [put_milestone]; auto|split; [reflexivity|apply code_bounds; exact Visible]].
    + eapply publication_image; [exact Space|discriminate|discriminate|exact Pub|exact Write|exact Own].
Qed.

Lemma receipt_image run b t stop i j a d p e v k x y : receipt run b t stop i ->
  published_image (host_of (at_state run (S t))) b j a d p e v k x y ->
  i = j /\ shared_row (mapping (host_of (at_state run stop))) b i a d p e v k x y.
Proof.
  intros (I & (pid & jm & _ & _ & _ & _ & view & Map & _ & _ & Reads) & Keep)
    (J & bytes & m & Next & Import & Image). rewrite Next in Map. injection Map as <-.
  pose proof (proj1 (Reads _ _ Import)) as Count. pose proof (proj1 (Image _ _ Import)) as Other.
  rewrite Count in Other. injection Other as Eq. change (Int.unsigned (Int.repr (i+1)) = Int.unsigned (Int.repr (j+1))) in Eq.
  unfold trace_cap in I,J. rewrite !Int.unsigned_repr in Eq by rep_lia. assert (i = j) by lia. subst j.
  split; [reflexivity|]. apply Keep. intros data raw peer View Read. rewrite Next in View. injection View as <-.
  exact (proj2 (Image _ _ Read)).
Qed.
