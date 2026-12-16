From Coq Require Import List PArith ZArith.
From compcert Require Import Clight Events Maps Memory Values Integers AST.
From SemFlow Require Import ClightProjection ClightStackPrivate ProcessCore ProcessSequential ProductionExecution
  ProductionMutexSchedule ProductionPrivateReply ProductionPrivateSchedule.
From SemFlow Require MainMmap MmapGuard ProcessLinuxFile ProgramLink.

Definition below_main f := f <> MainMmap.linked_main.

(* A holder may edit its queue and records. Even then the count word
   is framed except for a release store of the successor. *)
Definition protected_bytes (whole : Prop) (a x : block) (z : Z) :=
  x = a /\ (whole \/ (788 <= z < 792)%Z).
Definition ticket_effect whole a m m' :=
  Mem.unchanged_on (protected_bytes whole a) m m' \/
  (~ whole /\ exists i, (0 <= i < Int.max_unsigned)%Z /\
    Mem.load Mint32 m a 788 = Some (Vint (Int.repr i)) /\
    Mem.load Mint32 m' a 788 = Some (Vint (Int.repr (i+1)))).

(* The scheduler may replace the mapping before the local instruction.
   Compare the result to the synchronized source, never the archive. *)
Definition c_frame s pid := forall program a,
  ProgramLink.linked = Some program -> visible_mapping s (Some pid) = mapping (host_of s) ->
  (forall p st, current_process s pid = Some p -> life p = Running st ->
    Mem.valid_block (state_mem st) a /\ apart_stack below_main a st) ->
  forall whole : Prop, (whole -> forall bytes, mapping (host_of s) = Some (shared_view a bytes) -> ~ holds (host_of s) pid) ->
  forall p st fresh, current_process s pid = Some p -> life p = Running st ->
  import_shared (mapping (host_of s)) (state_mem st) = Some fresh -> forall next reduced,
  reduce MmapGuard.linux_step (globalenv program) pid p (host_of s) (with_mem st fresh) CStep (Running next) reduced ->
  mapping (host_of s) <> None -> ticket_effect whole a fresh (state_mem next).

(* Replaying the same archived process may import a different snapshot.
   A private instruction is enabled for every such snapshot. Inside the
   mutex the scheduler preserves the actual snapshot instead. *)
From SemFlow Require Import ProcessSleep ProductionPeer ProductionOrdinary.
Definition replay_context s pid before :=
  current_process before pid = current_process s pid /\
  PTree.get pid (pending_sleeps (runtime before)) = PTree.get pid (pending_sleeps (runtime s)) /\
  backing_frame (visible_mapping s (Some pid)) (visible_mapping before (Some pid)).
Definition can_replay s pid := forall program ext before, ProgramLink.linked = Some program ->
  replay_context s pid before -> pid_enabled program ext pid before.
Definition c_ticket s pid := c_frame s pid /\ (holds (host_of s) pid \/ can_replay s pid).

Definition local_effect st fresh next := forall a, Mem.valid_block (state_mem st) a ->
  apart_stack below_main a st -> keeps_block a fresh (state_mem next).

Lemma ordinary_ticket program s pid p st next view :
  ProgramLink.linked = Some program -> current_process s pid = Some p -> life p = Running st ->
  ordinary_view_step (globalenv program) (st,visible_mapping s (Some pid)) E0 (next,view) ->
  (forall fresh, import_shared (visible_mapping s (Some pid)) (state_mem st) = Some fresh ->
    forall a, Mem.valid_block (state_mem st) a -> apart_stack below_main a st ->
    forall whole : Prop, (whole -> forall bytes, visible_mapping s (Some pid) = Some (shared_view a bytes) -> ~ holds (host_of s) pid) ->
    Mem.unchanged_on (protected_bytes whole a) fresh (state_mem next)) -> c_frame s pid.
Proof.
  intros Linked Found Live Move Frame prog a Link Visible Safe whole Permit q src fresh Present Active Import out reduced Reduce Mapped.
  assert (prog = program) as -> by congruence.
  change (current_process s pid = Some q) in Present. rewrite Found in Present. injection Present as <-.
  rewrite Live in Active. injection Active as <-. rewrite <- Visible in Import, Permit.
  inversion Move as [from to old new synced Before Step Export]; subst.
  assert (synced = fresh) as -> by congruence.
  destruct (ProcessLinuxFile.linux_enabled_reduction_forced _ _ _ _ _ _ _ _ _
    (MmapGuard.LinuxOrdinary _ _ _ Step) Reduce) as (_ & Eq & _). injection Eq as ->.
  left. exact (Frame fresh Import a (proj1 (Safe p st Found Live)) (proj2 (Safe p st Found Live)) whole Permit).
Qed.

Lemma local_ticket program s pid p st next view :
  ProgramLink.linked = Some program -> current_process s pid = Some p -> life p = Running st ->
  ordinary_view_step (globalenv program) (st,visible_mapping s (Some pid)) E0 (next,view) ->
  (forall fresh, import_shared (visible_mapping s (Some pid)) (state_mem st) = Some fresh ->
    local_effect st fresh next) -> c_frame s pid.
Proof.
  intros Linked Found Live Move Frame. eapply ordinary_ticket; [exact Linked|exact Found|exact Live|exact Move|].
  intros fresh Import a Valid Stack whole _. eapply Mem.unchanged_on_implies; [exact (Frame fresh Import a Valid Stack)|].
  intros x z [Eq _] _. exact Eq.
Qed.

Lemma stack_blocks ge a e : apart_env a e -> ~ block_in_ranges (blocks_of_env ge e) a.
Proof.
  intros Safe (lo & hi & Hit). unfold blocks_of_env in Hit. apply in_map_iff in Hit as ([id [x ty]] & Eq & In).
  cbn [block_of_binding] in Eq. injection Eq as -> _ _. exact (Safe id a ty (PTree.elements_complete _ _ _ In) eq_refl).
Qed.

(* A control-specific certificate is needed only for stores. Allocations
   and the release of an entire local environment are uniform. *)
Definition stack_edit ge st := forall fresh a, apart_stack below_main a st ->
  ~ edited_block ge (with_mem st fresh) a.

From VST.veric Require Clight_lemmas.

Lemma stack_store ge f k e te m lhs rhs id slot ty ofs bf :
  below_main f -> PTree.get id e = Some (slot,ty) ->
  (forall fresh, eval_lvalue ge e te fresh lhs slot ofs bf) ->
  stack_edit ge (State f (Sassign lhs rhs) k e te m).
Proof.
  intros Below At Eval fresh a [Safe _] (off & field & Lhs).
  pose proof (Clight_lemmas.eval_lvalue_fun (Eval fresh) Lhs) as Same.
  injection Same as Eq _ _. exact (Safe Below id slot ty At Eq).
Qed.

Lemma stack_return ge f k e te m ret : below_main f -> stack_edit ge (State f (Sreturn ret) k e te m).
Proof. intros Below fresh a [Safe _]. exact (stack_blocks ge a e (Safe Below)). Qed.

Lemma stack_skip ge f k e te m : below_main f -> stack_edit ge (State f Sskip k e te m).
Proof. intros Below fresh a [Safe _] [_ Freed]. exact (stack_blocks ge a e (Safe Below) Freed). Qed.

Lemma edit_effect ge st v next view : ordinary_view_step ge (st,v) E0 (next,view) -> stack_edit ge st ->
  forall fresh, import_shared v (state_mem st) = Some fresh -> local_effect st fresh next.
Proof.
  intros Move Edit fresh Import a Valid Stack. inversion Move as [from to old new synced Before Step Export]; subst.
  assert (synced = fresh) as -> by congruence.
  pose proof (private_clight _ _ _ _ (MmapGuard.LinuxOrdinary _ _ _ Step) (Edit fresh a Stack)) as Frame.
  now destruct st.
Qed.

From SemFlow Require Import ProductionControl ClightControl.
From SemFlow Require SharedProjection.

Definition source_frame program pid (P : ProductionState -> Prop) :=
  (forall s before, P s -> replay_context s pid before -> P before) /\
  forall s, P s -> ProgramLink.linked = Some program -> forall p st next view,
    current_process s pid = Some p -> life p = Running st ->
    ordinary_view_step (globalenv program) (st,visible_mapping s (Some pid)) E0 (next,view) -> c_frame s pid.

Local Lemma replay_control pid parent ep b base c s before :
  at_control pid parent ep b base c s -> replay_context s pid before -> at_control pid parent ep b base c before.
Proof.
  intros (old & bytes & m & Here & Idle & Map & Size & Import) (Process & Queue & View).
  destruct (View b bytes Map) as (now & Fresh & Same).
  exists old,now,m. rewrite Process, Queue. exact (conj Here (conj Idle (conj Fresh (conj (eq_trans Size Same) Import)))).
Qed.

Lemma contract_ticket program ext pid P Q s :
  ProgramLink.linked = Some program -> source_frame program pid P -> local_step_contract program ext pid P Q ->
  P s -> c_ticket s pid.
Proof.
  intros Linked [Replay Frame] Contract Here. split.
  - destruct (Contract _ Here) as (p & st & next & view & Found & Live & Idle & Move & _).
    exact (Frame _ Here Linked p st next view Found Live Move).
  - right. intros prog integration before Link Context. assert (prog = program) as -> by congruence.
    destruct (Contract _ (Replay _ _ Here Context)) as (p & st & next & view & Found & Live & Idle & Move & _).
    eexists _,_. split; [|exact (ordinary_view_enables_production _ _ _ _ _ _ _ _ Linked Found Live Idle Move)].
    reflexivity.
Qed.

Lemma edit_source program pid parent ep b base c :
  (forall m, stack_edit (globalenv program) (c m)) ->
  source_frame program pid (at_control pid parent ep b base c).
Proof.
  intro Edit. split; [apply replay_control|]. intros s (old & bytes & m & Here & _) Linked p st next view Found Live Move.
  rewrite Here in Found. injection Found as <-. cbn [life] in Live. injection Live as <-.
  exact (local_ticket _ _ _ _ _ _ _ Linked Here eq_refl Move (edit_effect _ _ _ _ _ Move (Edit m))).
Qed.

Lemma guarded_source program pid parent ep b base c d G :
  refresh_guard b base G -> guarded_step (globalenv program) G c d ->
  source_frame program pid (at_control pid parent ep b base c).
Proof.
  intros Guard (Step & Source & Target). split; [apply replay_control|]. intros s (old & bytes & m & Here & Idle & Map & Size & Import) Linked p st next view Found Live Move.
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  eapply local_ticket with (next:=d fresh) (view:=Some (shared_view b bytes)); [exact Linked|exact Here|reflexivity| |].
  - rewrite Map. eapply OrdinaryViewStep with (synchronized:=fresh).
    + now rewrite (proj1 (Source m)).
    + rewrite (proj2 (Source m) fresh). exact (Step fresh (Guard _ _ Direct)).
    + rewrite (proj1 (Target fresh)). exact (shared_snapshot_round_trip _ _ _ Refresh).
  - intros sync Before a Valid Stack. rewrite Map, (proj1 (Source m)), Refresh in Before. injection Before as <-.
    rewrite (proj1 (Target fresh)). apply Mem.unchanged_on_refl.
Qed.
