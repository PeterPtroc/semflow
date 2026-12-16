From Coq Require Import List ZArith Lia Relation_Operators.
From compcert Require Import AST Ctypes Clight Clightdefs Coqlib Events Globalenvs Integers Maps Memdata Memory Values.
From compcert Require Smallstep.
From SemFlow Require Import BufferClight BufferCheckExecution ProcessCore ProcessLinuxFile.
From SemFlow Require ClightLocal MainMmap MmapGuard ProcessSequential ProgramLink SharedProjection.

Import ListNotations.
Local Open Scope Z_scope.
Local Notation rename := BufferCheckExecution.rename_buffer.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation word x := (Vint (Int.repr x)).
Local Notation buf := (tptr (Tstruct _Buffer noattr)).

Definition marked_words m b na nb :=
  Mem.load Mint32 m b 4 = Some (word na) /\
  Mem.load Mint32 m b 8 = Some (word nb) /\ (na = 32 \/ nb = 32).

(* Include an interruption between any two individual scalar stores,
   even before task_copy has finished copying a single slot. *)
Definition slot_stores b := clos_refl_trans_1n mem (fun m m' =>
  exists ch ofs v, 16 <= ofs /\ Mem.store ch m b ofs v = Some m').

Theorem interrupted_shift_marker b m marked cut cap na nb (lane : bool) :
  buffer_words m b cap na nb ->
  Mem.store Mint32 m b (if lane then 8 else 4) (word 32) = Some marked ->
  slot_stores b marked cut ->
  marked_words cut b (if lane then na else 32) (if lane then 32 else nb).
Proof.
  intros (_ & A & B) Store Prefix.
  assert (Kept : forall ofs, ofs + 4 <= 16 ->
    Mem.load Mint32 cut b ofs = Mem.load Mint32 marked b ofs).
  { clear Store. intros ofs Bound.
    induction Prefix as [m0|m0 mid last (ch & pos & v & Far & Write) Tail IH]; [reflexivity|].
    rewrite IH. eapply Mem.load_store_other; [exact Write|right; left; cbn [size_chunk]; lia]. }
  unfold marked_words. rewrite !Kept by lia.
  destruct lane; cbn in Store; repeat split;
    first [rewrite (Mem.load_store_same _ _ _ _ _ _ Store); reflexivity
      |rewrite (Mem.load_store_other _ _ _ _ _ _ Store) by (cbn [size_chunk]; lia); assumption
      |auto].
Qed.

Definition linked_get := ProgramLink.rename_func rename f_buffer_get.
Definition linked_put := ProgramLink.rename_func rename f_buffer_put.

Local Lemma marked_entry program b m na nb k f args rest te :
  ProgramLink.linked = Some program -> marked_words m b na nb ->
  function_entry2 (globalenv program) f args m empty_env te m ->
  PTree.get _buffer te = Some (ptr b) ->
  fn_body f = Ssequence
    (Scall None (Evar (rename _check) (Tfunction [buf] tvoid cc_default)) [Etempvar _buffer buf]) rest ->
  exists cont, unchanged_c_steps (globalenv program) (Callstate (Internal f) args k m)
    (Callstate marker_exit [Vint Int.one] cont m).
Proof.
  intros Linked (A & B & Marker) Entry Base Code.
  pose proof linked_buffer_check_symbols as Sites. rewrite Linked in Sites.
  destruct Sites as (_ & _ & Found). unfold resolves in Found.
  destruct (Genv.find_symbol (globalenv program) (rename _check)) as [g|] eqn:Symbol; [|contradiction].
  destruct (linked_marked_check_executes _ _ _ _ _ (Kcall None f empty_env te (Kseq rest k))
    Linked A B Marker) as (cont & Exit).
  exists cont. eapply rt1n_trans; [split; [apply ClightLocal.step_internal_function; exact Entry|reflexivity]|].
  rewrite Code. eapply rt1n_trans; [split; [apply ClightLocal.step_seq|reflexivity]|].
  eapply rt1n_trans with (y := Callstate (Internal linked_check) [ptr b]
    (Kcall None f empty_env te (Kseq rest k)) m); [split; [|reflexivity]|exact Exit].
  eapply ClightLocal.step_call with (vf := ptr g) (tyargs := [buf]) (tyres := tvoid)
    (cconv := cc_default) (fd := Internal linked_check) (vargs := [ptr b]);
    [reflexivity| | |exact Found|reflexivity].
  - eapply eval_Elvalue with (loc := g) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Symbol]|now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := ptr b); [constructor; exact Base|reflexivity|constructor].
Qed.

Local Ltac enter_buffer :=
  intros Link Mark; eapply marked_entry; [exact Link|exact Mark| | |reflexivity];
  [apply function_entry2_intro;
    [repeat (apply list_norepet_cons; [simpl; intuition discriminate|]); apply list_norepet_nil
    |vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate|]); apply list_norepet_nil
    |unfold list_disjoint; vm_compute; intros param temp Param Temp ->; intuition congruence
    |constructor|reflexivity]
  |repeat first [rewrite PTree.gss|rewrite PTree.gso by discriminate]; reflexivity].

(* Neither caller reads a slot, a task argument, or a capacity before
   checking the marker. In particular a duplicated [B,B] is never used. *)
Theorem linked_marked_get_exits program b m na nb k lane task :
  ProgramLink.linked = Some program -> marked_words m b na nb ->
  exists cont, unchanged_c_steps (globalenv program)
    (Callstate (Internal linked_get) [ptr b; lane; task] k m)
    (Callstate marker_exit [Vint Int.one] cont m).
Proof. enter_buffer. Qed.

Theorem linked_marked_put_exits program b m na nb k task :
  ProgramLink.linked = Some program -> marked_words m b na nb ->
  exists cont, unchanged_c_steps (globalenv program)
    (Callstate (Internal linked_put) [ptr b; task] k m)
    (Callstate marker_exit [Vint Int.one] cont m).
Proof. enter_buffer. Qed.

Definition buffer_attempt b f args :=
  (f = linked_check /\ args = [ptr b]) \/
  (f = linked_get /\ exists lane task, args = [ptr b; lane; task]) \/
  (f = linked_put /\ exists task, args = [ptr b; task]).

Local Lemma refresh_idempotent region raw m :
  import_shared region raw = Some m -> import_shared region m = Some m.
Proof.
  destruct region as [[b bytes]|]; [|reflexivity]. intro Import.
  destruct (SharedProjection.import_new_backing _ _ bytes _ _ eq_refl Import)
    as (fresh & Direct & Again). congruence.
Qed.

(* The first scheduled step imports the current mapping even if the
   caller's saved memory predates the interrupted shift. *)
Local Lemma import_then_exit ge region raw m f args k cont :
  import_shared region raw = Some m ->
  unchanged_c_steps ge (Callstate (Internal f) args k m)
    (Callstate marker_exit [Vint Int.one] cont m) ->
  Smallstep.star ProcessSequential.ordinary_view_step ge
    (Callstate (Internal f) args k raw, region) E0
    (Callstate marker_exit [Vint Int.one] cont m, region).
Proof.
  intros Import Steps. inversion Steps as [|mid last First Tail]; subst.
  destruct First as [Step Same].
  eapply Smallstep.star_left with (s2 := (mid, region)) (t1 := E0) (t2 := E0); [| |reflexivity].
  - apply ProcessSequential.OrdinaryViewStep with (synchronized := m).
    + exact Import.
    + exact Step.
    + rewrite <- Same. exact (shared_snapshot_round_trip _ _ _ Import).
  - apply unchanged_c_steps_view; [exact Tail|].
    rewrite <- Same. exact (refresh_idempotent _ _ _ Import).
Qed.

(* A scheduled rejection is a real process exit. The wait status is
   1 << 8, Linux applies SEM_UNDO and deletes the process adjustment,
   and no shared-memory writes are undone. *)
Theorem marked_check_exits program w pid p b raw m na nb k f args :
  ProgramLink.linked = Some program -> buffer_attempt b f args ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (Callstate (Internal f) args k raw) ->
  import_shared (mapping w) raw = Some m -> marked_words m b na nb ->
  exists before,
    MainMmap.linux_c_steps (globalenv program) pid w before /\
    schedule MmapGuard.linux_step (globalenv program) before pid (Exited Int.one)
      (update_life (exit_semantics w pid) pid p (Zombie (Int.repr 256))).
Proof.
  intros Link Attempt Found Live Import Marker.
  assert (Steps : exists cont, unchanged_c_steps (globalenv program)
    (Callstate (Internal f) args k m) (Callstate marker_exit [Vint Int.one] cont m)).
  { destruct Attempt as [(-> & ->)|[(-> & lane & task & ->)|(-> & task & ->)]].
    - destruct Marker as (A & B & Mark). exact (linked_marked_check_executes _ _ _ _ _ k Link A B Mark).
    - exact (linked_marked_get_exits _ _ _ _ _ k lane task Link Marker).
    - exact (linked_marked_put_exits _ _ _ _ _ k task Link Marker). }
  destruct Steps as (cont & Path).
  pose proof (import_then_exit _ _ _ _ _ _ _ _ Import Path) as View.
  pose proof (ProcessSequential.ordinary_view_path_schedules _ pid _ _ View w p Found Live eq_refl) as Run.
  set (request := Callstate marker_exit [Vint Int.one] cont m).
  set (before := ProcessSequential.install_view w pid p (request, mapping w)).
  exists before. split.
  - change (ProcessSequential.scheduled_c_steps (globalenv program) pid w before) in Run.
    clearbody before. clear -Run. induction Run as [w|w mid last Step Tail IH]; [constructor|].
    eapply rt1n_trans; [exact (MmapGuard.stock_schedule_is_linux_schedule _ _ _ _ _ Step)|exact IH].
  - set (caller := process (parent_pid p) (errno_cell p) (Running request)).
    replace (update_life (exit_semantics w pid) pid p (Zombie (Int.repr 256))) with
      (update_life (exit_semantics before pid) pid caller (Zombie (encoded_exit_status Int.one))).
    + eapply Scheduled with (original := request) (synchronized := m) (w' := exit_semantics before pid)
        (l := Zombie (encoded_exit_status Int.one)) (region := mapping before).
      * apply PTree.gss.
      * reflexivity.
      * exact (refresh_idempotent _ _ _ Import).
      * apply ReduceExit.
      * reflexivity.
    + unfold before, caller, ProcessSequential.install_view, update_life, replace_processes, exit_semantics.
      cbn [processes errno_cell mapping parent_pid semaphore_set adjustments fst snd].
      rewrite PTree.set2. reflexivity.
Qed.
