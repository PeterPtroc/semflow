From Coq Require Import Lia List PArith ZArith Strings.Ascii Strings.String.
From compcert Require Import AST Clight Clightdefs Ctypes Globalenvs Integers Maps Memdata Memory Values Errors.
From SemFlow Require Import ProductionExecution ProcessCore ProcessSleep.
From SemFlow Require ConfigLineInput ConfigReadReportIO MainClight MainInput Observation ProductionInput ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Definition fopen_input path mode k m :=
  syscall "fopen"%string (mksignature [AST.Xptr; AST.Xptr] AST.Xptr cc_default)
    [MainInput.path_type; MainInput.path_type] (tptr MainInput.t_file) cc_default [path; mode] k m.
Definition fileno_input f k m :=
  syscall "fileno"%string (mksignature [AST.Xptr] AST.Xint cc_default)
    [tptr MainInput.t_file] tint cc_default [f] k m.
Definition fstat_input fd dst k m :=
  syscall "fstat"%string (mksignature [AST.Xint; AST.Xptr] AST.Xint cc_default)
    [tint; tptr MainInput.t_stat] tint cc_default [Vint fd; dst] k m.

(* Preserve other fields of the host. The opened FILE or fstat/fileno
   return is installed in the selected process's real continuation. *)
Definition file_return s pid p value k m metadata acquired :=
  production_state
    (timed_host (update_life (host_of s) pid p (Running (Returnstate value k m)))
      (monotonic_now (runtime s)) (pending_sleeps (runtime s)))
    (launch s) (active_output s) (disk_input s) (disk_output s)
    (acquired_resources s ++ acquired) (output_handle s) metadata (timeline s) (sigchld_configured s) (pending_sigkills s) (root_mapping_detached s).

Definition register_input s pid f fd :=
  libc_state (Some (open_input pid f fd (input_attributes (launch s))
    (ConfigLineInput.input_stream (disk_input s) false false)))
    (diagnostics (libc s)) (allocations (libc s)).

Definition stat_layout (program : Clight.program) :=
  let env := prog_comp_env program in
  let names := [MainClight._st_dev; MainClight._st_ino; MainClight._st_mode] in
  match PTree.get MainClight._stat env with
  | Some co => Some (co_sizeof co, map (fun id => field_offset env id (co_members co)) names)
  | None => None
  end.

(* Irrelevant stat fields and padding can vary with the concrete file.
   The three fields inspected by open_output are overwritten with the
   attributes of the same inode from which the FILE stream was opened. *)
Inductive store_stat (program : Clight.program) (attr : FileAttributes) :
  mem -> val -> mem -> Prop :=
| StoreStat m m0 m1 m2 m' block ofs size device inode mode bytes :
    stat_layout program = Some (size, [OK (device, Full); OK (inode, Full); OK (mode, Full)]) ->
    Z.of_nat (List.length bytes) = size ->
    Mem.storebytes m block (Ptrofs.unsigned ofs) (map Byte bytes) = Some m0 ->
    Mem.store Mint64 m0 block (Ptrofs.unsigned ofs + device) (Vlong (device_number attr)) = Some m1 ->
    Mem.store Mint64 m1 block (Ptrofs.unsigned ofs + inode) (Vlong (inode_number attr)) = Some m2 ->
    Mem.store Mint32 m2 block (Ptrofs.unsigned ofs + mode) (Vint (mode_bits attr)) = Some m' ->
    store_stat program attr m (Vptr block ofs) m'.

Definition errno_reply p m (err : option Z) m' :=
  (match err with Some n => 0 <= n <= Int.max_signed | None => True end) /\
  ConfigReadReportIO.report_errno p m err m'.

Definition outside_errno ep b := forall ofs, ep <> Vptr b ofs.
Definition errno_initialized m ep := exists e, Mem.loadv Mint32 m ep = Some (Vint e).

(* These replies can write the stat slot and errno. They preserve all
   permissions in the caller's existing blocks. *)
Definition input_memory_frame ep (writes : block -> Prop) before after :=
  Mem.unchanged_on (fun b _ => outside_errno ep b /\ ~ writes b) before after /\
  (forall b ofs p, Mem.perm before b ofs Cur p -> Mem.perm after b ofs Cur p) /\
  ((forall b, writes b -> outside_errno ep b) ->
    errno_initialized before ep -> errno_initialized after ep).

Lemma input_memory_frame_trans ep writes m1 m2 m3 :
  input_memory_frame ep writes m1 m2 -> input_memory_frame ep writes m2 m3 ->
  input_memory_frame ep writes m1 m3.
Proof.
  intros (Before & Perm1 & Err1) (After & Perm2 & Err2). split.
  - eapply Mem.unchanged_on_trans; eassumption.
  - split; [intros; auto|]. intros Outside Initial. apply Err2, Err1; assumption.
Qed.

Lemma input_memory_frame_weaken ep writes more m m' :
  (forall b, writes b -> more b) -> input_memory_frame ep writes m m' -> input_memory_frame ep more m m'.
Proof.
  intros Subset (Same & Perm & Err). split.
  - eapply Mem.unchanged_on_implies; [exact Same |]. intros b ofs [Private Unwritten] _. auto.
  - split; [exact Perm|]. intros Outside. apply Err. intros b Written. exact (Outside b (Subset b Written)).
Qed.

Lemma errno_reply_frames_memory p m m' err writes :
  ConfigReadReportIO.report_errno p m err m' -> input_memory_frame (errno_cell p) writes m m'.
Proof.
  destruct err as [err|]; cbn [ConfigReadReportIO.report_errno]; intro Reply.
  - unfold set_errno in Reply. destruct (errno_cell p) as [| | | | |b ofs] eqn:Ptr; cbn [Mem.storev] in Reply; try discriminate.
    split.
    + eapply Mem.store_unchanged_on; [exact Reply|]. intros i Range [Private _]. exact (Private ofs eq_refl).
    + split.
      * intros. eapply Mem.perm_store_1; eassumption.
      * intros _ _. exists (Int.repr err).
        cbn [Mem.loadv]. exact (Mem.load_store_same _ _ _ _ _ _ Reply).
  - subst m'. split; [apply Mem.unchanged_on_refl|]. tauto.
Qed.

Lemma store_stat_frames_memory program attr m b ofs m' ep :
  store_stat program attr m (Vptr b ofs) m' -> input_memory_frame ep (eq b) m m'.
Proof.
  inversion 1 as [before cleared with_dev with_inode after dst offset size dev inode mode bytes
    Layout Length Clear Dev Inode Mode]; subst. split.
  - eapply Mem.unchanged_on_trans; [eapply Mem.storebytes_unchanged_on; [exact Clear|]|].
    { intros i Range [_ Unwritten]. exact (Unwritten eq_refl). }
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Dev|]|].
    { intros i Range [_ Unwritten]. exact (Unwritten eq_refl). }
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Inode|]|].
    { intros i Range [_ Unwritten]. exact (Unwritten eq_refl). }
    eapply Mem.store_unchanged_on; [exact Mode|]. intros i Range [_ Unwritten]. exact (Unwritten eq_refl).
  - split.
    + intros peer offset' p Perm.
      eapply Mem.perm_store_1; [exact Mode|]. eapply Mem.perm_store_1; [exact Inode|].
      eapply Mem.perm_store_1; [exact Dev|]. eapply Mem.perm_storebytes_1; eassumption.
    + intros Outside (old & Load).
      pose proof (Outside b eq_refl) as Apart.
      destruct ep as [| | | | |peer position]; try discriminate Load.
      assert (Different : peer <> b) by (intro Same; subst peer; exact (Apart position eq_refl)).
      exists old. cbn [Mem.loadv] in Load |- *.
      rewrite (Mem.load_store_other _ _ _ _ _ _ Mode) by (left; exact Different).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Inode) by (left; exact Different).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Dev) by (left; exact Different).
      rewrite (Mem.load_storebytes_other _ _ _ _ _ Clear) by (left; exact Different).
      exact Load.
Qed.

Inductive input_management program : positive -> ExternalReply -> ProductionState -> ProductionState -> Prop :=
| FopenSuccess s pid p path mode k m allocated reply_mem b fd err :
    current_process s pid = Some p -> life p = Running (fopen_input path mode k m) ->
    input_stream (libc s) = None ->
    c_string_at m path (input_path (launch s)) -> c_string_at m mode [ascii_of_nat 114] ->
    Mem.alloc m 0 1 = (allocated, b) -> 0 <= Int.signed fd ->
    errno_reply p allocated err reply_mem ->
    input_management program pid ExternalOK s
      (file_return s pid p (Vptr b Ptrofs.zero) k reply_mem (register_input s pid (Vptr b Ptrofs.zero) fd)
        [Observation.resource Observation.FileHandle (Pos.to_nat b)])
| FopenFailure s pid p path mode k m m' err :
    current_process s pid = Some p -> life p = Running (fopen_input path mode k m) ->
    input_stream (libc s) = None ->
    c_string_at m path (input_path (launch s)) -> c_string_at m mode [ascii_of_nat 114] ->
    0 < err <= Int.max_signed -> set_errno p m err = Some m' ->
    input_management program pid ExternalFailed s (file_return s pid p Vnullptr k m' (libc s) [])
| FilenoInput s pid p f k m :
    current_process s pid = Some p -> life p = Running (fileno_input (stream_pointer f) k m) ->
    input_stream (libc s) = Some f -> stream_owner f = pid ->
    input_management program pid ExternalOK s
      (file_return s pid p (Vint (stream_descriptor f)) k m (libc s) [])
| FstatInputSuccess s pid p f dst k m info m' err :
    current_process s pid = Some p -> life p = Running (fstat_input (stream_descriptor f) dst k m) ->
    input_stream (libc s) = Some f -> stream_owner f = pid ->
    store_stat program (stream_attributes f) m dst info -> errno_reply p info err m' ->
    input_management program pid ExternalOK s (file_return s pid p (int_arg 0) k m' (libc s) [])
| FstatInputFailure s pid p f dst k m m' err :
    current_process s pid = Some p -> life p = Running (fstat_input (stream_descriptor f) dst k m) ->
    input_stream (libc s) = Some f -> stream_owner f = pid ->
    0 < err <= Int.max_signed -> set_errno p m err = Some m' ->
    input_management program pid ExternalFailed s (file_return s pid p (int_arg (-1)) k m' (libc s) []).

Definition integrate_input_management ext := runtime_integration (kernel_points ext)
  (fun program pid reply s s' => (mapping (host_of s) = None /\ input_management program pid reply s s') \/
    external_call ext program pid reply s s').

Theorem input_management_projects program ext pid reply s s' :
  PTree.get pid (pending_sleeps (runtime s)) = None -> mapping (host_of s) = None ->
  input_management program pid reply s s' ->
  production_step program (integrate_input_management ext) s (ExternalEvent pid reply) s'.
Proof.
  intros Idle Unmapped Step. inversion Step; subst.
  all: eapply ProductionExternal; [eassumption | eassumption | exact Idle | reflexivity | left; now split].
Qed.

Theorem input_management_preserves_images program pid reply s s' :
  input_management program pid reply s s' ->
  launch s' = launch s /\ disk_input s' = disk_input s /\ disk_output s' = disk_output s.
Proof. destruct 1; repeat split. Qed.

Theorem input_management_binds_stream program pid reply s s' f :
  input_management program pid reply s s' -> input_stream (libc s) = None -> input_stream (libc s') = Some f ->
  stream_owner f = pid /\ stream_attributes f = input_attributes (launch s) /\
  stream_state f = ConfigLineInput.input_stream (disk_input s) false false.
Proof.
  intros Step Closed Opened. destruct Step;
    cbn [file_return libc register_input input_stream] in Opened;
    try solve [rewrite Closed in Opened; discriminate Opened].
  injection Opened as <-. repeat split.
Qed.

Theorem linked_stat_layout program : ProgramLink.linked = Some program ->
  stat_layout program = Some (128, [OK (0, Full); OK (8, Full); OK (16, Full)]).
Proof.
  assert (Check : option_map stat_layout ProgramLink.linked =
      Some (Some (128, [OK (0, Full); OK (8, Full); OK (16, Full)]))) by (vm_compute; reflexivity).
  intro Linked. rewrite Linked in Check. inversion Check. reflexivity.
Qed.

Theorem store_stat_reads_identity program attr before ptr after :
  ProgramLink.linked = Some program -> store_stat program attr before ptr after ->
  exists b ofs, ptr = Vptr b ofs /\
    Mem.load Mint64 after b (Ptrofs.unsigned ofs) = Some (Vlong (device_number attr)) /\
    Mem.load Mint64 after b (Ptrofs.unsigned ofs + 8) = Some (Vlong (inode_number attr)) /\
    Mem.load Mint32 after b (Ptrofs.unsigned ofs + 16) = Some (Vint (mode_bits attr)).
Proof.
  intros Linked Step. pose proof (linked_stat_layout _ Linked) as Layout. clear Linked.
  destruct Step as [m m0 m1 m2 m' b ofs size dev ino mode bytes Actual Len Clear Dev Ino Mode].
  rewrite Layout in Actual. inversion Actual; subst. rewrite Z.add_0_r in Dev.
  exists b, ofs. split; [reflexivity |]. split.
  - erewrite Mem.load_store_other by (exact Mode || (right; left; cbn [size_chunk]; lia)).
    erewrite Mem.load_store_other by (exact Ino || (right; left; cbn [size_chunk]; lia)).
    exact (Mem.load_store_same _ _ _ _ _ _ Dev).
  - split.
    + erewrite Mem.load_store_other by (exact Mode || (right; left; cbn [size_chunk]; lia)).
      exact (Mem.load_store_same _ _ _ _ _ _ Ino).
    + exact (Mem.load_store_same _ _ _ _ _ _ Mode).
Qed.
