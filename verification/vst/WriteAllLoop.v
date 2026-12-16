From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev TraceClight TraceWriteAll WriteAllEntry WriteAllIO
  WriteAllComplete WriteAllShortIO WriteAllErrors WritevMemory.
From SemFlow Require ProcessLinuxFile ProgramLink WaitOracle.

Local Transparent mpred Nveric Sveric.

Inductive WriteAllPhase := WriteAllPending | WriteAllSucceeded | WriteAllFailed.

Definition write_all_assertion caller view b ofs original F expected phase h :=
  let timed := file_timed_host h in
  let w := timed_process_host timed in
  let out := file_output h in
  let pid := file_owner out in
  let fd := file_descriptor out in
  let table := Vptr b ofs in
  PTree.get pid (pending_sleeps timed) = None /\ mapping w = Some view /\ b <> shared_block view /\
  exists p jm pre rem e,
    PTree.get pid (processes w) = Some p /\
    import_shared (Some view) (m_dry jm) = Some (m_dry jm) /\
    WaitOracle.private_wait_cell (Some view) (errno_cell p) /\
    1 <= Zlength rem <= 1024 /\ cursor_ok original pre rem /\
    vectors_frame table pre rem original (errno_cell p) e F (m_phi jm) /\
    match phase with
    | WriteAllPending =>
        expected = file_contents out ++ flatten rem /\
        exists regs,
          regs ! _fd = Some (Vint fd) /\
          regs ! _parts = Some (cursor table pre) /\ regs ! _count = Some (count_val rem) /\
          life p = Running (at_write_all_writev caller regs fd (cursor table pre) (Int.repr (Zlength rem)) (m_dry jm))
    | WriteAllSucceeded =>
        expected = file_contents out /\ life p = Running (Returnstate (Vint Int.zero) caller (m_dry jm))
    | WriteAllFailed =>
        expected = file_contents out ++ flatten rem /\ life p = Running (Returnstate (Vint Int.mone) caller (m_dry jm))
    end.

Theorem scheduled_write_all_reply_preserves_output program caller view b ofs original F expected before result reply :
  ProgramLink.linked = Some program -> is_call_cont caller ->
  write_all_assertion caller view b ofs original F expected WriteAllPending before ->
  ProcessLinuxFile.linux_file_step before (FileWritev result) reply ->
  exists phase finish,
    ProcessLinuxFile.linux_file_c_steps (file_owner (file_output before)) reply finish /\
    file_owner (file_output finish) = file_owner (file_output before) /\
    file_descriptor (file_output finish) = file_descriptor (file_output before) /\
    write_all_assertion caller view b ofs original F expected phase finish.
Proof.
  intros Linked Caller Inv Step.
  destruct before as [[w now sleeps] out].
  set (pid := file_owner out) in *.
  set (fd := file_descriptor out) in *.
  set (table := Vptr b ofs) in *.
  destruct Inv as (Idle & Mapped & Private & p & jm & pre & rem & e & Found & Current & Cell & Bounds & Cursor & Owned & Bytes & regs & Fd & Parts & Count & At).
  set (ret word final := Returnstate (Vint word) caller (m_dry final)).
  set (next l out' := file_host (timed_host (update_life w pid p (Running l)) now sleeps) out').
  assert (Exit : forall phase state jm' e' out',
    file_owner out' = pid -> file_descriptor out' = fd ->
    import_shared (Some view) (m_dry jm') = Some (m_dry jm') ->
    vectors_frame table pre rem original (errno_cell p) e' F (m_phi jm') ->
    (phase = WriteAllSucceeded /\ expected = file_contents out' /\ state = ret Int.zero jm' \/
     phase = WriteAllFailed /\ expected = file_contents out' ++ flatten rem /\ state = ret Int.mone jm') ->
    ProcessLinuxFile.linux_file_c_steps pid reply (next state out') ->
    exists phase finish,
      ProcessLinuxFile.linux_file_c_steps pid reply finish /\ file_owner (file_output finish) = pid /\
      file_descriptor (file_output finish) = fd /\ write_all_assertion caller view b ofs original F expected phase finish).
  { intros phase state jm' e' out' Owner Descriptor Synced Own Route Path.
    destruct Route as [[-> [Output ->]] | [-> [Output ->]]].
    - exists WriteAllSucceeded, (next (ret Int.zero jm') out').
      refine (conj Path (conj Owner (conj Descriptor _))).
      unfold write_all_assertion, next. cbn [file_timed_host timed_process_host file_output pending_sleeps].
      rewrite Owner. refine (conj Idle (conj Mapped (conj Private _))).
      exists (process (parent_pid p) (errno_cell p) (Running (ret Int.zero jm'))), jm', pre, rem, e'.
      exact (conj (PTree.gss _ _ _) (conj Synced (conj Cell (conj Bounds (conj Cursor (conj Own (conj Output eq_refl))))))).
    - exists WriteAllFailed, (next (ret Int.mone jm') out').
      refine (conj Path (conj Owner (conj Descriptor _))).
      unfold write_all_assertion, next. cbn [file_timed_host timed_process_host file_output pending_sleeps].
      rewrite Owner. refine (conj Idle (conj Mapped (conj Private _))).
      exists (process (parent_pid p) (errno_cell p) (Running (ret Int.mone jm'))), jm', pre, rem, e'.
      exact (conj (PTree.gss _ _ _) (conj Synced (conj Cell (conj Bounds (conj Cursor (conj Own (conj Output eq_refl))))))). }
  assert (Retry : forall regs' jm' pre' rem' e' out',
    file_owner out' = pid -> file_descriptor out' = fd ->
    import_shared (Some view) (m_dry jm') = Some (m_dry jm') ->
    1 <= Zlength rem' <= 1024 -> cursor_ok original pre' rem' ->
    vectors_frame table pre' rem' original (errno_cell p) e' F (m_phi jm') ->
    expected = file_contents out' ++ flatten rem' ->
    regs' ! _fd = Some (Vint fd) -> regs' ! _parts = Some (cursor table pre') -> regs' ! _count = Some (count_val rem') ->
    ProcessLinuxFile.linux_file_c_steps pid reply
      (next (at_write_all_writev caller regs' fd (cursor table pre') (Int.repr (Zlength rem')) (m_dry jm')) out') ->
    exists phase finish,
      ProcessLinuxFile.linux_file_c_steps pid reply finish /\ file_owner (file_output finish) = pid /\
      file_descriptor (file_output finish) = fd /\ write_all_assertion caller view b ofs original F expected phase finish).
  { intros regs' jm' pre' rem' e' out' Owner Descriptor Synced Bounds' Cursor' Own Output Fd' Parts' Count' Path.
    eexists WriteAllPending, _. refine (conj Path (conj Owner (conj Descriptor _))).
    unfold write_all_assertion, next. cbn [file_timed_host timed_process_host file_output pending_sleeps].
    rewrite Owner, Descriptor. refine (conj Idle (conj Mapped (conj Private _))).
    exists (process (parent_pid p) (errno_cell p) (Running
      (at_write_all_writev caller regs' fd (cursor table pre') (Int.repr (Zlength rem')) (m_dry jm')))), jm', pre', rem', e'.
    refine (conj (PTree.gss _ _ _) (conj Synced (conj Cell (conj Bounds' (conj Cursor' (conj Own (conj Output _))))))).
    exists regs'. exact (conj Fd' (conj Parts' (conj Count' eq_refl))). }
  destruct result as [[|n] | |error].
  - destruct (scheduled_write_all_zero_transfer_fails program w now sleeps out p caller regs jm view table pre rem original e F reply
      Linked Caller Idle Found At Mapped Current Cell I Bounds Cursor Owned Step) as (final & Path & Synced & _ & Own).
    eapply Exit with (phase := WriteAllFailed) (jm' := final) (e' := Int.repr 5);
      [reflexivity | reflexivity | exact Synced | exact Own | right; exact (conj eq_refl (conj Bytes eq_refl)) | exact Path].
  - pose proof (scheduled_write_all_transferred_reply w now sleeps out p caller regs jm view table pre rem original e F (S n) reply
      Found At Mapped Current I Bounds Cursor Owned Step) as (_ & Range & _).
    destruct (Nat.eq_dec (S n) (List.length (flatten rem))) as [Full | Short].
    + rewrite Full in Step.
      pose proof (scheduled_write_all_full_reply_returns program w now sleeps out p caller regs jm view table pre rem original e F reply
          Linked Caller Idle Found At Parts Count Mapped Current I Bounds Cursor Owned Step) as Path.
      eapply Exit with (phase := WriteAllSucceeded) (jm' := jm) (e' := e)
        (out' := output_file pid fd (file_contents out ++ flatten rem));
        [reflexivity | reflexivity | exact Current | exact Owned | left; exact (conj eq_refl (conj Bytes eq_refl)) | exact Path].
    + destruct (scheduled_write_all_short_transfer_retries_suffix program w now sleeps out p caller regs jm view b ofs pre rem original
        e F (S n) reply Linked Idle Found At Fd Parts Count Mapped Private Current Bounds Cursor Owned ltac:(lia) Step)
        as (final & pre' & rem' & regs' & Path & Synced & _ & Bounds' & Cursor' & Suffix & Fd' & Parts' & Count' & Own & _).
      eapply Retry with (regs' := regs') (jm' := final) (pre' := pre') (rem' := rem') (e' := e)
        (out' := output_file pid fd (file_contents out ++ firstn (S n) (flatten rem)));
        try reflexivity; try eassumption; [lia |].
      cbn [file_contents]. rewrite Bytes, Suffix, <- app_assoc, firstn_skipn. reflexivity.
  - destruct (scheduled_write_all_interrupted_retries program w now sleeps out p caller regs jm view table pre rem original e F reply
      Linked Caller Idle Found At Fd Parts Count Mapped Current Cell I Bounds Cursor Owned Step)
      as (final & Path & Synced & _ & Own).
    set (regs' := write_all_errno_regs regs (errno_cell p) (Int.repr 4)).
    eapply Retry with (regs' := regs') (e' := Int.repr 4) (out' := out); try reflexivity; try eassumption;
      unfold regs', write_all_errno_regs; do 4 (rewrite PTree.gso by discriminate); assumption.
  - destruct (scheduled_write_all_negative_transfer_routes program w now sleeps out p caller regs jm view table pre rem original e F
      (WritevFailed error) error reply Linked Caller Idle Found At Mapped Current Cell Owned eq_refl Step)
      as (final & Path & Synced & _ & Own & Route).
    assert (NoRetry : Int.eq (Int.repr error) (Int.repr 4) = false).
    { destruct (Int.eq _ _); [pose proof (proj1 Route eq_refl) as Impossible; discriminate Impossible | reflexivity]. }
    cbn zeta in Path. unfold write_all_negative_target in Path. rewrite NoRetry in Path.
    eapply Exit with (phase := WriteAllFailed) (jm' := final) (e' := Int.repr error);
      [reflexivity | reflexivity | exact Synced | exact Own | right; exact (conj eq_refl (conj Bytes eq_refl)) | exact Path].
Qed.
