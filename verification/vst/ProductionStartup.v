From Coq Require Import Classical_Prop List ZArith Lia Strings.Ascii.
From compcert Require Import AST Clight Coqlib Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import ProductionExecution ProcessCore ProcessSleep.
From SemFlow Require ClightLocal MainClight MmapGuard ProcessLinuxFile ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.

Local Definition old_blocks m : block -> Z -> Prop := fun b _ => Mem.valid_block m b.

Local Lemma memory_growth_trans m m' m'' :
  Mem.unchanged_on (old_blocks m) m m' -> Mem.unchanged_on (old_blocks m') m' m'' ->
  Mem.unchanged_on (old_blocks m) m m''.
Proof.
  intros Prefix Suffix. eapply Mem.unchanged_on_trans; [exact Prefix |].
  eapply Mem.unchanged_on_implies; [exact Suffix |].
  intros b offset Old Valid. exact Valid.
Qed.

Local Lemma c_string_survives m m' p text :
  Mem.unchanged_on (old_blocks m) m m' -> c_string_at m p text -> c_string_at m' p text.
Proof.
  intros Unchanged [NoNul [b [offset [-> Bytes]]]].
  split; [exact NoNul |]. exists b, offset. split; [reflexivity |].
  eapply Mem.loadbytes_unchanged_on; [exact Unchanged | | exact Bytes].
  unfold old_blocks. intros i Range. eapply Mem.perm_valid_block.
  exact (Mem.loadbytes_range_perm _ _ _ _ _ Bytes i Range).
Qed.

Local Lemma alloc_c_string m text :
  ~ In (ascii_of_nat 0) text ->
  exists m' b, Mem.unchanged_on (old_blocks m) m m' /\ ~ Mem.valid_block m b /\
    c_string_at m' (Vptr b Ptrofs.zero) text.
Proof.
  intro NoNul. set (bytes := map (fun c => Byte (byte_of_ascii c)) text ++ [Byte Byte.zero]).
  set (size := Z.of_nat (length bytes)).
  destruct (Mem.alloc m 0 size) as [allocated b] eqn:Alloc.
  assert (Write : Mem.range_perm allocated b 0 (0 + Z.of_nat (length bytes)) Cur Writable).
  { intros ofs Range. apply Mem.perm_implies with (p1 := Freeable); [|constructor].
    eapply Mem.perm_alloc_2; [exact Alloc | exact Range]. }
  destruct (Mem.range_perm_storebytes _ _ _ bytes Write) as [m' Store].
  exists m', b. split.
  - eapply Mem.unchanged_on_trans.
    + eapply Mem.alloc_unchanged_on; exact Alloc.
    + eapply Mem.storebytes_unchanged_on; [exact Store |].
      intros offset Range. exact (Mem.fresh_block_alloc _ _ _ _ _ Alloc).
  - split; [eapply Mem.fresh_block_alloc; exact Alloc |].
    split; [exact NoNul |]. exists b, Ptrofs.zero. split; [reflexivity |].
    rewrite Ptrofs.unsigned_zero. replace (Z.of_nat (S (length text))) with size.
    + eapply Mem.loadbytes_storebytes_same; exact Store.
    + unfold size, bytes. rewrite length_app, length_map. simpl. lia.
Qed.

Local Lemma store_argv_word m b offset v :
  Mem.valid_access m Mptr b offset Writable ->
  exists m', Mem.store Mptr m b offset v = Some m' /\
    Mem.load Mptr m' b offset = Some (Val.load_result Mptr v).
Proof.
  intro Valid. destruct (Mem.valid_access_store _ _ _ _ v Valid) as [m' Store].
  exists m'. split; [exact Store | eapply Mem.load_store_same; exact Store].
Qed.

Local Lemma alloc_argv_table m b0 b1 b2 :
  exists m' b, Mem.unchanged_on (old_blocks m) m m' /\ ~ Mem.valid_block m b /\
  Mem.load Mptr m' b 0 = Some (Vptr b0 Ptrofs.zero) /\
  Mem.load Mptr m' b 8 = Some (Vptr b1 Ptrofs.zero) /\
  Mem.load Mptr m' b 16 = Some (Vptr b2 Ptrofs.zero) /\
  Mem.load Mptr m' b 24 = Some Vnullptr.
Proof.
  destruct (Mem.alloc m 0 32) as [m0 b] eqn:Alloc.
  assert (Slot : forall ofs, 0 <= ofs <= 24 -> (8 | ofs) -> Mem.valid_access m0 Mptr b ofs Writable).
  { intros ofs Bounds Aligned.
    eapply Mem.valid_access_implies with (p1 := Freeable); [|constructor].
    eapply Mem.valid_access_alloc_same; [exact Alloc | lia | change (ofs + 8 <= 32); lia | exact Aligned]. }
  destruct (store_argv_word m0 b 0 (Vptr b0 Ptrofs.zero) (Slot 0 ltac:(lia) ltac:(exists 0; reflexivity)))
    as [m1 [Store0 Load0]].
  destruct (store_argv_word m1 b 8 (Vptr b1 Ptrofs.zero)) as [m2 [Store1 Load1]].
  { eapply Mem.store_valid_access_1; [exact Store0 |]. apply Slot; [lia | exists 1; reflexivity]. }
  destruct (store_argv_word m2 b 16 (Vptr b2 Ptrofs.zero)) as [m3 [Store2 Load2]].
  { eapply Mem.store_valid_access_1; [exact Store1 |]. eapply Mem.store_valid_access_1; [exact Store0 |].
    apply Slot; [lia | exists 2; reflexivity]. }
  destruct (store_argv_word m3 b 24 Vnullptr) as [m4 [Store3 Load3]].
  { eapply Mem.store_valid_access_1; [exact Store2 |]. eapply Mem.store_valid_access_1; [exact Store1 |].
    eapply Mem.store_valid_access_1; [exact Store0 |]. apply Slot; [lia | exists 3; reflexivity]. }
  exists m4, b.
  assert (Fresh : ~ Mem.valid_block m b) by (eapply Mem.fresh_block_alloc; exact Alloc).
  split.
  - eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Alloc |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Store0 | intros; exact Fresh] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Store1 | intros; exact Fresh] |].
    eapply Mem.unchanged_on_trans.
    + eapply Mem.store_unchanged_on; [exact Store2 | intros; exact Fresh].
    + eapply Mem.store_unchanged_on; [exact Store3 | intros; exact Fresh].
  - split; [exact Fresh |]. repeat split.
    + erewrite Mem.load_store_other by (exact Store3 || (right; left; vm_compute; discriminate)).
      erewrite Mem.load_store_other by (exact Store2 || (right; left; vm_compute; discriminate)).
      erewrite Mem.load_store_other by (exact Store1 || (right; left; vm_compute; discriminate)).
      exact Load0.
    + erewrite Mem.load_store_other by (exact Store3 || (right; left; vm_compute; discriminate)).
      erewrite Mem.load_store_other by (exact Store2 || (right; left; vm_compute; discriminate)).
      exact Load1.
    + erewrite Mem.load_store_other by (exact Store3 || (right; left; vm_compute; discriminate)). exact Load2.
    + exact Load3.
Qed.

Local Lemma alloc_errno m :
  exists m' b, Mem.unchanged_on (old_blocks m) m m' /\ ~ Mem.valid_block m b /\
  Mem.loadv Mint32 m' (Vptr b Ptrofs.zero) = Some (Vint Int.zero) /\ Mem.valid_access m' Mint32 b 0 Writable.
Proof.
  destruct (Mem.alloc m 0 4) as [allocated b] eqn:Alloc.
  assert (Write : Mem.valid_access allocated Mint32 b 0 Writable).
  { eapply Mem.valid_access_implies with (p1 := Freeable); [|constructor].
    eapply Mem.valid_access_alloc_same; [exact Alloc | lia | reflexivity | exists 0; reflexivity]. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint Int.zero) Write) as [m' Store].
  exists m', b. assert (Fresh : ~ Mem.valid_block m b) by (eapply Mem.fresh_block_alloc; exact Alloc).
  split.
  - eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Alloc |].
    eapply Mem.store_unchanged_on; [exact Store | intros; exact Fresh].
  - split; [exact Fresh |]. split.
    + cbn [Mem.loadv]. rewrite Ptrofs.unsigned_zero. exact (Mem.load_store_same _ _ _ _ _ _ Store).
    + eapply Mem.store_valid_access_1; eassumption.
Qed.

Local Fixpoint check_initializers (ge : Genv.t Clight.fundef type) offset data :=
  match data with
  | [] => true
  | item :: rest =>
      (Z.eqb (offset mod Genv.init_data_alignment item) 0 &&
       (match item with Init_addrof name _ =>
          match Genv.find_symbol ge name with Some _ => true | None => false end
        | _ => true end) && check_initializers ge (offset + init_data_size item) rest)%bool
  end.

Local Lemma check_initializers_sound ge offset data :
  check_initializers ge offset data = true -> Genv.init_data_list_aligned offset data /\
  forall name displacement, In (Init_addrof name displacement) data -> exists b, Genv.find_symbol ge name = Some b.
Proof.
  revert offset. induction data as [|item rest IH]; intro offset; [simpl; intuition |].
  cbn [check_initializers]. intro Check.
  apply Bool.andb_true_iff in Check as [Head Tail]. apply Bool.andb_true_iff in Head as [Aligned Symbol].
  destruct (IH _ Tail) as [RestAligned RestSymbols]. split.
  - split; [|exact RestAligned]. apply Z.mod_divide.
    + destruct item; cbn [Genv.init_data_alignment]; discriminate.
    + now apply Z.eqb_eq in Aligned.
  - intros name displacement [Equal|Present]; [|now apply (RestSymbols name displacement)].
    subst item. destruct (Genv.find_symbol ge name); [eauto | discriminate].
Qed.

Local Definition check_program_initializers (p : AST.program Clight.fundef type) :=
  forallb (fun '(_, item) => match item with
    | Gvar v => check_initializers (Genv.globalenv p) 0 (gvar_init v)
    | Gfun _ => true end) (AST.prog_defs p).

Theorem loader_preserves_identifiers p :
  forall id, Genv.find_symbol (Genv.globalenv (loader_program p)) id = Genv.find_symbol (Clight.globalenv p) id.
Proof.
  assert (Names : forall defs (a b : Genv.t Clight.fundef type),
    Genv.genv_symb a = Genv.genv_symb b -> Genv.genv_next a = Genv.genv_next b ->
    Genv.genv_symb (Genv.add_globals a (map loader_definition defs)) = Genv.genv_symb (Genv.add_globals b defs)).
  { induction defs as [|[id def] rest IH]; intros a b Symbols Next; [exact Symbols |].
    cbn [map Genv.add_globals fold_left]. apply IH;
      destruct def as [fn | var]; cbn [loader_definition]; try destruct (Pos.eqb id MainClight._stderr);
      cbn [Genv.add_global Genv.genv_symb Genv.genv_next]; now rewrite Next, ?Symbols. }
  intro id. unfold Genv.find_symbol. f_equal. apply Names; reflexivity.
Qed.

Local Definition check_stderr_storage (p : Clight.program) :=
  match Genv.find_symbol (Clight.globalenv p) MainClight._stderr with
  | Some b => match Genv.find_var_info (Genv.globalenv (loader_program p)) b with
    | Some v => match gvar_init v with
      | [Init_space bytes] => (Z.eqb bytes (size_chunk Mptr) && negb (gvar_readonly v) && negb (gvar_volatile v))%bool
      | _ => false end
    | None => false end
  | None => false end.

Theorem linked_startup_entry program : ProgramLink.linked = Some program ->
  exists globals b fn cell, Genv.init_mem (loader_program program) = Some globals /\
    Genv.find_symbol (Clight.globalenv program) (Ctypes.prog_main program) = Some b /\
    Genv.find_funct_ptr (Clight.globalenv program) b = Some (Internal fn) /\
    Genv.find_symbol (Clight.globalenv program) MainClight._stderr = Some cell /\
    Mem.valid_access globals Mptr cell 0 Writable.
Proof.
  intro Linked.
  assert (Check : option_map (fun p => check_program_initializers (loader_program p) && check_stderr_storage p)%bool
    ProgramLink.linked = Some true) by (vm_compute; reflexivity).
  rewrite Linked in Check. injection Check as InitData. apply Bool.andb_true_iff in InitData as [InitData Stream].
  destruct (Genv.init_mem_exists (loader_program program)) as [globals Init].
  { unfold check_program_initializers in InitData.
    intros id v Present. apply forallb_forall with (x := (id, Gvar v)) in InitData; [|exact Present].
    now apply check_initializers_sound. }
  pose proof ProgramLink.semflow_linked_calls as Checked. rewrite Linked in Checked.
  apply Bool.andb_true_iff in Checked as [Entry _]. unfold ProgramLink.has_entry in Entry.
  clear Linked InitData.
  destruct (PTree.get (Ctypes.prog_main program) (prog_defmap program)) as [[[fn | ef types ret cc] | v] |]
    eqn:Def; try discriminate Entry.
  apply Genv.find_def_symbol in Def as [b [Symbol Body]]. apply Genv.find_funct_ptr_iff in Body.
  unfold check_stderr_storage in Stream.
  destruct (Genv.find_symbol (Clight.globalenv program) MainClight._stderr) as [cell |] eqn:Stderr; try discriminate Stream.
  destruct (Genv.find_var_info (Genv.globalenv (loader_program program)) cell) as [v |] eqn:Var; try discriminate Stream.
  destruct (gvar_init v) as [|i rest] eqn:Initializer; try discriminate Stream.
  destruct i; try discriminate Stream. destruct rest; try discriminate Stream.
  apply Bool.andb_true_iff in Stream as [Stream Vol]. apply Bool.andb_true_iff in Stream as [Bytes Readonly].
  apply Z.eqb_eq in Bytes. apply Bool.negb_true_iff in Vol, Readonly.
  exists globals, b, fn, cell. split; [exact Init |]. split; [exact Symbol |]. split; [exact Body |].
  split; [reflexivity |]. split; [|exists 0; reflexivity].
  pose proof (proj1 (Genv.init_mem_characterization _ _ Var Init)) as Range.
  unfold Genv.perm_globvar in Range. rewrite Initializer, Readonly, Vol in Range.
  rewrite Bytes in Range. exact Range.
Qed.

Local Lemma load_stderr globals cell : Mem.valid_access globals Mptr cell 0 Writable ->
  exists m b,
    Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m /\
    Mem.load Mptr m cell 0 = Some (Vptr b Ptrofs.zero) /\ Mem.valid_pointer m b 0 = true.
Proof.
  intro Cell. destruct (Mem.alloc globals 0 1) as [allocated b] eqn:Alloc.
  assert (Allocated : Mem.valid_access allocated Mptr cell 0 Writable)
    by (eapply Mem.valid_access_alloc_other; eassumption).
  destruct (store_argv_word _ _ _ (Vptr b Ptrofs.zero) Allocated) as [m [Store Load]].
  exists m, b. split.
  - eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Alloc |].
    eapply Mem.store_unchanged_on; [exact Store | intros offset Range [Distinct _]; exact (Distinct eq_refl)].
  - split; [exact Load |]. apply Mem.valid_pointer_nonempty_perm.
    eapply Mem.perm_store_1; [exact Store |]. eapply Mem.perm_implies with (p1 := Freeable); [|repeat constructor].
    eapply Mem.perm_alloc_2; [exact Alloc | lia].
Qed.

Theorem production_startup_layout_exists arguments program call now :
  ProgramLink.linked = Some program -> coherent_paths call -> Z.pos (root_pid call) <= Int.max_signed ->
  ~ In (ascii_of_nat 0) (program_name call) -> ~ In (ascii_of_nat 0) (input_path call) ->
  ~ In (ascii_of_nat 0) (output_path call) -> arguments call ->
  exists s, production_initial_with arguments program call s /\ monotonic_now (runtime s) = now.
Proof.
  intros Linked Coherent Pid ProgramName InputName OutputName Arguments.
  destruct (linked_startup_entry _ Linked) as (globals & main & fn & cell & Initial & Symbol & Function & Cell & Writable).
  destruct (load_stderr _ _ Writable) as (started & stderr & Loader & StderrLoad & StderrValid).
  destruct (alloc_c_string started _ ProgramName) as [m0 [b0 [Preserve0 [Fresh0 String0]]]].
  destruct (alloc_c_string m0 _ InputName) as [m1 [b1 [Preserve1 [Fresh1 String1]]]].
  destruct (alloc_c_string m1 _ OutputName) as [m2 [b2 [Preserve2 [Fresh2 String2]]]].
  destruct (alloc_argv_table m2 b0 b1 b2) as [m3 [argv [Preserve3 [FreshArgv [Load0 [Load1 [Load2 Load3]]]]]]].
  destruct (alloc_errno m3) as [m [err [Preserve4 [ErrFresh [ErrLoad ErrWrite]]]]].
  set (ps := PTree.set (root_pid call) (process None (Vptr err Ptrofs.zero)
      (Running (Callstate (Internal fn) [int_arg 3; Vptr argv Ptrofs.zero] Kstop m))) (PTree.empty _)).
  exists (production_state (timed_host (host ps None None (PTree.empty _)) now (PTree.empty _))
    call None (input_image call) (output_image call) [] None (initial_libc (root_pid call) (Vptr stderr Ptrofs.zero) (fun _ => [])) [] false (PTree.empty _) false).
  split; [|reflexivity]. split; [exact (conj Coherent Arguments) |].
  exists globals, m, main, fn, (Vptr argv Ptrofs.zero), (Vptr err Ptrofs.zero), cell.
  assert (Prefix : Mem.unchanged_on (old_blocks started) started m3).
  { eapply memory_growth_trans; [eapply memory_growth_trans; [eapply memory_growth_trans |] |]; eassumption. }
  assert (LoaderSuffix : Mem.unchanged_on (old_blocks started) started m)
    by (eapply memory_growth_trans; eassumption).
  assert (LiftWord : forall offset v, Mem.load Mptr m3 argv offset = Some v -> Mem.load Mptr m argv offset = Some v).
  { intros offset v Load. eapply Mem.load_unchanged_on; [exact Preserve4 | | exact Load].
      unfold old_blocks. intros i Range. eapply Mem.perm_valid_block.
      exact (proj1 (Mem.load_valid_access _ _ _ _ _ Load) i Range). }
  split; [exact Linked |]. split; [exact Initial |]. split; [exact Cell |].
  split.
  { eapply Mem.unchanged_on_trans; [exact Loader |].
    eapply Mem.unchanged_on_implies; [exact LoaderSuffix |]. intros a offset _ Valid. exact Valid. }
  split; [exact Symbol |]. split; [exact Function |].
  split; [|split; [exact Pid |]].
  - exists argv, Ptrofs.zero. split; [reflexivity |].
    split; [|exact (LiftWord _ _ Load3)].
    intros [|[|[|n]]] text Next; cbn [nth_error] in Next.
    4: destruct n; discriminate Next.
    all: injection Next as <-.
    + exists (Vptr b0 Ptrofs.zero). split; [exact (LiftWord _ _ Load0) |].
      eapply c_string_survives; [|exact String0].
      eapply memory_growth_trans; [eapply memory_growth_trans; [eapply memory_growth_trans |] |]; eassumption.
    + exists (Vptr b1 Ptrofs.zero). split; [exact (LiftWord _ _ Load1) |].
      eapply c_string_survives; [|exact String1]. eapply memory_growth_trans; [eapply memory_growth_trans |]; eassumption.
    + exists (Vptr b2 Ptrofs.zero). split; [exact (LiftWord _ _ Load2) |].
      eapply c_string_survives with (m := m2); [eapply memory_growth_trans; eassumption | exact String2].
  - split.
    + exists err, Ptrofs.zero. split; [reflexivity |]. split.
      * intro Old. apply ErrFresh. eapply Mem.valid_block_unchanged_on; [exact Prefix |].
        eapply Mem.valid_block_unchanged_on; [exact Loader | exact Old].
      * split; [exact ErrLoad | rewrite Ptrofs.unsigned_zero; exact ErrWrite].
    + repeat split. exists stderr, (fun _ => []). split.
      * eapply Mem.load_unchanged_on; [exact LoaderSuffix | | exact StderrLoad].
        intros offset Range. eapply Mem.perm_valid_block. exact (proj1 (Mem.load_valid_access _ _ _ _ _ StderrLoad) offset Range).
      * split.
        { apply Mem.valid_pointer_nonempty_perm in StderrValid. apply Mem.valid_pointer_nonempty_perm.
          eapply Mem.perm_unchanged_on; [exact LoaderSuffix | eapply Mem.perm_valid_block; exact StderrValid | exact StderrValid]. }
        split; [reflexivity |].
        assert (StreamValid : Mem.valid_block started stderr).
        { apply Mem.valid_pointer_nonempty_perm in StderrValid. eapply Mem.perm_valid_block; exact StderrValid. }
        assert (CellValid : Mem.valid_block started cell).
        { eapply Mem.valid_block_unchanged_on; [exact Loader |].
          eapply Mem.perm_valid_block. exact (proj1 Writable 0 ltac:(change (0 <= 0 < 8); lia)). }
        assert (Started0 : forall b, Mem.valid_block started b -> Mem.valid_block m0 b).
        { intros b Valid. eapply Mem.valid_block_unchanged_on; eassumption. }
        assert (Started1 : forall b, Mem.valid_block started b -> Mem.valid_block m1 b).
        { intros b Valid. eapply Mem.valid_block_unchanged_on; [exact Preserve1 | now apply Started0]. }
        assert (Started2 : forall b, Mem.valid_block started b -> Mem.valid_block m2 b).
        { intros b Valid. eapply Mem.valid_block_unchanged_on; [exact Preserve2 | now apply Started1]. }
        assert (StringValid : forall mem b text, c_string_at mem (Vptr b Ptrofs.zero) text -> Mem.valid_block mem b).
        { intros mem b text [_ [b' [offset [Which Bytes]]]]. injection Which as <- <-.
          eapply Mem.perm_valid_block.
          exact (Mem.loadbytes_range_perm _ _ _ _ _ Bytes (Ptrofs.unsigned Ptrofs.zero) ltac:(lia)). }
        assert (TableValid : Mem.valid_block m3 argv).
        { eapply Mem.perm_valid_block. exact (proj1 (Mem.load_valid_access _ _ _ _ _ Load0) 0 ltac:(change (0 <= 0 < 8); lia)). }
        assert (Arg0Valid : Mem.valid_block m3 b0).
        { eapply Mem.valid_block_unchanged_on; [exact Preserve3 |].
          eapply Mem.valid_block_unchanged_on; [exact Preserve2 |].
          eapply Mem.valid_block_unchanged_on; [exact Preserve1 | now apply (StringValid m0 b0 (program_name call))]. }
        assert (Arg1Valid : Mem.valid_block m3 b1).
        { eapply Mem.valid_block_unchanged_on; [exact Preserve3 |].
          eapply Mem.valid_block_unchanged_on; [exact Preserve2 | now apply (StringValid m1 b1 (input_path call))]. }
        assert (Arg2Valid : Mem.valid_block m3 b2).
        { eapply Mem.valid_block_unchanged_on; [exact Preserve3 | now apply (StringValid m2 b2 (output_path call))]. }
        assert (Apart : forall b, ~ Mem.valid_block started b -> Mem.valid_block m3 b ->
          ~ (Mem.valid_block globals b \/ b = err \/ b = cell \/ b = stderr)).
        { intros b Fresh Valid [GlobalBlock | [-> | [-> | ->]]].
          - apply Fresh. eapply Mem.valid_block_unchanged_on; eassumption.
          - exact (ErrFresh Valid).
          - exact (Fresh CellValid).
          - exact (Fresh StreamValid). }
        unfold loader_argument_ownership. exists err, Ptrofs.zero.
        split; [reflexivity |]. split.
        { intro Eq. apply ErrFresh. rewrite Eq. eapply Mem.valid_block_unchanged_on; eassumption. }
        exists argv, Ptrofs.zero. split; [reflexivity |]. split.
        { apply Apart; [intro Old; exact (FreshArgv (Started2 _ Old)) | exact TableValid]. }
        intros [|[|[|n]]] text Next; cbn [nth_error] in Next.
        4: destruct n; discriminate Next.
        -- exists b0, Ptrofs.zero. split; [exact (LiftWord _ _ Load0) | now apply Apart].
        -- exists b1, Ptrofs.zero. split; [exact (LiftWord _ _ Load1) |].
           apply Apart; [intro Old; exact (Fresh1 (Started0 _ Old)) | exact Arg1Valid].
        -- exists b2, Ptrofs.zero. split; [exact (LiftWord _ _ Load2) |].
           apply Apart; [intro Old; exact (Fresh2 (Started1 _ Old)) | exact Arg2Valid].
Qed.

Theorem production_startup_exists program call now :
  ProgramLink.linked = Some program -> coherent_paths call -> Z.pos (root_pid call) <= Int.max_signed ->
  ~ In (ascii_of_nat 0) (program_name call) -> ~ In (ascii_of_nat 0) (input_path call) ->
  ~ In (ascii_of_nat 0) (output_path call) -> argument_strings_fit call ->
  exists s, production_initial program call s /\ monotonic_now (runtime s) = now.
Proof. apply production_startup_layout_exists. Qed.

(* Linux MAX_ARG_STRLEN is 32 pages. The largest supported AArch64
   Linux page is 64 KiB. The bound includes the terminating NUL. *)
Theorem linux_execve_arguments_fit call :
  (forall text, In text [program_name call; input_path call; output_path call] ->
    Z.of_nat (S (List.length text)) <= 32 * 65536) ->
  argument_strings_fit call.
Proof.
  intros Length text Listed. specialize (Length text Listed).
  assert (Target : 32 * 65536 < Ptrofs.modulus) by (vm_compute; reflexivity).
  lia.
Qed.

Local Lemma stack_allocation_exists ge frame m vars :
  exists frame' m', alloc_variables ge frame m vars frame' m' /\
    Mem.unchanged_on (fun _ _ => True) m m'.
Proof.
  revert frame m. induction vars as [|[id ty] rest IH]; intros frame m.
  - exists frame, m. split; [constructor | apply Mem.unchanged_on_refl].
  - destruct (Mem.alloc m 0 (@Ctypes.sizeof ge ty)) as [allocated block] eqn:Allocated.
    destruct (IH (PTree.set id (block, ty) frame) allocated) as [frame' [m' [Rest Frame]]].
    exists frame', m'. split; [econstructor; eassumption |].
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Allocated | exact Frame].
Qed.

Local Definition entry_shape f := (fn_vars f, fn_params f, fn_temps f).

Local Definition main_entry_shape (program : Clight.program) :=
  match PTree.get (Ctypes.prog_main program) (prog_defmap program) with
  | Some (Gfun (Internal fn)) => Some (entry_shape fn)
  | _ => None
  end.

Local Lemma linked_main_entry_shape program : ProgramLink.linked = Some program ->
  main_entry_shape program = Some (entry_shape MainClight.f_main).
Proof.
  assert (Computed : option_map main_entry_shape ProgramLink.linked =
    Some (Some (entry_shape MainClight.f_main))) by (vm_compute; reflexivity).
  intro Linked. now rewrite Linked in Computed; injection Computed.
Qed.

Theorem generated_main_function_entry program b fn argv m :
  ProgramLink.linked = Some program ->
  Genv.find_symbol (Clight.globalenv program) (Ctypes.prog_main program) = Some b ->
  Genv.find_funct_ptr (Clight.globalenv program) b = Some (Internal fn) ->
  exists frame tmps m', function_entry2 (Clight.globalenv program) fn [int_arg 3; argv] m frame tmps m' /\
    Mem.unchanged_on (fun _ _ => True) m m'.
Proof.
  intros Linked Symbol Function.
  pose proof (linked_main_entry_shape _ Linked) as Shape.
  unfold main_entry_shape in Shape.
  destruct (PTree.get (Ctypes.prog_main program) (prog_defmap program)) as [[[entry | ef args ret cc] | v] |]
    eqn:Def; try discriminate Shape.
  apply Genv.find_def_symbol in Def as [b' [Symbol' DefinitionAt]].
  change (Genv.find_symbol (Clight.globalenv program) (Ctypes.prog_main program) = Some b') in Symbol'.
  assert (b' = b) as -> by congruence.
  apply Genv.find_funct_ptr_iff in DefinitionAt.
  change (Genv.find_funct_ptr (Clight.globalenv program) b = Some (Internal entry)) in DefinitionAt.
  rewrite Function in DefinitionAt. injection DefinitionAt as <-.
  injection Shape as Vars Params Temps.
  destruct (stack_allocation_exists (Clight.globalenv program) empty_env m (fn_vars fn))
    as [frame [m' [Allocated Preserved]]].
  eexists frame, _, m'. split; [|exact Preserved].
  eapply function_entry2_intro; try exact Allocated; rewrite ?Vars, ?Params, ?Temps; try reflexivity.
  - vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
  - vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
  - vm_compute. intros x y FromParam FromTemp Same. subst y. intuition congruence.
Qed.

Theorem initial_main_step_enabled program ext call s :
  production_initial program call s -> pid_enabled program ext (root_pid call) s.
Proof.
  intros [_ (globals & m & main & fn & argv & ep & cell & Linked & _ & _ & _ & Symbol & Function & _ & _ & _ &
    Processes & NoView & _ & _ & NoSleeps & _)].
  destruct (generated_main_function_entry _ _ _ argv m Linked Symbol Function) as [frame [temps [m' [Entry Keeps]]]].
  set (pid := root_pid call).
  set (pending := Callstate (Internal fn) [int_arg 3; argv] Kstop m).
  set (p := process None ep (Running pending)).
  set (next := State fn (fn_body fn) Kstop frame temps m').
  assert (Found : current_process s pid = Some p).
  { unfold current_process. rewrite Processes. apply PTree.gss. }
  assert (LocalStep : MmapGuard.linux_step (Clight.globalenv program) pending next).
  { constructor. apply ClightLocal.step_internal_function. exact Entry. }
  set (local := runtime_for s (Some pid)).
  assert (Same : local = runtime s).
  { unfold local, runtime_for. destruct (uses_shared_view s (Some pid)); [reflexivity |].
    unfold host_of in *. destruct (runtime s) as [[ps view sems adj] now requests].
    change (view = None) in NoView. now subst view. }
  set (updated := update_life (host_mapping (host_of s) None) pid p (Running next)).
  assert (Scheduled : production_fragment_step MmapGuard.linux_step (host_of s) pid CStep updated).
  { exists program. split; [exact Linked |]. unfold updated.
    eapply ProcessCore.Scheduled with (w' := host_of s) (original := pending) (synchronized := m);
      try (exact Found || reflexivity).
    - change (import_shared (mapping (host_of s)) m = Some m). now rewrite NoView.
    - change (reduce MmapGuard.linux_step (Clight.globalenv program) pid p (host_of s) pending CStep
         (Running next) (host_of s)). now apply ReduceC.
    - change (export_shared (mapping (host_of s)) m' = Some None). now rewrite NoView. }

  set (host' := timed_host updated (monotonic_now (runtime s)) (pending_sleeps (runtime s))).
  assert (Timed : timed_step MmapGuard.linux_step local (ProcessAction pid CStep) host').
  { rewrite Same. unfold host_of in Scheduled. unfold host'. destruct (runtime s) as [w time sleeps].
    apply ScheduleOrdinary; [rewrite NoSleeps; apply PTree.gempty | exact Scheduled]. }
  destruct (kernel_projection_complete program ext s (ProcessAction pid CStep) host' Timed) as [after [Step _]].
  exists (ProductionExecution.KernelEvent (ProcessAction pid CStep)), after. now split.
Qed.

Theorem production_initial_state_safe program ext call s :
  production_initial program call s -> state_safe program ext call s.
Proof.
  intro Initial. pose proof (initial_main_step_enabled _ ext _ _ Initial) as Enabled.
  destruct Initial as [_ (globals & m & main & fn & argv & ep & cell & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    Processes & _ & _ & _ & _ & _ & _ & Disk & _)].
  unfold state_safe. split; [exact Disk |]. split.
  - set (st := Callstate (Internal fn) [int_arg 3; argv] Kstop m).
    exists (process None ep (Running st)), st. split.
    + unfold current_process. rewrite Processes. apply PTree.gss.
    + split; reflexivity.
  - intros pid p st Found Running. right. left.
    unfold current_process in Found. rewrite Processes in Found.
    destruct (Pos.eq_dec pid (root_pid call)) as [-> | Other]; [exact Enabled |].
    rewrite PTree.gso, PTree.gempty in Found; [discriminate | exact Other].
Qed.

Definition fresh_stack_binding (ge : genv) before after (binding : block * type) :=
  ~ Mem.valid_block before (fst binding) /\ Mem.valid_block after (fst binding) /\
  Mem.range_perm after (fst binding) 0 (@Ctypes.sizeof ge (snd binding)) Cur Freeable.

Local Lemma allocated_variables_keep_old_bytes_for_startup ge frame m vars frame' m' :
  alloc_variables ge frame m vars frame' m' -> Mem.unchanged_on (fun _ _ => True) m m'.
Proof.
  induction 1; [apply Mem.unchanged_on_refl |].
  eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | exact IHalloc_variables].
Qed.

Local Lemma stack_allocation_classifies_bindings ge frame m vars frame' m' :
  alloc_variables ge frame m vars frame' m' ->
  forall id binding, PTree.get id frame' = Some binding ->
    PTree.get id frame = Some binding \/ fresh_stack_binding ge m m' binding.
Proof.
  induction 1 as [frame m | frame m local ty rest allocated b after frame' Alloc Rest IH].
  - intros id binding Found. now left.
  - intros id binding Found. destruct (IH _ _ Found) as [Earlier | Fresh].
    + rewrite PTree.gsspec in Earlier. destruct (peq id local) as [-> | Other]; [right | now left].
      injection Earlier as <-. unfold fresh_stack_binding. cbn [fst snd].
      split; [eapply Mem.fresh_block_alloc; exact Alloc |].
      pose proof (allocated_variables_keep_old_bytes_for_startup _ _ _ _ _ _ Rest) as Keep.
      split.
      * eapply Mem.valid_block_unchanged_on; [exact Keep | eapply Mem.valid_new_block; exact Alloc].
      * intros ofs Range. eapply Mem.perm_unchanged_on; [exact Keep | exact I |].
        eapply Mem.perm_alloc_2; eassumption.
    + right. destruct Fresh as [New [Valid Freeable]]. split; [|now split].
      intro Old. apply New. eapply Mem.valid_block_alloc; eassumption.
Qed.

Theorem function_entry_classifies_private_stack ge fn args m frame tmps m' :
  function_entry2 ge fn args m frame tmps m' ->
  Mem.unchanged_on (fun _ _ => True) m m' /\
  forall id binding, PTree.get id frame = Some binding -> fresh_stack_binding ge m m' binding.
Proof.
  inversion 1 as [NorepetVars NorepetParams Separate Allocated Bound].
  split.
  - eapply allocated_variables_keep_old_bytes_for_startup; exact Allocated.
  - intros id binding Found.
    destruct (stack_allocation_classifies_bindings _ _ _ _ _ _ Allocated _ _ Found) as [NoneHere | Private];
      [now rewrite PTree.gempty in NoneHere | exact Private].
Qed.

Definition entered_main program call before after :=
  exists fn argv errno m frame tmps m',
    current_process before (root_pid call) = Some
      (process None errno (Running (Callstate (Internal fn) [int_arg 3; argv] Kstop m))) /\
    processes (host_of after) = PTree.set (root_pid call)
      (process None errno (Running (State fn (fn_body fn) Kstop frame tmps m'))) (PTree.empty _) /\
    function_entry2 (Clight.globalenv program) fn [int_arg 3; argv] m frame tmps m' /\
    Mem.unchanged_on (fun _ _ => True) m m' /\
    (forall id binding, PTree.get id frame = Some binding ->
      fresh_stack_binding (Clight.globalenv program) m m' binding).

Theorem production_initial_first_step program ext call s event s' :
  production_initial program call s -> production_step program ext s event s' ->
  (event = ProductionExecution.KernelEvent Tick /\ production_initial program call s') \/
  (event = ProductionExecution.KernelEvent (ProcessAction (root_pid call) CStep) /\ entered_main program call s s').
Proof.
  intros Initial Step.
  destruct Initial as [Paths (globals & m & main & fn & argv & ep & cell & Linked & Global & Stderr & Original & Symbol & Function &
    Argv & Pos & Err & Processes & NoView & NoSem & NoAdj & NoSleeps & Launch & NoOutput & Input & Output &
    Acquired & NoHandle & Timeline & Unconfigured & NoKills & Attached & Diagnostics)].
  set (pid := root_pid call).
  set (pending := Callstate (Internal fn) [int_arg 3; argv] Kstop m) in *.
  set (root := process None ep (Running pending)) in *.
  assert (Lookup : forall who pr, current_process s who = Some pr -> who = pid /\ pr = root).
  { unfold current_process. intros who pr Found. rewrite Processes in Found.
    destruct (Pos.eq_dec who pid) as [Same | Other].
    - rewrite Same, PTree.gss in Found. split; [exact Same | symmetry; now injection Found].
    - rewrite PTree.gso, PTree.gempty in Found; [discriminate | exact Other]. }
  assert (NoTimer : forall who, PTree.get who (pending_sleeps (runtime s)) = None).
  { intro who. rewrite NoSleeps. apply PTree.gempty. }
  assert (ViewRuntime : forall actor, runtime_for s actor = runtime s).
  { intro actor. unfold runtime_for, uses_shared_view. destruct actor; now rewrite ?Attached. }
  inversion Step as [before action local Timed | before output local output' result Open Io |
    before after who reply pr ef args ret cc operands k mem Found Life Idle Clock Call |
    before who pr st Queued Other Found Parent Life]; subst before.
  - rewrite ViewRuntime in Timed.
    remember (runtime s) as initial_time eqn:Runtime in Timed.
    destruct Timed as [w time requests future Advances | w time requests op who updated Idle Scheduled |
       w time requests who pr original imported req Idle Found Life Imported Begin |
       w time requests who pr original imported req wake next region Sleeping Found Life Imported Wake Exported].
    + subst event s'. left. split; [reflexivity |].
      unfold production_initial. split; [exact Paths |].
      exists globals, m, main, fn, argv, ep, cell.
      unfold project_kernel, merge_runtime, host_of, host_mapping. rewrite Attached.
      cbn [runtime timed_process_host launch active_output disk_input disk_output acquired_resources output_handle libc timeline sigchld_configured pending_sigkills root_mapping_detached kernel_acquisitions pending_after_kernel].
      rewrite app_nil_r. unfold host_of in Processes, NoView, NoSem, NoAdj.
      rewrite <- Runtime in *.
      repeat (first [assumption | split]).
    + right. destruct Scheduled as [linked [LinkedAlso Scheduled]].
      assert (linked = program) as -> by congruence.
      assert (w = host_of s) as World by (unfold host_of; now rewrite <- Runtime). subst w.
      inversion Scheduled as [start effects actor pr original imported kind next view Found Life Imported Reduce Export]; subst start actor kind updated.
      destruct (Lookup who pr Found) as [-> ->]. cbn [root life] in Life. injection Life as <-.
      change (import_shared (mapping (host_of s)) m = Some imported) in Imported.
      rewrite NoView in Imported. injection Imported as <-.
      change (reduce MmapGuard.linux_step (Clight.globalenv program) pid root (host_of s) pending op next effects) in Reduce.
      destruct (generated_main_function_entry _ _ _ argv m Linked Symbol Function)
        as [frame [tmps [m' [Entry Keeps]]]].
      assert (Move : MmapGuard.linux_step (Clight.globalenv program) pending
        (State fn (fn_body fn) Kstop frame tmps m')).
      { constructor. now apply ClightLocal.step_internal_function. }
      destruct (ProcessLinuxFile.linux_enabled_reduction_forced _ _ _ _ _ _ _ _ _ Move Reduce)
        as [Op [Next Effects]]. subst op next effects.
      subst event s'. split; [reflexivity |]. unfold entered_main.
      exists fn, argv, ep, m, frame, tmps, m'.
      destruct (function_entry_classifies_private_stack _ _ _ _ _ _ _ Entry) as [_ Ownership].
      split; [unfold current_process; rewrite Processes; apply PTree.gss |].
      split; [|exact (conj Entry (conj Keeps Ownership))].
      unfold project_kernel, merge_runtime. rewrite Attached.
      cbn [host_of runtime timed_process_host host_mapping update_life replace_processes processes root parent_pid errno_cell].
      now rewrite Processes, PTree.set2.
    + assert (w = host_of s) as World by (unfold host_of; now rewrite <- Runtime). subst w.
      destruct (Lookup who pr Found) as [-> ->]. cbn [root life] in Life. injection Life as <-.
      cbn [pending with_mem] in Begin. inversion Begin.
    + pose proof (NoTimer who) as Idle. rewrite <- Runtime in Idle. cbn in Idle. congruence.
  - congruence.
  - destruct (Lookup who pr Found) as [-> ->]. discriminate Life.
  - rewrite NoKills, PTree.gempty in Queued. discriminate.
Qed.

Theorem production_initial_not_returned program call s :
  production_initial program call s -> ~ returned call s.
Proof.
  intros [_ (globals & m & main & fn & argv & ep & cell & _ & _ & _ & _ & _ & _ & _ & _ & _ & Processes & _)].
  intros [status [p [mem [Found [_ Returned]]]]].
  unfold current_process in Found. rewrite Processes, PTree.gss in Found. injection Found as <-.
  discriminate Returned.
Qed.

Theorem fair_execution_enters_main program ext call run :
  execution program ext call run -> fairly_scheduled program ext call run ->
  exists n,
    production_initial program call (at_state run n) /\
    action_at run n = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) CStep)) /\
    entered_main program call (at_state run n) (at_state run (S n)).
Proof.
  intros [Initial Steps] Fairly. apply NNPP. intro NoEntry.
  assert (AlwaysInitial : forall n, production_initial program call (at_state run n)).
  { intro n. induction n as [|n IH]; [exact Initial |].
    specialize (Steps n) as Step. destruct (action_at run n) as [event |] eqn:Action.
    - destruct Step as [_ Step].
      destruct (production_initial_first_step _ _ _ _ _ _ IH Step) as [[_ Init] | [Event Entered]]; [exact Init |].
      exfalso. apply NoEntry. exists n. split; [exact IH |]. split; [now rewrite <- Event | exact Entered].
    - destruct Step as [Same _]. now rewrite Same. }
  destruct (Fairly (root_pid call) O) as [[n [_ Returned]] | [n [event [_ [Action Selected]]]]].
  - intros n _ _. apply initial_main_step_enabled. apply AlwaysInitial.
  - exact (production_initial_not_returned _ _ _ (AlwaysInitial n) Returned).
  - specialize (Steps n) as Step. rewrite Action in Step. destruct Step as [_ Step].
    destruct (production_initial_first_step _ _ _ _ _ _ (AlwaysInitial n) Step) as [[-> _] | [-> Entered]].
    + discriminate Selected.
    + apply NoEntry. exists n. split; [apply AlwaysInitial | now split].
Qed.

Theorem argv_preserved_by_disjoint_memory_update m m' args argv forbidden :
  argv_at m args argv -> argv_blocks_avoid m args argv forbidden ->
  Mem.unchanged_on (fun b _ => ~ forbidden b) m m' ->
  argv_at m' args argv /\ argv_blocks_avoid m' args argv forbidden.
Proof.
  intros [table [offset [Argv [Words Sentinel]]]] [table' [offset' [Same [TableArg Separated]]]] Frame.
  rewrite Argv in Same. injection Same as <- <-.
  assert (KeptWords : forall slot word, Mem.load Mptr m table slot = Some word -> Mem.load Mptr m' table slot = Some word).
  { intros slot word Load. eapply Mem.load_unchanged_on; [exact Frame | intros; exact TableArg | exact Load]. }
  split.
  - exists table, offset. split; [exact Argv |]. split; [|now apply KeptWords].
    intros n text Present. destruct (Words _ _ Present) as [v [At CString]].
    destruct (Separated _ _ Present) as [b [ofs [AtPointer Outside]]].
    rewrite At in AtPointer. injection AtPointer as ->.
    exists (Vptr b ofs). split; [now apply KeptWords |].
    destruct CString as [NoNul [block [off [SamePtr Bytes]]]]. injection SamePtr as <- <-.
    split; [exact NoNul |]. exists b, ofs. split; [reflexivity |].
    eapply Mem.loadbytes_unchanged_on; [exact Frame | intros; exact Outside | exact Bytes].
  - exists table, offset. split; [exact Argv |]. split; [exact TableArg |].
    intros n text Present. destruct (Separated _ _ Present) as [b [ofs [At Outside]]].
    exists b, ofs. split; [now apply KeptWords | exact Outside].
Qed.

Theorem argv_preserved_by_errno_reply globals m m' args argv ep stderr_cell stream_block p err :
  argv_at m args argv -> loader_argument_ownership globals m args argv ep stderr_cell stream_block ->
  errno_cell p = ep -> set_errno p m err = Some m' ->
  argv_at m' args argv /\ loader_argument_ownership globals m' args argv ep stderr_cell stream_block.
Proof.
  intros At [errno_block [offset [Ptr [Apart Own]]]] Errno Stored.
  unfold set_errno in Stored. rewrite Errno, Ptr in Stored. cbn [Mem.storev] in Stored.
  set (forbidden := fun b => Mem.valid_block globals b \/ b = errno_block \/ b = stderr_cell \/ b = stream_block) in *.
  assert (Frame : Mem.unchanged_on (fun b _ => ~ forbidden b) m m').
  { eapply Mem.store_unchanged_on; [exact Stored |].
    intros z Inside H. apply H. unfold forbidden. now right; left. }
  destruct (argv_preserved_by_disjoint_memory_update _ _ _ _ _ At Own Frame) as [Kept Owned].
  split; [exact Kept |]. exists errno_block, offset. now split.
Qed.
