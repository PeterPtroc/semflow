From Coq Require Import Bool List Strings.String ZArith.
From compcert Require Import AST Clight Globalenvs Integers Memdata Memory Values.
From VST.floyd Require Import proofauto.
From VST.veric Require Memory.
From VST.veric Require Import juicy_base.
From SemFlow Require Import ConfigClight ProductionExecution.
From SemFlow Require ConfigId ConfigLex ConfigLibc ConfigNumber ConfigReadEndStep ConfigReadEOF ConfigReadOpen
  ConfigReadReport ConfigReadWord ConfigTask ConfigWords MainClight MainReadClose
  MainReadParser ProgramLink Protocol InitialMemoryFrame WritevMemory.

Import ListNotations.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
#[local] Existing Instance ConfigWords.CompSpecs.

(* Some of these arrays are used as byte arrays and others as C strings.
   In both cases the loaded region includes its terminating byte. *)
Definition reader_literal_texts : list (ident * list byte) :=
  map (fun '(id, bytes) => (ConfigReadEndStep.config_global id, bytes))
    [(_roles, ConfigWords.bytes "PPCC"); (_types, ConfigWords.bytes "ABAB");
     (___stringlit_1, ConfigNumber.token_bytes ConfigId.zero_characters);
     (___stringlit_2, ConfigNumber.token_bytes ConfigId.decimal_characters);
     (___stringlit_3, ConfigWords.bytes "too many tasks");
     (___stringlit_4, ConfigTask.lane_token Protocol.A);
     (___stringlit_5, ConfigTask.lane_token Protocol.B);
     (___stringlit_6, ConfigWords.bytes "invalid task type");
     (___stringlit_7, ConfigWords.bytes "invalid producer or value");
     (___stringlit_8, ConfigWords.bytes "task ID must be a positive decimal integer");
     (___stringlit_9, ConfigWords.bytes "duplicate task ID");
     (___stringlit_10, ConfigWords.bytes "cannot allocate task ID");
     (___stringlit_11, ConfigWords.config_word);
     (___stringlit_12, ConfigWords.delay_word);
     (___stringlit_13, ConfigWords.task_word);
     (___stringlit_14, ConfigWords.bytes "invalid CONFIG");
     (___stringlit_15, ConfigWords.bytes "invalid DELAY");
     (___stringlit_16, ConfigWords.bytes ConfigReadEOF.partial_record);
     (___stringlit_17, ConfigWords.bytes ConfigReadEOF.missing_text);
     (___stringlit_18, ConfigWords.bytes ConfigReadEOF.read_label);
     (___stringlit_19, ConfigWords.bytes "embedded NUL");
     (___stringlit_20, ConfigWords.bytes (ConfigReadOpen.bad_keyword_message false));
     (___stringlit_21, ConfigWords.bytes (ConfigReadOpen.bad_keyword_message true));
     (___stringlit_22, ConfigWords.bytes ConfigReadWord.field_allocation_message);
     (___stringlit_23, ConfigWords.bytes ConfigReadReport.report_format);
     (_whitespace, ConfigNumber.token_bytes ConfigLex.delimiters)] ++
  [(MainReadClose.read_close_label, ConfigWords.bytes "close input");
   (MainReadParser.read_global MainClight.___stringlit_2, ConfigWords.bytes "stat input")].

Local Definition literal_bytes_match actual expected :=
  if list_eq_dec (@eq_dec memval VST.veric.Memory.EqDec_memval) actual expected then true else false.

Local Definition reader_literal_initialized program entry : bool :=
  let '(id, bytes) := entry in
  let ge := Genv.globalenv (loader_program program) in
  match Genv.find_symbol (Clight.globalenv program) id with
  | Some b =>
      match Genv.find_var_info ge b with
      | Some v => negb (gvar_volatile v) &&
          Z.eqb (AST.init_data_list_size (gvar_init v)) (ConfigLibc.cstring_size bytes) &&
          literal_bytes_match (Genv.bytes_of_init_data_list ge (gvar_init v)) (ConfigLibc.terminated_bytes bytes) &&
          Z.ltb (ConfigLibc.cstring_size bytes) Ptrofs.modulus &&
          negb (existsb (Byte.eq Byte.zero) bytes) && negb (Pos.eqb id MainClight._stderr)
      | None => false
      end
  | None => false
  end.

Local Lemma reader_literals_initialized :
  match ProgramLink.linked with
  | Some program => forallb (reader_literal_initialized program) reader_literal_texts = true
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem reader_literals_have_distinct_symbols : NoDup (map fst reader_literal_texts).
Proof.
  vm_compute. repeat (apply NoDup_cons; [simpl; intuition discriminate|]). apply NoDup_nil.
Qed.

Definition reader_literal_block program id :=
  match Genv.find_symbol (Clight.globalenv program) id with
  | Some b => b
  | None => 1%positive
  end.

Definition reader_literal_slice program entry : InitialMemoryFrame.memory_slice :=
  let '(id, bytes) := entry in
  {| InitialMemoryFrame.slice_share := Ers;
     InitialMemoryFrame.slice_start := (reader_literal_block program id, 0);
     InitialMemoryFrame.slice_size := ConfigLibc.cstring_size bytes |}.

Definition reader_literal_predicate program entry : mpred :=
  let '(id, bytes) := entry in
  let ptr := Vptr (reader_literal_block program id) Ptrofs.zero in
  if (Pos.eqb id (ConfigReadEndStep.config_global _roles) ||
      Pos.eqb id (ConfigReadEndStep.config_global _types))%bool
  then WritevMemory.byte_array Ers (bytes ++ [Byte.zero]) ptr
  else cstring Ers bytes ptr.

Lemma reader_literal_slice_refines program m id bytes :
  ConfigLibc.dry_cstring m (Vptr (reader_literal_block program id) Ptrofs.zero) bytes ->
  InitialMemoryFrame.slice_predicate m (reader_literal_slice program (id, bytes)) |--
    reader_literal_predicate program (id, bytes).
Proof.
  intros Contents w Own.
  unfold reader_literal_predicate.
  set (b := reader_literal_block program id) in *.
  change (InitialMemoryFrame.dry_slice m Ers (b, 0) (ConfigLibc.cstring_size bytes) w) in Own.
  destruct (_ || _)%bool.
  - destruct Contents as (_ & Bounds & Loaded).
    rewrite Ptrofs.unsigned_zero in Loaded.
    assert (Length : Zlength (bytes ++ [Byte.zero]) = ConfigLibc.cstring_size bytes)
      by (rewrite Zlength_app, Zlength_cons, Zlength_nil; reflexivity).
    eapply InitialMemoryFrame.dry_slice_byte_array with (m := m); [apply readable_Ers| | |].
    + rewrite Ptrofs.unsigned_zero, Z.add_0_l, Length. exact Bounds.
    + now rewrite Ptrofs.unsigned_zero, Length.
    + now rewrite Ptrofs.unsigned_zero, Length.
  - eapply InitialMemoryFrame.dry_slice_cstring; [apply readable_Ers| |exact Contents|].
    + rewrite Ptrofs.unsigned_zero, Z.add_0_l. exact (proj1 (proj2 Contents)).
    + rewrite Ptrofs.unsigned_zero, Zlength_app, Zlength_cons, Zlength_nil. exact Own.
Qed.

Theorem linked_reader_literal_contents program globals m cell id bytes :
  ProgramLink.linked = Some program ->
  Genv.init_mem (loader_program program) = Some globals ->
  Genv.find_symbol (Clight.globalenv program) MainClight._stderr = Some cell ->
  Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m ->
  In (id, bytes) reader_literal_texts ->
  exists b, Genv.find_symbol (Clight.globalenv program) id = Some b /\
    b <> cell /\ Mem.valid_block globals b /\ ConfigLibc.dry_cstring m (Vptr b Ptrofs.zero) bytes.
Proof.
  intros Linked Loaded Stderr Kept Listed.
  pose proof reader_literals_initialized as Facts. rewrite Linked in Facts.
  pose proof (proj1 (forallb_forall _ _) Facts _ Listed) as Check. clear Facts.
  unfold reader_literal_initialized in Check.
  destruct (Genv.find_symbol (Clight.globalenv program) id) as [b|] eqn:Symbol; [|discriminate Check].
  destruct (Genv.find_var_info (Genv.globalenv (loader_program program)) b) as [v|] eqn:VarInfo;
    [|discriminate Check].
  repeat rewrite andb_true_iff in Check.
  destruct Check as (((((Plain & Length) & Content) & Bounds) & Nonzero) & Other).
  apply negb_true_iff in Plain, Nonzero, Other. apply Pos.eqb_neq in Other.
  apply Z.eqb_eq in Length. apply Z.ltb_lt in Bounds.
  unfold literal_bytes_match in Content. destruct list_eq_dec as [ContentEq|]; [|discriminate Content].
  assert (Apart : b <> cell).
  { intro Same. subst cell. apply Other. eapply Genv.genv_vars_inj; eassumption. }
  pose proof (Genv.find_var_info_not_fresh _ _ Loaded VarInfo) as Live.
  pose proof (Genv.init_mem_characterization _ _ VarInfo Loaded) as (_ & _ & _ & Init).
  specialize (Init Plain). rewrite Length, ContentEq in Init.
  exists b. refine (conj eq_refl (conj Apart (conj Live _))).
  cbn [ConfigLibc.dry_cstring]. rewrite Ptrofs.unsigned_zero.
  split.
  - intro Bad. pose proof (proj2 (existsb_exists _ _) ltac:(exists Byte.zero; split;
      [exact Bad|apply Byte.eq_true])) as Found. congruence.
  - split; [exact Bounds|]. eapply Mem.loadbytes_unchanged_on; [exact Kept|intros; exact (conj Apart Live)|exact Init].
Qed.

Definition reader_literal_memory program globals m cell :=
  forall id bytes, In (id, bytes) reader_literal_texts ->
    let b := reader_literal_block program id in
    Genv.find_symbol (Clight.globalenv program) id = Some b /\
    b <> cell /\ Mem.valid_block globals b /\ ConfigLibc.dry_cstring m (Vptr b Ptrofs.zero) bytes.

Theorem linked_reader_literal_memory program globals m cell :
  ProgramLink.linked = Some program ->
  Genv.init_mem (loader_program program) = Some globals ->
  Genv.find_symbol (Clight.globalenv program) MainClight._stderr = Some cell ->
  Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m ->
  reader_literal_memory program globals m cell.
Proof.
  intros Linked Loaded Stderr Kept id bytes Listed.
  destruct (linked_reader_literal_contents _ _ _ _ _ _ Linked Loaded Stderr Kept Listed) as (b & At & Facts).
  unfold reader_literal_block. rewrite At. exact (conj eq_refl Facts).
Qed.

Theorem reader_literal_slices_disjoint program globals m cell :
  reader_literal_memory program globals m cell ->
  ForallOrdPairs InitialMemoryFrame.disjoint_slices (map (reader_literal_slice program) reader_literal_texts).
Proof.
  intro Memory.
  assert (Symbols : forall id bytes, In (id, bytes) reader_literal_texts ->
    Genv.find_symbol (Clight.globalenv program) id = Some (reader_literal_block program id)).
  { intros id bytes Listed. exact (proj1 (Memory id bytes Listed)). }
  pose proof reader_literals_have_distinct_symbols as Distinct.
  revert Symbols Distinct.
  generalize reader_literal_texts as entries. induction entries as [|[id bytes] rest IH]; intros Symbols Distinct.
  - constructor.
  - inversion Distinct as [|? ? NotIn Tail]; subst.
    cbn [map]. constructor.
    + apply Forall_forall. intros peer At.
      apply in_map_iff in At as ([id' bytes'] & <- & Listed).
      intros [blk ofs] [First _] [Second _]. cbn in First, Second.
      assert (Same : id = id').
      { eapply Genv.genv_vars_inj.
        - apply (Symbols id bytes). now left.
        - rewrite First, <- Second. apply (Symbols id' bytes'). now right. }
      apply NotIn. rewrite Same. exact (in_map fst _ _ Listed).
    + apply IH; [intros id' bytes' Listed; apply (Symbols id' bytes'); now right|exact Tail].
Qed.

Theorem reader_literal_separation program globals m cell w :
  reader_literal_memory program globals m cell ->
  fold_right_sepcon (map (InitialMemoryFrame.slice_predicate m)
    (map (reader_literal_slice program) reader_literal_texts)) w ->
  fold_right_sepcon (map (reader_literal_predicate program) reader_literal_texts) w.
Proof.
  intros Memory. rewrite map_map.
  assert (Contents : forall id bytes, In (id, bytes) reader_literal_texts ->
    ConfigLibc.dry_cstring m (Vptr (reader_literal_block program id) Ptrofs.zero) bytes).
  { intros id bytes Listed. exact (proj2 (proj2 (proj2 (Memory id bytes Listed)))). }
  revert Contents w.
  generalize reader_literal_texts as entries.
  induction entries as [|[id bytes] rest IH]; intros Contents w Owned; [exact Owned|].
  destruct Owned as (head & tail & Joined & Head & Tail).
  exists head, tail. split; [exact Joined|]. split.
  - apply (reader_literal_slice_refines program m id bytes); [apply Contents; now left|exact Head].
  - apply IH; [intros other text Listed; apply Contents; now right|exact Tail].
Qed.
