From Coq Require Import Bool Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem compcert_rmaps.
From compcert Require Import AST Clight Globalenvs Integers Memdata Memory Values.
From SemFlow Require Import InitialMemoryFrame ProductionExecution ProductionReaderLiterals.
From SemFlow Require IpcCreateInit IpcClight MainMmap MainClight ProgramLink TraceCall TraceClight.
Import ListNotations.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.

(* Save actual loader bytes, including pointer fragments in the event table.
   The header is writable, so symbol resolution alone does not establish
   the contents seen by the eventual writev. *)
Definition trace_ids := map TraceCall.trace_rename
  [TraceClight._header; TraceClight._names; TraceClight.___stringlit_1; TraceClight.___stringlit_2;
   TraceClight.___stringlit_3; TraceClight.___stringlit_4; TraceClight.___stringlit_5; TraceClight.___stringlit_6;
   TraceClight.___stringlit_7; TraceClight.___stringlit_8; TraceClight.___stringlit_9; TraceClight.___stringlit_10;
   TraceClight.___stringlit_11; TraceClight.___stringlit_12] ++
  map MainMmap.main_rename
  [MainClight.___stringlit_4; MainClight.___stringlit_5; MainClight.___stringlit_6; MainClight.___stringlit_7;
   MainClight.___stringlit_8; MainClight.___stringlit_9; MainClight.___stringlit_10; MainClight.___stringlit_11;
   MainClight.___stringlit_12; MainClight.___stringlit_13; MainClight.___stringlit_14; MainClight.___stringlit_15;
   MainClight.___stringlit_16; MainClight.___stringlit_17; MainClight.___stringlit_18; MainClight.___stringlit_19;
   MainClight.___stringlit_20; MainClight.___stringlit_21; MainClight.___stringlit_22; MainClight.___stringlit_23;
   MainClight.___stringlit_24; MainClight.___stringlit_25] ++ [IpcCreateInit.ipc_global IpcClight.___stringlit_1].
Definition trace_info program id := Genv.find_var_info (Genv.globalenv (loader_program program))
  (reader_literal_block program id).
Definition trace_size program id := match trace_info program id with
  | Some v => init_data_list_size (gvar_init v) | None => 0 end.
Definition trace_slice program id := Build_memory_slice Ers (reader_literal_block program id,0) (trace_size program id).
Definition trace_slices program := map (trace_slice program) trace_ids.
Definition trace_cells program m := fold_right_sepcon (map (slice_predicate m) (trace_slices program)).
Definition trace_apart program b := forall id, In id trace_ids -> reader_literal_block program id <> b.
Definition trace_storage ep := (EX program : Clight.program, EX globals : mem, EX m : mem, EX cell : block,
  !!(ProgramLink.linked = Some program /\ Genv.init_mem (loader_program program) = Some globals /\
     Genv.find_symbol (globalenv program) MainClight._stderr = Some cell /\
     Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m /\
     (forall eb eo, ep = Vptr eb eo -> ~ Mem.valid_block globals eb)) && trace_cells program m)%logic.
Definition reserved_trace b ep := (!!(forall p, ProgramLink.linked = Some p -> trace_apart p b) && trace_storage ep)%logic.

Local Definition checked program id :=
  match Genv.find_symbol (globalenv program) id, trace_info program id with
  | Some _, Some v => (negb (gvar_volatile v) && (0 <? trace_size program id) &&
      negb (Pos.eqb id MainClight._stderr) && negb (existsb (Pos.eqb id) (map fst reader_literal_texts)))%bool
  | _, _ => false end.
Local Lemma trace_checked : match ProgramLink.linked with Some p => forallb (checked p) trace_ids = true | None => False end.
Proof. vm_compute. reflexivity. Qed.
Local Lemma trace_distinct : NoDup trace_ids.
Proof. vm_compute. repeat (apply NoDup_cons; [simpl; intuition discriminate|]). apply NoDup_nil. Qed.

Lemma trace_loaded program globals m cell id :
  ProgramLink.linked = Some program -> Genv.init_mem (loader_program program) = Some globals ->
  Genv.find_symbol (globalenv program) MainClight._stderr = Some cell ->
  Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m -> In id trace_ids ->
  let a := reader_literal_block program id in let n := trace_size program id in
  Genv.find_symbol (globalenv program) id = Some a /\ a <> cell /\ Mem.valid_block globals a /\
  ~ In id (map fst reader_literal_texts) /\ 0 < n /\ exists data, Mem.loadbytes m a 0 n = Some data.
Proof.
  intros Linked Loaded Stderr Kept InList a n. pose proof trace_checked as All. rewrite Linked in All.
  pose proof (proj1 (forallb_forall _ _) All id InList) as Check. unfold checked in Check.
  destruct (Genv.find_symbol (globalenv program) id) as [x|] eqn:Found; [|discriminate Check].
  destruct (trace_info program id) as [v|] eqn:Info; [|discriminate Check].
  repeat rewrite andb_true_iff in Check. destruct Check as (((Vol & Pos) & Diff) & Other).
  apply negb_true_iff in Vol, Diff, Other. apply Pos.eqb_neq in Diff. apply Z.ltb_lt in Pos.
  assert (Eq : x = a) by (unfold a, reader_literal_block; now rewrite Found). subst x.
  assert (Apart : a <> cell) by (intros ->; apply Diff; eapply Genv.genv_vars_inj; eassumption).
  pose proof (Genv.find_var_info_not_fresh _ _ Loaded Info) as Live.
  refine (conj eq_refl (conj Apart (conj Live (conj _ (conj Pos _))))).
  - intros Hit. assert (existsb (Pos.eqb id) (map fst reader_literal_texts) = true).
    { apply existsb_exists. exists id. split; [exact Hit|apply Pos.eqb_refl]. } congruence.
  - destruct (Genv.init_mem_characterization _ _ Info Loaded) as (_ & _ & _ & Init).
    specialize (Init Vol). unfold n, trace_size. rewrite Info. eexists.
    eapply Mem.loadbytes_unchanged_on; [exact Kept|intros; exact (conj Apart Live)|exact Init].
Qed.

Theorem trace_disjoint program globals m cell :
  ProgramLink.linked = Some program -> Genv.init_mem (loader_program program) = Some globals ->
  Genv.find_symbol (globalenv program) MainClight._stderr = Some cell ->
  Mem.unchanged_on (fun b _ => b <> cell /\ Mem.valid_block globals b) globals m ->
  ForallOrdPairs disjoint_slices (trace_slices program).
Proof.
  intros Linked Loaded Stderr Kept.
  assert (Symbols : forall id, In id trace_ids ->
    Genv.find_symbol (globalenv program) id = Some (reader_literal_block program id)).
  { intros id Listed. exact (proj1 (trace_loaded _ _ _ _ _ Linked Loaded Stderr Kept Listed)). }
  unfold trace_slices. pose proof trace_distinct as Distinct. revert Symbols Distinct.
  generalize trace_ids as entries. induction entries as [|id rest IH]; intros Symbols Distinct; [constructor|].
  inversion Distinct as [|? ? NotIn Tail]; subst. cbn [map]. constructor.
  - apply Forall_forall. intros peer At. apply in_map_iff in At as (id' & <- & Listed).
    intros [blk ofs] [First _] [Second _]. cbn in First, Second.
    assert (Same : id = id').
    { eapply Genv.genv_vars_inj.
      - apply (Symbols id). now left.
      - rewrite First, <- Second. apply (Symbols id'). now right. }
    apply NotIn. now rewrite Same.
  - apply IH; [intros id' Listed; apply (Symbols id'); now right|exact Tail].
Qed.

Local Lemma cells_at m jm w slices s : sepalg.join_sub w (m_phi jm) ->
  fold_right_sepcon (map (slice_predicate m) slices) w -> In s slices ->
  exists cell, sepalg.join_sub cell (m_phi jm) /\ slice_predicate m s cell.
Proof.
  revert w. induction slices as [|x tail IH]; intros w Sub Cells Listed; [contradiction|].
  destruct Cells as (a & b & Join & One & Rest). destruct Listed as [<-|Member].
  - exists a. split; [exact (sepalg.join_sub_trans (ex_intro _ b Join) Sub)|exact One].
  - exact (IH b (sepalg.join_sub_trans (ex_intro _ a (sepalg.join_comm Join)) Sub) Rest Member).
Qed.

Definition trace_image program ep m := (exists globals, Genv.init_mem (loader_program program) = Some globals) /\
  forall id, In id trace_ids ->
  let a := reader_literal_block program id in let n := trace_size program id in
  Genv.find_symbol (globalenv program) id = Some a /\ Mem.valid_block m a /\
  (forall eb eo, ep = Vptr eb eo -> a <> eb) /\
  forall globals, Genv.init_mem (loader_program program) = Some globals ->
  forall data, Mem.loadbytes globals a 0 n = Some data -> Mem.loadbytes m a 0 n = Some data.

Theorem storage_image program ep jm F : ProgramLink.linked = Some program ->
  (trace_storage ep * F)%logic (m_phi jm) -> trace_image program ep (m_dry jm).
Proof.
  intros Linked (w & frame & Join & (p & globals & m & cell & (Link & Loaded & Stderr & Kept & Err) & Cells) & _).
  assert (p = program) as -> by congruence.
  split; [now exists globals|]. intros id Listed a n.
  destruct (trace_loaded _ _ _ _ _ Linked Loaded Stderr Kept Listed) as (Symbol & Apart & Valid & _ & Pos & data & Bytes).
  destruct (cells_at _ jm w _ (trace_slice program id) (ex_intro _ frame Join) Cells (in_map _ _ _ Listed))
    as (piece & Sub & Slice).
  pose proof (readable_dry_slice_loadbytes _ _ _ _ _ _ _ Sub Slice Bytes) as Taken.
  split; [exact Symbol|]. split.
  - eapply Mem.perm_valid_block. exact (Mem.loadbytes_range_perm _ _ _ _ _ Taken 0 ltac:(change (0 <= 0 < 0 + trace_size program id); lia)).
  - split; [intros eb eo Ptr Eq; apply (Err eb eo Ptr); now rewrite <- Eq|].
    intros g Init bs Load. assert (g = globals) as -> by congruence.
    eapply readable_dry_slice_loadbytes; [exact Sub|exact Slice|].
    eapply Mem.loadbytes_unchanged_on; [exact Kept|intros; exact (conj Apart Valid)|exact Load].
Qed.
