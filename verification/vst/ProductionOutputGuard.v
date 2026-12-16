From Coq Require Import List Relation_Operators Operators_Properties ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Errors Integers Maps Memdata Memory Values.
From SemFlow Require Import ProductionExecution.
From SemFlow Require ClightLocal MainClight MainInput MainMmap ProductionFileOpen ProgramLink.
Import MainClight.
Local Open Scope Z_scope.

Definition output_code := ProgramLink.rename_func MainMmap.main_rename f_open_output.
Definition stat_success :=
  match fn_body output_code with
  | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ _ success)) _)) => success
  | _ => Sskip
  end.
Definition after_stat :=
  match fn_body output_code with
  | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ _ _)) tail)) => tail
  | _ => Sskip
  end.
Definition output_paths := match stat_success with
  | Ssequence _ (Sifthenelse _ unsuitable (Ssequence check (Sifthenelse _ alias different))) =>
      (unsuitable, check, alias, different)
  | _ => (Sskip, Sskip, Sskip, Sskip)
  end.
Definition nonregular_output := let '(s, _, _, _) := output_paths in s.
Definition identity_check := let '(_, s, _, _) := output_paths in s.
Definition alias_output := let '(_, _, s, _) := output_paths in s.
Definition truncate_output := let '(_, _, _, s) := output_paths in s.

Local Definition t_stat := MainInput.t_stat.
Local Definition own_info id ty := Efield (Evar _info t_stat) id ty.
Local Definition input_info id ty := Efield (Ederef (Etempvar _input_info (tptr t_stat)) t_stat) id ty.
Local Definition eq_word id1 id2 := Ebinop Oeq (Etempvar id1 tulong) (Etempvar id2 tulong) tint.
Local Definition not_regular := Eunop Onotbool
  (Ebinop Oeq (Ebinop Oand (Etempvar _t'6 tuint) (Econst_int (Int.repr 61440) tint) tuint)
    (Econst_int (Int.repr 32768) tint) tint) tint.
Local Definition identity_decision := Sifthenelse (Etempvar _t'3 tint) alias_output truncate_output.

Theorem generated_output_guard : stat_success =
  Ssequence (Sset _t'6 (own_info _st_mode tuint))
    (Sifthenelse not_regular nonregular_output (Ssequence identity_check identity_decision)) /\
  identity_check =
    Ssequence (Sset _t'8 (own_info _st_dev tulong))
      (Ssequence (Sset _t'9 (input_info _st_dev tulong))
        (Sifthenelse (eq_word _t'8 _t'9)
          (Ssequence (Sset _t'10 (own_info _st_ino tulong))
            (Ssequence (Sset _t'11 (input_info _st_ino tulong))
              (Sset _t'3 (Ecast (eq_word _t'10 _t'11) tbool))))
          (Sset _t'3 (Econst_int Int.zero tint)))).
Proof. split; reflexivity. Qed.

Definition stat_loads m b attrs :=
  Mem.load Mint64 m b 0 = Some (Vlong (device_number attrs)) /\
  Mem.load Mint64 m b 8 = Some (Vlong (inode_number attrs)) /\
  Mem.load Mint32 m b 16 = Some (Vint (mode_bits attrs)).

Local Definition at_field ge id offset :=
  exists co, PTree.get _stat (genv_cenv ge) = Some co /\
    field_offset ge id (co_members co) = OK (offset, Full).

Local Lemma linked_stat_fields program : ProgramLink.linked = Some program ->
  at_field (globalenv program) _st_dev 0 /\ at_field (globalenv program) _st_ino 8 /\
  at_field (globalenv program) _st_mode 16.
Proof.
  intro Linked. pose proof (ProductionFileOpen.linked_stat_layout _ Linked) as Layout. clear Linked.
  unfold ProductionFileOpen.stat_layout in Layout.
  destruct (PTree.get _stat (prog_comp_env program)) as [co |] eqn:Found; try discriminate Layout.
  inversion Layout as [[Dev Ino Mode]]. unfold at_field. repeat split; exists co; split; assumption.
Qed.

Local Lemma eval_stat_field ge e te m base id ty offset b ch v :
  typeof base = t_stat -> at_field ge id offset ->
  eval_expr ge e te m base (Vptr b Ptrofs.zero) ->
  access_mode ty = By_value ch -> Ptrofs.unsigned (Ptrofs.repr offset) = offset ->
  Mem.load ch m b offset = Some v ->
  eval_expr ge e te m (Efield base id ty) v.
Proof.
  intros BaseType [co [Composite Layout]] Base Access Offset Load.
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add Ptrofs.zero (Ptrofs.repr offset)) (bf := Full).
  - eapply eval_Efield_struct with (co := co) (delta := offset); eassumption.
  - eapply deref_loc_value; [exact Access |].
    cbn [Mem.loadv]. rewrite Ptrofs.add_zero_l, Offset. exact Load.
Qed.

Local Lemma eval_own_info ge e te m id ty offset b ch v :
  PTree.get _info e = Some (b, t_stat) -> at_field ge id offset ->
  access_mode ty = By_value ch -> Ptrofs.unsigned (Ptrofs.repr offset) = offset ->
  Mem.load ch m b offset = Some v -> eval_expr ge e te m (own_info id ty) v.
Proof.
  intros Local Layout Ty Offset Load. unfold own_info.
  apply (eval_stat_field ge e te m (Evar _info t_stat) id ty offset b ch v eq_refl Layout); try assumption.
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Evar_local. exact Local.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Lemma eval_input_info ge e te m id ty offset b ch v :
  PTree.get _input_info te = Some (Vptr b Ptrofs.zero) -> at_field ge id offset ->
  access_mode ty = By_value ch -> Ptrofs.unsigned (Ptrofs.repr offset) = offset ->
  Mem.load ch m b offset = Some v -> eval_expr ge e te m (input_info id ty) v.
Proof.
  intros Reg Layout Ty Offset Load. unfold input_info.
  eapply eval_stat_field with (b := b) (ch := ch) (offset := offset); try assumption; [reflexivity |].
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Ederef, eval_Etempvar. exact Reg.
  - apply deref_loc_copy. reflexivity.
Qed.

Definition regular_mode mode := Int.eq (Int.and mode (Int.repr 61440)) (Int.repr 32768).
Definition same_inode := same_file.

Local Lemma eval_regular ge env temps m mode :
  PTree.get _t'6 temps = Some (Vint mode) ->
  eval_expr ge env temps m not_regular (Val.of_bool (negb (regular_mode mode))).
Proof.
  intro Temp. unfold not_regular, regular_mode.
  eapply eval_Eunop with (v1 := Val.of_bool (Int.eq (Int.and mode (Int.repr 61440)) (Int.repr 32768))).
  - eapply eval_Ebinop with (v1 := Vint (Int.and mode (Int.repr 61440))) (v2 := Vint (Int.repr 32768)).
    + eapply eval_Ebinop with (v1 := Vint mode) (v2 := Vint (Int.repr 61440)); [now apply eval_Etempvar | constructor | reflexivity].
    + constructor.
    + reflexivity.
  - destruct (Int.eq (Int.and mode (Int.repr 61440)) (Int.repr 32768)); reflexivity.
Qed.

Local Lemma eval_eq_word ge env temps m a b x y :
  PTree.get a temps = Some (Vlong x) -> PTree.get b temps = Some (Vlong y) ->
  eval_expr ge env temps m (eq_word a b) (Val.of_bool (Int64.eq x y)).
Proof.
  intros Left Right. unfold eq_word. eapply eval_Ebinop with (v1 := Vlong x) (v2 := Vlong y);
    [now apply eval_Etempvar | now apply eval_Etempvar | reflexivity].
Qed.

Local Lemma int_of_bool m b : bool_val (Val.of_bool b) tint m = Some b.
Proof. destruct b; reflexivity. Qed.

Definition output_choice out input :=
  if regular_mode (mode_bits out) then if same_inode out input then alias_output else truncate_output
  else nonregular_output.

Definition output_guard_steps program := clos_refl_trans_1n _ (ClightLocal.ordinary_step (globalenv program)).

Local Ltac control_step :=
  eapply Relation_Operators.rt1n_trans; [first [apply ClightLocal.step_seq | apply ClightLocal.step_skip_seq] |].

Local Ltac read_own blk z chunk value :=
  eapply Relation_Operators.rt1n_trans; [eapply ClightLocal.step_set with (v := value);
    eapply eval_own_info with (b := blk) (offset := z) (ch := chunk);
    [assumption | assumption | reflexivity | reflexivity | assumption] |].

Local Ltac read_input blk z chunk value :=
  eapply Relation_Operators.rt1n_trans; [eapply ClightLocal.step_set with (v := value);
    eapply eval_input_info with (b := blk) (offset := z) (ch := chunk);
    [repeat rewrite PTree.gso by discriminate; assumption | assumption | reflexivity | reflexivity | assumption] |].

Local Ltac lookup_temp :=
  repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity.

Local Lemma decision_after_comparison program e te m k b :
  PTree.get _t'3 te = Some (Val.of_bool b) ->
  output_guard_steps program (State output_code Sskip (Kseq identity_decision (Kseq after_stat k)) e te m)
    (State output_code (if b then alias_output else truncate_output) (Kseq after_stat k) e te m).
Proof.
  intro Found. unfold identity_decision, output_guard_steps. control_step.
  eapply Relation_Operators.rt1n_trans.
  - eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool b); [apply eval_Etempvar; exact Found | apply int_of_bool].
  - apply Relation_Operators.rt1n_refl.
Qed.

Local Lemma advance_past_mode program e te m k out_b out :
  PTree.get _info e = Some (out_b, t_stat) -> at_field (globalenv program) _st_mode 16 ->
  Mem.load Mint32 m out_b 16 = Some (Vint (mode_bits out)) ->
  output_guard_steps program (State output_code stat_success (Kseq after_stat k) e te m)
    (State output_code
      (if regular_mode (mode_bits out) then Ssequence identity_check identity_decision else nonregular_output)
      (Kseq after_stat k) e (PTree.set _t'6 (Vint (mode_bits out)) te) m).
Proof.
  intros Info Mode OutMode. rewrite (proj1 generated_output_guard).
  unfold output_guard_steps. control_step. read_own out_b 16 Mint32 (Vint (mode_bits out)). control_step.
  replace (if regular_mode (mode_bits out) then Ssequence identity_check identity_decision else nonregular_output)
    with (if negb (regular_mode (mode_bits out)) then nonregular_output else Ssequence identity_check identity_decision)
    by (destruct (regular_mode (mode_bits out)); reflexivity).
  eapply Relation_Operators.rt1n_trans.
  - eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (negb (regular_mode (mode_bits out))));
      [apply eval_regular, PTree.gss | apply int_of_bool].
  - apply Relation_Operators.rt1n_refl.
Qed.

Local Lemma decide_inode_eq program e te m k out_b in_b out original :
  PTree.get _info e = Some (out_b, t_stat) -> PTree.get _input_info te = Some (Vptr in_b Ptrofs.zero) ->
  at_field (globalenv program) _st_dev 0 -> at_field (globalenv program) _st_ino 8 ->
  Mem.load Mint64 m out_b 0 = Some (Vlong (device_number out)) ->
  Mem.load Mint64 m in_b 0 = Some (Vlong (device_number original)) ->
  Mem.load Mint64 m out_b 8 = Some (Vlong (inode_number out)) ->
  Mem.load Mint64 m in_b 8 = Some (Vlong (inode_number original)) ->
  exists temps, output_guard_steps program (State output_code (Ssequence identity_check identity_decision)
      (Kseq after_stat k) e te m)
    (State output_code (if same_inode out original then alias_output else truncate_output)
      (Kseq after_stat k) e temps m) /\ PTree.get _fd temps = PTree.get _fd te.
Proof.
  intros Info Input Dev Ino OutDev InDev OutIno InIno.
  unfold same_inode, same_file. destruct (Int64.eq (device_number out) (device_number original)) eqn:Devices;
    eexists; split.
  2,4: shelve.
  all: rewrite (proj2 generated_output_guard); unfold output_guard_steps.
  all: control_step; control_step; read_own out_b 0 Mint64 (Vlong (device_number out));
    control_step; control_step; read_input in_b 0 Mint64 (Vlong (device_number original)); control_step.
  all: eapply Relation_Operators.rt1n_trans; [eapply ClightLocal.step_ifthenelse;
    [eapply eval_eq_word; lookup_temp | rewrite Devices; reflexivity] |].
  - control_step. read_own out_b 8 Mint64 (Vlong (inode_number out)). control_step.
    control_step. read_input in_b 8 Mint64 (Vlong (inode_number original)). control_step.
    eapply Relation_Operators.rt1n_trans.
    + eapply ClightLocal.step_set with (v := Val.of_bool (Int64.eq (inode_number out) (inode_number original))).
      eapply eval_Ecast with (v1 := Val.of_bool (Int64.eq (inode_number out) (inode_number original))).
      * eapply eval_eq_word; lookup_temp.
      * destruct (Int64.eq (inode_number out) (inode_number original)); reflexivity.
    + apply decision_after_comparison, PTree.gss.
  - eapply Relation_Operators.rt1n_trans; [eapply ClightLocal.step_set; constructor |].
    apply (decision_after_comparison _ _ _ _ _ false), PTree.gss.
  Unshelve. all: repeat rewrite PTree.gso by discriminate; reflexivity.
Qed.

Theorem linked_output_selects_by_file_identity program e te m k out_b in_b out original :
  ProgramLink.linked = Some program ->
  PTree.get _info e = Some (out_b, t_stat) ->
  PTree.get _input_info te = Some (Vptr in_b Ptrofs.zero) ->
  stat_loads m out_b out -> stat_loads m in_b original ->
  exists temps, output_guard_steps program (State output_code stat_success (Kseq after_stat k) e te m)
    (State output_code (output_choice out original) (Kseq after_stat k) e temps m) /\
    PTree.get _fd temps = PTree.get _fd te.
Proof.
  intros Linked Info Input [OutDev [OutIno OutMode]] [InDev [InIno InMode]].
  destruct (linked_stat_fields _ Linked) as [Dev [Ino Mode]]. clear Linked.
  pose proof (advance_past_mode program e te m k out_b out Info Mode OutMode) as Prefix.
  unfold output_choice. destruct (regular_mode (mode_bits out)) eqn:Regular.
  - destruct (decide_inode_eq program e (PTree.set _t'6 (Vint (mode_bits out)) te) m k out_b in_b out original)
      as [temps [Suffix Fd]]; try assumption.
    { rewrite PTree.gso by discriminate. exact Input. }
    exists temps. split.
    + unfold output_guard_steps in *. apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; eassumption.
    + rewrite Fd, PTree.gso by discriminate. reflexivity.
  - eexists. split; [exact Prefix | apply PTree.gso; discriminate].
Qed.

Local Definition begins_with_temp_store s :=
  match s with Ssequence (Sset _ _) _ => true | _ => false end.

Theorem truncate_branch_requires_distinct_regular_file out original :
  output_choice out original = truncate_output ->
  regular_mode (mode_bits out) = true /\ same_file out original = false.
Proof.
  unfold output_choice, same_inode.
  destruct (regular_mode (mode_bits out)); [destruct (same_file out original) |]; intro Choice.
  - apply (f_equal begins_with_temp_store) in Choice. change (true = false) in Choice. discriminate Choice.
  - split; reflexivity.
  - apply (f_equal begins_with_temp_store) in Choice. change (true = false) in Choice. discriminate Choice.
Qed.
