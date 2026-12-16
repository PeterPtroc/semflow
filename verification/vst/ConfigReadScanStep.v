From Coq Require Import Lia Strings.Ascii Relations.Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem binop_lemmas4.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigOwned ConfigReadStart ConfigGetline ConfigGetlineCall
  ConfigReadLineScan ConfigScan ConfigGetlineBuffer ConfigReadCheckedStep ConfigReadEndStep ConfigReadOuter
  ProcessCore ProcessDiagnostics ProcessInput ProgramLink.
From SemFlow Require ClightLocal ConfigId ConfigLex ConfigNumber ConfigWords ScalarStore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition scan_guard label := rename_stmt (fun id => if Pos.eqb id ___stringlit_19 then label else id) nul_exit.
Definition scan_fragment label tail := Ssequence increment_line (Ssequence (Ssequence scan_line (scan_guard label)) tail).
Definition memchr_external : Clight.fundef := Ctypes.External (EF_external "memchr"%string
  (mksignature [AST.Xptr; AST.Xint; AST.Xlong] AST.Xptr cc_default))
  [tptr tvoid; tint; tulong] (tptr tvoid) cc_default.

Theorem linked_reader_scan :
  match linked with
  | Some program =>
      (match PTree.get _config_read (prog_defmap program) with
       | Some (Gfun (Ctypes.Internal code)) => exists following,
           first_reader_loop (fn_body code) = Sloop
             (Ssequence Sskip (Ssequence getline_fragment
               (Ssequence (checked_length_guard (end_handler config_global))
                 (scan_fragment (config_global ___stringlit_19) following)))) Sskip
       | _ => False
       end) /\
      PTree.get _memchr (prog_defmap program) = Some (Gfun memchr_external) /\
      PTree.get (config_global ___stringlit_19) (prog_defmap program) = Some (Gvar v___stringlit_19)
  | None => False
  end.
Proof. vm_compute. split; [eexists; reflexivity | split; reflexivity]. Qed.

Definition scan_call_temps number p te := PTree.set _t'21 p (PTree.set _line_no (size_word (number + 1)) te).
Definition scan_cont code k ve te label tail number p := Clight.Kcall (Some _t'5) code ve
  (scan_call_temps number p te) (Clight.Kseq (scan_guard label) (Clight.Kseq tail k)).

Local Lemma advance_line_number ge code ve te m k number :
  PTree.get _line_no te = Some (size_word number) ->
  ClightLocal.ordinary_step ge (Clight.State code increment_line k ve te m)
    (Clight.State code Sskip k ve (PTree.set _line_no (size_word (number + 1)) te) m).
Proof.
  intro Number. unfold increment_line. apply ClightLocal.step_set.
  eapply eval_Ebinop with (v1 := size_word number) (v2 := Vint Int.one).
  - now apply eval_Etempvar.
  - apply eval_Econst_int.
  - change (Some (Vlong (Int64.add (Int64.repr number) (Int64.repr 1))) = Some (size_word (number + 1))).
    now rewrite add64_repr.
Qed.

Lemma load_line_pointer (ge : Clight.genv) code ve te m k lb p tmp :
  PTree.get _line ve = Some (lb, uchar_ptr) ->
  Mem.loadv Mptr m (Vptr lb Ptrofs.zero) = Some p ->
  ClightLocal.ordinary_step ge (Clight.State code (Sset tmp (Evar _line uchar_ptr)) k ve te m)
    (Clight.State code Sskip k ve (PTree.set tmp p te) m).
Proof.
  intros Line Load. apply ClightLocal.step_set.
  eapply eval_Elvalue with (loc := lb) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Evar_local.
  - eapply deref_loc_value; [reflexivity | exact Load].
Qed.

Theorem reader_scan_reaches_call (ge : Clight.genv) code ve te m k label tail number lb b ofs fn line :
  PTree.get _line_no te = Some (size_word number) -> PTree.get _length te = Some (getline_value (Some line)) ->
  PTree.get _line ve = Some (lb, uchar_ptr) -> Mem.loadv Mptr m (Vptr lb Ptrofs.zero) = Some (Vptr b ofs) ->
  PTree.get _memchr ve = None -> Genv.find_symbol ge _memchr = Some fn -> Genv.find_funct_ptr ge fn = Some memchr_external ->
  ordinary_steps ge (Clight.State code (scan_fragment label tail) k ve te m)
    (memchr_request (Vptr b ofs) (Int64.repr (Zlength (ConfigNumber.token_bytes line)))
      (scan_cont code k ve te label tail number (Vptr b ofs)) m).
Proof.
  intros Number Length Line Load Unshadowed Symbol Function.
  unfold scan_fragment, scan_line, scan_cont, scan_call_temps.
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply (advance_line_number ge code ve te m _ number Number) |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [eapply load_line_pointer; eassumption |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [|apply done]. unfold memchr_request, syscall.
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := Vptr b ofs); [apply eval_Etempvar, PTree.gss |reflexivity |].
    eapply eval_Econs with (v1 := Vint Int.zero); [apply eval_Econst_int |reflexivity |].
    eapply eval_Econs with (v1 := getline_value (Some line)).
    + eapply eval_Ecast with (v1 := getline_value (Some line)); [|reflexivity].
      apply eval_Etempvar. repeat rewrite PTree.gso by discriminate. exact Length.
    + now rewrite ConfigId.token_length.
    + constructor.
  - now cbn [Genv.find_funct].
Qed.

Definition scan_result_temps number p bs te := PTree.set _t'5 (scan_result p bs) (scan_call_temps number p te).
Definition after_scan code k ve te m label tail number p bs :=
  let temps := scan_result_temps number p bs te in
  match first_zero bs with
  | None => Clight.State code tail k ve temps m
  | Some _ => Clight.State code Sbreak (Clight.Kseq tail k) ve
      (PTree.set _error label (PTree.set _start_line (size_word (number + 1)) temps)) m
  end.

Local Lemma scan_guard_decision ce jm b ofs bs R :
  (WritevMemory.byte_array Tsh bs (Vptr b ofs) * R)%logic (m_phi jm) ->
  Cop.sem_binary_operation ce Cop.One (scan_result (Vptr b ofs) bs) (tptr tvoid) nullval (tptr tvoid) (m_dry jm) =
  Some (Val.of_bool (match first_zero bs with Some _ => true | None => false end)).
Proof.
  intro Owned. unfold scan_result. destruct (first_zero bs) as [i |] eqn:Found; [|reflexivity].
  set (off := Ptrofs.add ofs (Ptrofs.repr (Z.of_nat i))).
  assert (Readable : Mem.weak_valid_pointer (m_dry jm) b (Ptrofs.unsigned off) = true).
  { apply weak_valid_pointer_dry. eapply WritevMemory.use_derives; [|exact Owned].
    apply valid_pointer_weak', sepcon_valid_pointer1.
    change (Vptr b off) with (offset_val (Z.of_nat i) (Vptr b ofs)).
    apply byte_array_pointer_at; [apply readable_share_top | now apply first_zero_inside]. }
  change (option_map Val.of_bool (if Mem.weak_valid_pointer (m_dry jm) b (Ptrofs.unsigned off)
          then Some true else None) = Some (Val.of_bool true)).
  now rewrite Readable.
Qed.

Theorem reader_scan_resumes (ge : Clight.genv) code ve te jm k label tail number b ofs bs eb R :
  PTree.get label ve = None -> Genv.find_symbol ge label = Some eb ->
  (WritevMemory.byte_array Tsh bs (Vptr b ofs) * R)%logic (m_phi jm) ->
  ordinary_steps ge
    (Clight.Returnstate (scan_result (Vptr b ofs) bs)
      (scan_cont code k ve te label tail number (Vptr b ofs)) (m_dry jm))
    (after_scan code k ve te (m_dry jm) (Vptr eb Ptrofs.zero) tail number (Vptr b ofs) bs).
Proof.
  intros Unshadowed Symbol Owned. unfold scan_cont, after_scan, scan_result_temps.
  eapply next; [apply ClightLocal.step_returnstate |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  unfold scan_guard. cbn [nul_exit rename_stmt rename_expr].
  set (nonnull := match first_zero bs with Some _ => true | None => false end).
  eapply next; [eapply ClightLocal.step_ifthenelse with (b := nonnull) (v1 := Val.of_bool nonnull) |].
  - eapply eval_Ebinop with (v1 := scan_result (Vptr b ofs) bs) (v2 := nullval).
    + apply eval_Etempvar, PTree.gss.
    + eapply eval_Ecast with (v1 := Vint Int.zero); [constructor | reflexivity].
    + now apply scan_guard_decision with (R := R).
  - destruct nonnull; reflexivity.
  - unfold nonnull. destruct (first_zero bs) as [i |].
    + eapply next; [apply ClightLocal.step_seq |].
      eapply next; [|eapply next; [apply ClightLocal.step_skip_seq |]].
      * apply ClightLocal.step_set, eval_Etempvar. cbn [Clight.set_opttemp].
        unfold scan_call_temps. repeat rewrite PTree.gso by discriminate. apply PTree.gss.
      * eapply next; [apply ClightLocal.step_seq |].
        eapply next; [|eapply next; [apply ClightLocal.step_skip_seq | apply done]].
        apply ClightLocal.step_set. eapply eval_Elvalue with (loc := eb) (ofs := Ptrofs.zero) (bf := Full).
        -- now apply eval_Evar_global.
        -- now apply deref_loc_reference.
    + eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Lemma getline_live_pointer jm pr cell cap f slot a state current other reply R :
  getline_return_frame pr cell cap f slot (LiveBuffer a) state current other reply R (m_phi jm) ->
  Mem.loadv Mptr (m_dry jm) cell = Some (id_pointer a).
Proof.
  intro Owned.
  eapply (ScalarStore.load_owned_scalar jm uchar_ptr Mptr) with (R := VST.msl.seplog.TT);
    try reflexivity; try apply JMeq_refl; try discriminate.
  eapply WritevMemory.use_derives; [|exact Owned]. unfold getline_return_frame, line_cells.
  cbn [buffer_pointer]. cancel.
Qed.

(* The positive getline receipt supplies the line cell and the bytes to
   memchr. Both branches retain the receipt on the same dry memory. *)
Theorem reader_scan_scheduled (ge : Clight.genv) code ve te jm k label tail number lb a fn eb line
    w log pid p f state cap slot current other R :
  let ptr := id_pointer a in
  let cell := Vptr lb Ptrofs.zero in
  let bs := ConfigNumber.token_bytes line in
  let stmt := Clight.State code (scan_fragment label tail) k ve te (m_dry jm) in
  mapping w = None ->
  PTree.get _line_no te = Some (size_word number) -> PTree.get _length te = Some (getline_value (Some line)) ->
  PTree.get _line ve = Some (lb, uchar_ptr) ->
  PTree.get _memchr ve = None -> Genv.find_symbol ge _memchr = Some fn -> Genv.find_funct_ptr ge fn = Some memchr_external ->
  PTree.get label ve = None -> Genv.find_symbol ge label = Some eb ->
  ssize_line line -> Zlength (line_bytes line) <= id_size a < Ptrofs.modulus ->
  getline_return_frame p cell cap f slot (LiveBuffer a) state current other (Some line) R (m_phi jm) ->
  input_path ge pid (replace_input_life w log pid p f state (line_heap (LiveBuffer a) other) stmt) [InputMemory pid ScanBytes]
    (replace_input_life w log pid p f state (line_heap (LiveBuffer a) other) (after_scan code k ve te (m_dry jm) (Vptr eb Ptrofs.zero) tail number ptr bs)) /\
  (first_zero bs = None <-> ~ In ConfigLex.nul line).
Proof.
  cbn zeta. intros Map Number Length Line Shadow Symbol Function Label LabelBlock Fits Extent Owned.
  pose proof (getline_live_pointer _ _ _ _ _ _ _ _ _ _ _ _ Owned) as Load.
  set (bs := ConfigNumber.token_bytes line).
  assert (Payload : (WritevMemory.byte_array Tsh bs (id_pointer a) * VST.msl.seplog.TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold getline_return_frame.
    cbn [getline_buffer_at]. rewrite getline_payload_for_scan by exact Extent. unfold bs. cancel. }
  assert (Width : Zlength bs <= Int64.max_unsigned).
  { unfold bs, ssize_line in *. rewrite ConfigId.token_length. rep_lia. }
  destruct a as [b n]. cbn [id_pointer] in *.
  split.
  - set (kont := scan_cont code k ve te label tail number (Vptr b Ptrofs.zero)).
    set (pending := memchr_request (Vptr b Ptrofs.zero) (Int64.repr (Zlength bs)) kont (m_dry jm)).
    set (returned := Clight.Returnstate (scan_result (Vptr b Ptrofs.zero) bs) kont (m_dry jm)).
    eapply InputEmit with (pending := replace_input_life w log pid p f state (line_heap (LiveBuffer (id_allocation b n)) other) pending)
      (resumed := replace_input_life w log pid p f state (line_heap (LiveBuffer (id_allocation b n)) other) returned).
    + apply input_c_steps_replace; [exact Map |]. unfold pending, kont, bs.
      eapply reader_scan_reaches_call; eassumption.
    + apply input_memory_call_schedule; [exact Map | | reflexivity]. cbn [input_memory_call]. unfold pending, returned.
      eapply memchr_dry_from_owned; [apply readable_share_top | exact Width | exact Payload].
    + apply InputSilent. apply input_c_steps_replace; [exact Map |]. unfold returned, kont.
      exact (reader_scan_resumes ge code ve te jm k label tail number b Ptrofs.zero bs eb VST.msl.seplog.TT Label LabelBlock Payload).
  - unfold bs. now rewrite first_zero_absent, zero_in_line_bytes.
Qed.
