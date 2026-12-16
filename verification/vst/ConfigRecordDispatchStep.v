From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadAdvance ConfigReadEndStep
  ConfigReadCommitStep MainReadParser ProcessInput.
From SemFlow Require ClightLocal ConfigDispatch ProgramLink ProcessCore ConfigTask.

Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition dispatch_params cfg fb width := PTree.set _fields (Vptr fb Ptrofs.zero)
  (PTree.set _count (size_word width) (PTree.set _config cfg (Clight.create_undef_temps (fn_temps linked_record_parser)))).
Definition handler_params := [tptr t_config; tptr uchar_ptr].
Definition handler_call symbol answer return_type := Scall (Some answer)
  (Evar (config_global symbol) (Tfunction handler_params return_type cc_default))
  [Etempvar _config (tptr t_config); Etempvar _fields (tptr uchar_ptr)].
Definition record_status_success := Ecast (Ecast (Econst_int Int.zero tint) (tptr tvoid)) (tptr tvoid).
Definition record_status_failure label len := Ecast (Evar (config_global label) (tarray tuchar len)) (tptr tvoid).
Definition record_status_guard answer temp label len := Sifthenelse (Etempvar answer tbool)
  (Sset temp record_status_success) (Sset temp (record_status_failure label len)).
Definition record_return temp ty := Sreturn (Some (Etempvar temp ty)).
Definition setup_test := record_status_guard _t'1 _t'2 ___stringlit_14 15.
Definition delay_test := record_status_guard _t'3 _t'4 ___stringlit_15 14.
Definition setup_body := Ssequence (Ssequence (handler_call _parse_config _t'1 tbool) setup_test)
  (record_return _t'2 (tptr tvoid)).
Definition delay_body := Ssequence (Ssequence (handler_call _parse_delay _t'3 tbool) delay_test)
  (record_return _t'4 (tptr tvoid)).
Definition task_body := Ssequence (handler_call _parse_task _t'5 uchar_ptr) (record_return _t'5 uchar_ptr).
Definition width_guard width := Ebinop Cop.Oeq (Etempvar _count tulong) (Econst_int (Int.repr width) tint) tint.
Definition dispatch_guard width arm := Sifthenelse (width_guard width) arm Sskip.
Definition configured_dispatch := Ssequence (dispatch_guard 4 delay_body) task_body.

Theorem record_dispatch_body_generated :
  fn_body linked_record_parser = Ssequence (dispatch_guard 6 setup_body) configured_dispatch.
Proof. reflexivity. Qed.

Definition linked_handler req := ProgramLink.rename_func config_global (match req with
  | ConfigDispatch.Setup _ _ _ _ _ _ => f_parse_config
  | ConfigDispatch.SetDelay _ _ _ _ _ => f_parse_delay
  | ConfigDispatch.AddTask _ _ _ _ _ _ _ _ => f_parse_task
  end).
Definition handler_symbol req := config_global (match req with
  | ConfigDispatch.Setup _ _ _ _ _ _ => _parse_config
  | ConfigDispatch.SetDelay _ _ _ _ _ => _parse_delay
  | ConfigDispatch.AddTask _ _ _ _ _ _ _ _ => _parse_task
  end).

Definition record_handler_site (program : Clight.program) sym f :=
  PTree.get (config_global sym) (prog_defmap program) =
  Some (Gfun (Ctypes.Internal (ProgramLink.rename_func config_global f))).

Theorem linked_record_handler_sites :
  match ProgramLink.linked with
  | Some program => record_handler_site program _parse_config f_parse_config /\
      record_handler_site program _parse_delay f_parse_delay /\
      record_handler_site program _parse_task f_parse_task
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma linked_request_handler_site program req :
  ProgramLink.linked = Some program ->
  PTree.get (handler_symbol req) (prog_defmap program) =
    Some (Gfun (Ctypes.Internal (linked_handler req))).
Proof.
  intro Linked. pose proof linked_record_handler_sites as Sites.
  rewrite Linked in Sites. destruct Sites as (Setup & Delay & Task).
  destruct req; assumption.
Qed.

Definition handler_cont req cfg fb k :=
  let te := dispatch_params cfg fb (ConfigDispatch.width req) in
  let '(dst, tail) := match req with
  | ConfigDispatch.Setup _ _ _ _ _ _ => (_t'1, Clight.Kseq setup_test
      (Clight.Kseq (record_return _t'2 (tptr tvoid)) (Clight.Kseq configured_dispatch k)))
  | ConfigDispatch.SetDelay _ _ _ _ _ => (_t'3, Clight.Kseq delay_test
      (Clight.Kseq (record_return _t'4 (tptr tvoid)) (Clight.Kseq task_body k)))
  | ConfigDispatch.AddTask _ _ _ _ _ _ _ _ => (_t'5, Clight.Kseq (record_return _t'5 uchar_ptr) k)
  end in Clight.Kcall (Some dst) linked_record_parser Clight.empty_env te tail.

Local Lemma evaluated_dispatch_width ge cfg fb n expected m :
  Int64.eq (Int64.repr n) (Int64.repr expected) = Z.eqb n expected ->
  Int.signed (Int.repr expected) = expected ->
  Clight.eval_expr ge Clight.empty_env (dispatch_params cfg fb n) m (width_guard expected) (Val.of_bool (Z.eqb n expected)).
Proof.
  intros Same Constant. eapply eval_Ebinop with (v1 := size_word n) (v2 := Vint (Int.repr expected)); [|constructor |].
  - apply eval_Etempvar. unfold dispatch_params. rewrite PTree.gso by discriminate. apply PTree.gss.
  - change (Some (Val.of_bool (Int64.eq (Int64.repr n) (Int64.repr (Int.signed (Int.repr expected))))) = Some (Val.of_bool (Z.eqb n expected))).
    now rewrite Constant, Same.
Qed.

Local Ltac dispatch_choose n expected :=
  eapply next; [eapply ClightLocal.step_ifthenelse with (b := Z.eqb n expected) (v1 := Val.of_bool (Z.eqb n expected));
                [now apply evaluated_dispatch_width | reflexivity] |].

Local Lemma dispatch_enters_child (ge : Clight.genv) symbol dst ty cfg fb n k m b child :
  isptr cfg -> Genv.find_symbol ge (config_global symbol) = Some b ->
  Genv.find_funct_ptr ge b = Some (Ctypes.Internal child) ->
  fn_params child = [(_config, tptr t_config); (_fields, tptr uchar_ptr)] -> fn_return child = ty -> fn_callconv child = cc_default ->
  ClightLocal.ordinary_step ge (Clight.State linked_record_parser (handler_call symbol dst ty) k
    Clight.empty_env (dispatch_params cfg fb n) m)
    (Clight.Callstate (Ctypes.Internal child) [cfg; Vptr fb Ptrofs.zero]
      (Clight.Kcall (Some dst) linked_record_parser Clight.empty_env (dispatch_params cfg fb n) k) m).
Proof.
  intros Ptr Symbol Found Params Ret Conv. unfold handler_call, handler_params.
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [apply PTree.gempty | exact Symbol] | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := cfg).
    + apply eval_Etempvar. unfold dispatch_params. now rewrite !PTree.gso, PTree.gss by discriminate.
    + destruct cfg; try contradiction; reflexivity.
    + eapply eval_Econs with (v1 := Vptr fb Ptrofs.zero);
        [apply eval_Etempvar, PTree.gss | reflexivity | constructor].
  - exact Found.
  - change (Tfunction (type_of_params (fn_params child)) (fn_return child) (fn_callconv child) = Tfunction [tptr t_config; tptr uchar_ptr] ty cc_default).
    now rewrite Params, Ret, Conv.
Qed.

(* The application dispatches by the number of fields it actually saved.
   The candidate request records just that width and the corresponding words. *)
Theorem record_dispatch_selects_handler program req cfg fb k m :
  ProgramLink.linked = Some program -> isptr cfg ->
  ordinary_steps (Clight.globalenv program)
    (Clight.Callstate (Ctypes.Internal linked_record_parser) [cfg; size_word (ConfigDispatch.width req); Vptr fb Ptrofs.zero] k m)
    (Clight.Callstate (Ctypes.Internal (linked_handler req)) [cfg; Vptr fb Ptrofs.zero] (handler_cont req cfg fb k) m).
Proof.
  intros Linked Pointer.
  destruct (defmap_callable _ _ _ (linked_request_handler_site _ req Linked)) as (b & Symbol & Found).
  eapply next.
  - apply ClightLocal.step_internal_function with (le := dispatch_params cfg fb (ConfigDispatch.width req)).
    apply Clight.function_entry2_intro.
    + constructor.
    + apply ids_distinct_norepet. vm_compute. reflexivity.
    + vm_compute. intros x y [<- | [<- | [<- | []]]] Member Same; subst y;
        repeat (destruct Member as [Member | Member]; [discriminate |]); contradiction.
    + constructor.
    + reflexivity.
  - rewrite record_dispatch_body_generated. eapply next; [apply ClightLocal.step_seq |].
    destruct req; cbn [ConfigDispatch.width handler_symbol linked_handler handler_cont] in *;
      unfold dispatch_guard at 1.
    + dispatch_choose 6 6. cbn [Z.eqb]. unfold setup_body.
      eapply next; [apply ClightLocal.step_seq |]. eapply next; [apply ClightLocal.step_seq |].
      eapply next; [eapply dispatch_enters_child; [exact Pointer | exact Symbol | exact Found | ..]; reflexivity | apply done].
    + dispatch_choose 4 6. eapply next; [apply ClightLocal.step_skip_seq |].
      unfold configured_dispatch. eapply next; [apply ClightLocal.step_seq |]. unfold dispatch_guard.
      dispatch_choose 4 4. cbn [Z.eqb]. unfold delay_body.
      eapply next; [apply ClightLocal.step_seq |]. eapply next; [apply ClightLocal.step_seq |].
      eapply next; [eapply dispatch_enters_child; [exact Pointer | exact Symbol | exact Found | ..]; reflexivity | apply done].
    + dispatch_choose 5 6. eapply next; [apply ClightLocal.step_skip_seq |].
      unfold configured_dispatch. eapply next; [apply ClightLocal.step_seq |]. unfold dispatch_guard.
      dispatch_choose 5 4. eapply next; [apply ClightLocal.step_skip_seq |]. unfold task_body.
      eapply next; [apply ClightLocal.step_seq |].
      eapply next; [eapply dispatch_enters_child; [exact Pointer | exact Symbol | exact Found | ..]; reflexivity | apply done].
Qed.

Definition handler_result gv reply := match reply with
  | ConfigDispatch.SetupReply r _ _ => Val.of_bool (if r then true else false)
  | ConfigDispatch.DelayReply r => Val.of_bool (if r then true else false)
  | ConfigDispatch.TaskReply r => ConfigTask.reply_pointer gv r
  end.

Definition return_address_matches (ge : Clight.genv) (gv : globals) label :=
  exists b, Genv.find_symbol ge (config_global label) = Some b /\ gv label = Vptr b Ptrofs.zero.

Definition handler_reply_addresses ge gv reply := match reply with
  | ConfigDispatch.SetupReply None _ _ => return_address_matches ge gv ___stringlit_14
  | ConfigDispatch.DelayReply None => return_address_matches ge gv ___stringlit_15
  | ConfigDispatch.TaskReply r =>
      isptr (ConfigTask.reply_pointer gv r) \/ ConfigTask.reply_pointer gv r = nullval
  | _ => True
  end.

Local Lemma return_record_address ge te k m temp ty v :
  (ty = uchar_ptr \/ ty = tptr tvoid) -> (isptr v \/ v = nullval) -> PTree.get temp te = Some v ->
  ClightLocal.ordinary_step ge
    (Clight.State linked_record_parser (record_return temp ty) k Clight.empty_env te m)
    (Clight.Returnstate v (Clight.call_cont k) m).
Proof.
  intros [-> | ->] Pointer HasValue; unfold record_return.
  all: eapply ClightLocal.step_return_1 with (v := v); [now apply eval_Etempvar | | reflexivity].
  all: destruct Pointer as [Ptr | ->]; [destruct v; try contradiction |]; reflexivity.
Qed.

Local Lemma dispatch_returns_status (ge : Clight.genv) gv k tail cfg fb width dst temp label len (ok : bool) m :
  Clight.call_cont tail = Clight.call_cont k ->
  (if ok then True else return_address_matches ge gv label) ->
  ordinary_steps ge
    (Clight.Returnstate (Val.of_bool ok)
      (Clight.Kcall (Some dst) linked_record_parser Clight.empty_env (dispatch_params cfg fb width)
        (Clight.Kseq (record_status_guard dst temp label len) (Clight.Kseq (record_return temp (tptr tvoid)) tail))) m)
    (Clight.Returnstate (if ok then nullval else gv label) (Clight.call_cont k) m).
Proof.
  intros Continuation Address. unfold record_status_guard.
  eapply next; [apply ClightLocal.step_returnstate |]. eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := ok) (v1 := Val.of_bool ok).
    + apply eval_Etempvar, PTree.gss.
    + destruct ok; reflexivity.
  - replace (if ok then Sset temp record_status_success else Sset temp (record_status_failure label len))
      with (Sset temp (if ok then record_status_success else record_status_failure label len))
      by (destruct ok; reflexivity).
    assert (Eval : Clight.eval_expr ge Clight.empty_env (PTree.set dst (Val.of_bool ok) (dispatch_params cfg fb width)) m
        (if ok then record_status_success else record_status_failure label len)
        (if ok then nullval else gv label)).
    { destruct ok; cbn in Address |- *.
      - eapply eval_Ecast with (v1 := nullval); [eapply eval_Ecast; [constructor | reflexivity] | reflexivity].
      - destruct Address as (b & Found & ->). eapply eval_Ecast with (v1 := Vptr b Ptrofs.zero).
        + eapply eval_Elvalue with (bf := Full); [|apply deref_loc_reference; reflexivity].
          apply eval_Evar_global; [apply PTree.gempty | exact Found].
        + reflexivity. }
    eapply next; [eapply ClightLocal.step_set; exact Eval |]. eapply next; [apply ClightLocal.step_skip_seq |].
    rewrite <- Continuation. eapply next; [|apply done].
    apply return_record_address; [now right | |apply PTree.gss].
    destruct ok; [now right |]. destruct Address as (b & _ & ->). now left.
Qed.

(* The bool-returning arms select their diagnostic literals in parse_record.
   The TASK arm propagates the actual pointer supplied by its handler. *)
Theorem record_dispatch_returns_reply ge gv req reply cfg fb k m :
  ConfigDispatch.record_reply_ok req reply -> handler_reply_addresses ge gv reply ->
  ordinary_steps ge (Clight.Returnstate (handler_result gv reply) (handler_cont req cfg fb k) m)
    (Clight.Returnstate (ConfigDispatch.record_result gv reply) (Clight.call_cont k) m).
Proof.
  intros Reply Address. destruct req;
    destruct reply as [[parsed |] parsed_capacity parsed_counts | [updated |] | task_reply]; try contradiction;
    cbn [handler_result handler_cont ConfigDispatch.record_result handler_reply_addresses] in *.
  - exact (dispatch_returns_status ge gv k (Clight.Kseq configured_dispatch k) cfg fb 6
      _t'1 _t'2 ___stringlit_14 15 true m eq_refl I).
  - exact (dispatch_returns_status ge gv k (Clight.Kseq configured_dispatch k) cfg fb 6
      _t'1 _t'2 ___stringlit_14 15 false m eq_refl Address).
  - exact (dispatch_returns_status ge gv k (Clight.Kseq task_body k) cfg fb 4
      _t'3 _t'4 ___stringlit_15 14 true m eq_refl I).
  - exact (dispatch_returns_status ge gv k (Clight.Kseq task_body k) cfg fb 4
      _t'3 _t'4 ___stringlit_15 14 false m eq_refl Address).
  - eapply next; [apply ClightLocal.step_returnstate |]. eapply next; [apply ClightLocal.step_skip_seq |].
    eapply next; [apply return_record_address; [now left | exact Address | apply PTree.gss] | apply done].
Qed.

Theorem linked_reader_dispatches_full_record program w log pid p f state ids ve te k cfg fb req m events origin :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> ProcessCore.mapping w = None -> isptr cfg ->
  input_path ge pid origin events
    (replace_input_life w log pid p f state ids (commit_request ve te k cfg fb (ConfigDispatch.width req) m)) ->
  input_path ge pid origin events
    (replace_input_life w log pid p f state ids
      (Clight.Callstate (Ctypes.Internal (linked_handler req)) [cfg; Vptr fb Ptrofs.zero]
        (handler_cont req cfg fb (commit_cont ve te k)) m)).
Proof.
  cbn zeta. intros Linked Map Pointer Prefix. rewrite <- (app_nil_r events).
  eapply (input_path_append _ _ _ _ _ events []); [exact Prefix |].
  apply InputSilent. apply input_c_steps_replace; [exact Map |].
  now apply record_dispatch_selects_handler.
Qed.
