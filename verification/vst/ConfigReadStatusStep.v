From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From compcert Require Import Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigReadIO
  ProcessCore ProcessDiagnostics ProcessInput.
From SemFlow Require ClightLocal ConfigOwned.

Local Notation next_step := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition indicator_symbol indicator := match indicator with EndOfFile => _feof | InputError => _ferror end.
Definition indicator_temp indicator := match indicator with EndOfFile => _t'2 | InputError => _t'4 end.
Definition indicator_resolves (ge : Clight.genv) (ve : Clight.env) indicator :=
  PTree.get (indicator_symbol indicator) ve = None /\
  exists b, Genv.find_symbol ge (indicator_symbol indicator) = Some b /\
    Genv.find_funct_ptr ge b = Some (indicator_external indicator).

Lemma enter_indicator (ge : Clight.genv) code ve te m k indicator f :
  indicator_resolves ge ve indicator -> PTree.get _input te = Some f -> isptr f ->
  ClightLocal.ordinary_step ge
    (Clight.State code (file_indicator (indicator_symbol indicator) (indicator_temp indicator)) k ve te m)
    (Clight.Callstate (indicator_external indicator) [f]
      (Clight.Kcall (Some (indicator_temp indicator)) code ve te k) m).
Proof.
  intros (Unshadowed & b & Symbol & ExternalDef) Input Ptr.
  unfold file_indicator. eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_global.
    + apply deref_loc_reference. reflexivity.
  - eapply eval_Econs with (v1 := f); [now apply eval_Etempvar | |constructor]. now destruct f.
  - exact ExternalDef.
Qed.

Definition event pid state indicator := InputIndicator pid indicator (indicator_result indicator state).
Definition assign_result state indicator te := PTree.set (indicator_temp indicator) (indicator_result indicator state) te.

Definition status_events pid state := event pid state EndOfFile :: (if at_eof state then [event pid state InputError] else []).
Definition status_temps state te := PTree.set _t'3 (Val.of_bool (bad_read state))
  (if at_eof state then assign_result state InputError (assign_result state EndOfFile te) else assign_result state EndOfFile te).

Section StatusControl.
Context (ge : Clight.genv) (code : Clight.function) (pid : positive) (f : val)
  (state : InputStream) (ve : Clight.env) (m : mem).
Local Definition stmt s k te := Clight.State code s k ve te m.
Local Notation result indicator := (indicator_result indicator state).

Local Definition failure_test := Eunop Onotbool (Etempvar _t'2 tint) tint.
Local Definition set_failure := Sset _t'3 (Econst_int Int.one tint).
Local Definition store_ferror := Sset _t'3 (Ecast (Etempvar _t'4 tint) tbool).
Local Definition on_eof := Ssequence (file_indicator _ferror _t'4) store_ferror.
Local Definition after_feof := Sifthenelse failure_test set_failure on_eof.

Local Lemma indicator_test_steps k te : ordinary_steps ge
  (stmt Sskip (Clight.Kseq after_feof k) (assign_result state EndOfFile te))
  (stmt (if at_eof state then on_eof else set_failure) k (assign_result state EndOfFile te)).
Proof.
  eapply next_step; [apply ClightLocal.step_skip_seq |].
  eapply next_step; [|apply done]. unfold after_feof, failure_test, stmt.
  replace (if at_eof state then on_eof else set_failure)
    with (if negb (at_eof state) then set_failure else on_eof) by (destruct (at_eof state); reflexivity).
  eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (negb (at_eof state))) (b := negb (at_eof state)).
  - eapply eval_Eunop with (v1 := result EndOfFile).
    + apply eval_Etempvar, PTree.gss.
    + unfold result, indicator_result. destruct (at_eof state); reflexivity.
  - destruct (at_eof state); reflexivity.
Qed.

Local Lemma mark_negative_read k te :
  ordinary_steps ge (stmt set_failure k te) (stmt Sskip k (PTree.set _t'3 (Vint Int.one) te)).
Proof. eapply next_step; [apply ClightLocal.step_set, eval_Econst_int | apply done]. Qed.

Local Lemma store_indicator k te : ordinary_steps ge
  (stmt Sskip (Clight.Kseq store_ferror k) (assign_result state InputError te))
  (stmt Sskip k (PTree.set _t'3 (result InputError) (assign_result state InputError te))).
Proof.
  eapply next_step; [apply ClightLocal.step_skip_seq |].
  eapply next_step; [|apply done]. apply ClightLocal.step_set.
  eapply eval_Ecast with (v1 := result InputError).
  - apply eval_Etempvar, PTree.gss.
  - unfold result, indicator_result. destruct (has_error state); reflexivity.
Qed.

(* The fragment has one control proof. The path interpretation discharges
   ordinary steps and the two deterministic indicator requests. *)
Theorem config_read_status_composes
    (path : Clight.state -> list InputEvent -> Clight.state -> Prop) k te :
  (forall s t, ordinary_steps ge s t -> path s [] t) ->
  (forall s t u es fs, path s es t -> path t fs u -> path s (es ++ fs)%list u) ->
  (forall indicator k' te', indicator_resolves ge ve indicator -> PTree.get _input te' = Some f ->
    path (stmt (file_indicator (indicator_symbol indicator) (indicator_temp indicator)) k' te')
      [event pid state indicator] (stmt Sskip k' (assign_result state indicator te'))) ->
  find_file_status (fn_body code) = [file_status_fragment] ->
  PTree.get _input te = Some f -> indicator_resolves ge ve EndOfFile -> indicator_resolves ge ve InputError ->
  path (stmt (hd Sskip (find_file_status (fn_body code))) k te) (status_events pid state)
    (stmt Sskip k (status_temps state te)).
Proof.
  intros Ordinary Append Indicator Fragment Input EOFSymbol ErrorSymbol.
  rewrite Fragment. cbn [hd]. change file_status_fragment with (Ssequence (file_indicator _feof _t'2) after_feof).
  eapply (Append _ _ _ []).
  - apply Ordinary. eapply next_step; [apply ClightLocal.step_seq | apply done].
  - unfold status_events, status_temps. set (te1 := assign_result state EndOfFile te).
    eapply (Append _ (stmt Sskip (Clight.Kseq after_feof k) te1) _ [event pid state EndOfFile]).
    + exact (Indicator EndOfFile (Clight.Kseq after_feof k) te EOFSymbol Input).
    + eapply (Append _ _ _ []).
      * apply Ordinary. apply indicator_test_steps.
      * destruct (at_eof state) eqn:Eof.
        -- eapply (Append _ _ _ []).
           ++ apply Ordinary. unfold on_eof. eapply next_step; [apply ClightLocal.step_seq | apply done].
           ++ eapply (Append _ (stmt Sskip (Clight.Kseq store_ferror k)
                  (assign_result state InputError te1)) _ [event pid state InputError] []).
              ** apply (Indicator InputError); [exact ErrorSymbol |].
                 unfold te1, assign_result. rewrite PTree.gso by discriminate. exact Input.
              ** apply Ordinary. unfold bad_read. rewrite Eof. apply store_indicator.
        -- apply Ordinary. unfold bad_read. rewrite Eof. apply mark_negative_read.
Qed.

End StatusControl.

Section ScheduledStatus.
Context (ge : Clight.genv) (code : Clight.function) (w : Host) (pid : positive) (p : Process)
  (log : DiagnosticStream) (f : val) (state : InputStream) (ve : Clight.env) (m : mem) (ids : list ConfigOwned.IdAllocation).
Hypothesis Unmapped : mapping w = None.
Hypothesis StreamPointer : isptr f.

Local Definition at_state := replace_input_life w log pid p f state ids.
Local Notation stmt := (stmt code ve m).
Local Definition result indicator := indicator_result indicator state.

Local Lemma scheduled_status_c s t : ordinary_steps ge s t -> input_path ge pid (at_state s) [] (at_state t).
Proof. intro Steps. apply InputSilent. now apply input_c_steps_replace. Qed.

Local Lemma scheduled_indicator indicator k te :
  indicator_resolves ge ve indicator -> PTree.get _input te = Some f ->
  input_path ge pid
    (at_state (stmt (file_indicator (indicator_symbol indicator) (indicator_temp indicator)) k te))
    [event pid state indicator] (at_state (stmt Sskip k (assign_result state indicator te))).
Proof.
  intros Resolves Input.
  set (cont := Clight.Kcall (Some (indicator_temp indicator)) code ve te k).
  set (pending := Clight.Callstate (indicator_external indicator) [f] cont m).
  set (returned := Clight.Returnstate (result indicator) cont m).
  eapply InputEmit with (pending := at_state pending) (resumed := at_state returned).
  - apply input_c_steps_replace; [exact Unmapped |].
    eapply next_step; [|apply done]. unfold stmt, pending, cont. now apply enter_indicator.
  - unfold at_state, replace_input_life.
    rewrite <- (replace_current_life w pid p (Running pending) (Running returned)).
    unfold returned, pending, result, event. apply InputIndicatorStep; [exact Unmapped | apply PTree.gss | reflexivity].
  - apply scheduled_status_c. eapply next_step; [apply ClightLocal.step_returnstate | apply done].
Qed.

(* The extracted status fragment executes feof, and reaches ferror only
   when feof reports true. It changes no private memory or other process. *)
Theorem config_read_scheduled_status k te :
  find_file_status (fn_body code) = [file_status_fragment] ->
  PTree.get _input te = Some f -> indicator_resolves ge ve EndOfFile -> indicator_resolves ge ve InputError ->
  input_path ge pid
    (at_state (stmt (hd Sskip (find_file_status (fn_body code))) k te)) (status_events pid state)
    (at_state (stmt Sskip k (status_temps state te))).
Proof.
  apply (config_read_status_composes ge code pid f state ve m (fun s es t => input_path ge pid (at_state s) es (at_state t))).
  - exact scheduled_status_c.
  - intros. eapply input_path_append; eassumption.
  - exact scheduled_indicator.
Qed.

End ScheduledStatus.
