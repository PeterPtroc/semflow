From Coq Require Import Relation_Operators Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From VST.msl Require Import predicates_hered.
From compcert Require Import Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigGetlineBuffer
  ConfigGetlineCall ConfigReadStart ConfigReadIO ConfigReadOuter ConfigReadGetlineStep ConfigReadStatusStep ConfigHeapCalls
  ProcessCore ProcessDiagnostics ProcessInput ProgramLink.
From SemFlow Require ClightLocal.

Local Transparent mpred Nveric Sveric.
Local Notation next_step := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition checked_length_guard handle := Sifthenelse length_test
  (Ssequence (Ssequence file_status_fragment handle) Sbreak) Sskip.

Theorem linked_checked_getline :
  match linked with
  | Some program =>
      match PTree.get _config_read (prog_defmap program) with
      | Some (Gfun (Ctypes.Internal code)) => exists handle following,
          first_reader_loop (fn_body code) = Sloop
            (Ssequence Sskip (Ssequence getline_fragment (Ssequence (checked_length_guard handle) following))) Sskip /\
          find_checked_reads (fn_body code) = [(getline_fragment, checked_length_guard handle)]
      | _ => False
      end
  | None => False
  end.
Proof. vm_compute. do 2 eexists. split; reflexivity. Qed.

Local Definition is_negative (reply : option (list ascii)) := match reply with None => true | Some _ => false end.

Local Lemma checked_length_step ge code k ve te m handle reply :
  reply_fits reply -> PTree.get _length te = Some (getline_value reply) ->
  ClightLocal.ordinary_step ge (Clight.State code (checked_length_guard handle) k ve te m)
    (Clight.State code (if is_negative reply then Ssequence (Ssequence file_status_fragment handle) Sbreak else Sskip) k ve te m).
Proof.
  intros Fit Length. unfold checked_length_guard.
  eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (is_negative reply)) (b := is_negative reply).
  - unfold length_test. eapply eval_Ebinop with (v1 := getline_value reply) (v2 := Vint Int.zero).
    + now apply eval_Etempvar.
    + apply eval_Econst_int.
    + change (Some (Val.of_bool (Int64.lt (Int64.repr (getline_count reply)) Int64.zero)) =
        Some (Val.of_bool (is_negative reply))).
      f_equal.
      replace (Val.of_bool (Int64.lt (Int64.repr (getline_count reply)) Int64.zero))
        with (bool2val (Int64.lt (Int64.repr (getline_count reply)) Int64.zero))
        by (destruct (Int64.lt (Int64.repr (getline_count reply)) Int64.zero); reflexivity).
      exact (getline_length_comparison reply Fit).
  - destruct reply; reflexivity.
Qed.

Definition checked_length_cont handle following k := Clight.Kseq (Ssequence (checked_length_guard handle) following) k.
Definition status_cont handle following k := Clight.Kseq handle (Clight.Kseq Sbreak (Clight.Kseq following k)).

Lemma checked_after_return ge code k ve te m handle following reply :
  reply_fits reply -> PTree.get _length te = Some (getline_value reply) ->
  ordinary_steps ge (Clight.State code Sskip (checked_length_cont handle following k) ve te m)
    (match reply with
     | Some _ => Clight.State code following k ve te m
     | None => Clight.State code file_status_fragment (status_cont handle following k) ve te m
     end).
Proof.
  intros Fit Length. eapply next_step; [apply ClightLocal.step_skip_seq |].
  eapply next_step; [apply ClightLocal.step_seq |].
  eapply next_step; [now apply checked_length_step with (reply := reply) |].
  destruct reply; cbn [is_negative].
  - eapply next_step; [apply ClightLocal.step_skip_seq | apply done].
  - eapply next_step; [apply ClightLocal.step_seq |].
    eapply next_step; [apply ClightLocal.step_seq | apply done].
Qed.

(* Deliver the real getline reply, then run the source guard and any
   short-circuited FILE checks. Both branches retain the returned frame
   on the dry memory that will run the scanner or the EOF handler. *)
Theorem config_read_scheduled_checked_getline (ge : Clight.genv) code w pid p log k ve te jm lb cb f fn slot
    before initial old other R handle following :
  let line := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  let cont := checked_length_cont handle following k in
  let source := Clight.State code
    (Ssequence (hd Sskip (find_getline (fn_body code))) (Ssequence (checked_length_guard handle) following)) k ve te (m_dry jm) in
  let pending := getline_request line cap f (getline_cont code cont ve te) (m_dry jm) in
  mapping w = None -> PTree.get pid (processes w) = Some p -> life p = Running source ->
  find_getline (fn_body code) = [getline_fragment] -> find_file_status (fn_body code) = [file_status_fragment] ->
  PTree.get _line ve = Some (lb, uchar_ptr) -> PTree.get _capacity ve = Some (cb, tulong) ->
  PTree.get _input te = Some f -> isptr f ->
  PTree.get _getline ve = None -> Genv.find_symbol ge _getline = Some fn ->
  Genv.find_funct_ptr ge fn = Some getline_external ->
  indicator_resolves ge ve EndOfFile -> indicator_resolves ge ve InputError ->
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  getline_frame p line cap f slot before initial old other R (m_phi jm) ->
  forall reply status buffer state current returned,
    libc_getline p line cap f before initial old pending reply status buffer state current returned ->
    exists jm',
      let temps := PTree.set _length (getline_value reply) (PTree.set _t'1 (getline_value reply) te) in
      let rest := match reply with Some _ => [] | None => status_events pid state end in
      let finished := match reply with
        | Some _ => Clight.State code following k ve temps (m_dry jm')
        | None => Clight.State code handle (Clight.Kseq Sbreak (Clight.Kseq following k)) ve
                    (status_temps state temps) (m_dry jm')
        end in
      input_path ge pid (input_host (diagnostic_host w log) pid f initial (line_heap before other)) (InputLine pid reply status :: rest)
        (replace_input_life w log pid p f state (line_heap buffer other) finished) /\
      getline_effect initial reply state status /\ getline_errno status old current /\
      buffer_extent buffer /\ getline_buffer_fits reply buffer /\ heap_matches (line_heap buffer other) jm' /\
      getline_return_frame p line cap f slot buffer state current other reply R (m_phi jm').
Proof.
  cbn zeta. intros Map At Live GetFrag StatusFrag Line Cap Input IsPtr Shadow Symbol ExternalDef EOFSymbol ErrorSymbol
    Extent Heap Owned reply status buffer state current returned Called.
  set (cont := checked_length_cont handle following k) in *.
  set (get := Clight.State code (hd Sskip (find_getline (fn_body code))) cont ve te (m_dry jm)).
  set (p' := process (parent_pid p) (errno_cell p) (Running get)).
  assert (Start : input_c_steps ge pid (input_host (diagnostic_host w log) pid f initial (line_heap before other))
      (replace_input_life w log pid p f initial (line_heap before other) get)).
  { eapply ordinary_input_steps_schedule; [|exact Map |exact At |exact Live].
    eapply next_step; [apply ClightLocal.step_seq | apply done]. }
  assert (Called' : libc_getline p' (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f before initial old
    (getline_request (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f (getline_cont code cont ve te) (m_dry jm))
    reply status buffer state current returned).
  { inversion Called; subst; econstructor; eassumption. }
  destruct (config_read_scheduled_getline ge code (update_life w pid p (Running get)) pid p' log cont ve te jm
    lb cb f fn slot before initial old other R Map (PTree.gss _ _ _) eq_refl GetFrag Line Cap Input IsPtr
    Shadow Symbol ExternalDef Extent Heap Owned) as (Enters & Responds).
  destruct (Responds _ _ _ _ _ _ Called') as (jm' & Call & Resumes & Effect & Errno & Fits & Space & Ledger & Owned').
  exists jm'. cbn zeta. split; [|exact (conj Effect (conj Errno (conj Fits (conj Space (conj Ledger Owned')))))].
  cbn zeta in Call, Resumes. unfold p' in Enters, Call, Resumes.
  repeat rewrite replace_current_life in Enters.
  repeat rewrite replace_current_life in Call.
  repeat rewrite replace_current_life in Resumes.
  eapply (input_path_append ge pid _ _ _ []).
  - apply InputSilent. exact Start.
  - eapply InputEmit; [exact Enters |exact Call |].
    eapply (input_path_append ge pid _ _ _ []); [apply InputSilent; exact Resumes |].
    set (temps := PTree.set _length (getline_value reply) (PTree.set _t'1 (getline_value reply) te)).
    pose proof (checked_after_return ge code k ve temps (m_dry jm') handle following reply
      (getline_effect_fits _ _ _ _ Effect) (PTree.gss _ _ _)) as Guard.
    destruct reply as [bytes |].
    + apply InputSilent. now apply input_c_steps_replace.
    + eapply (input_path_append ge pid _ (replace_input_life w log pid p f state (line_heap buffer other)
          (Clight.State code file_status_fragment (status_cont handle following k) ve temps (m_dry jm'))) _ []).
      * apply InputSilent. now apply input_c_steps_replace.
      * rewrite <- (app_nil_r (status_events pid state)) at 1.
        eapply (input_path_append ge pid _ _ _ (status_events pid state) []).
        -- assert (Input' : PTree.get _input temps = Some f).
           { unfold temps. repeat rewrite PTree.gso by discriminate. exact Input. }
           pose proof (config_read_scheduled_status ge code w pid p log f state ve (m_dry jm') (line_heap buffer other) Map IsPtr
             (status_cont handle following k) temps StatusFrag Input' EOFSymbol ErrorSymbol) as Checks.
           rewrite StatusFrag in Checks. exact Checks.
        -- apply InputSilent. apply input_c_steps_replace; [exact Map |].
           eapply next_step; [apply ClightLocal.step_skip_seq | apply done].
Qed.
