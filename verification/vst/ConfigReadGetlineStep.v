From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From VST.msl Require Import predicates_hered.
From compcert Require Import Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigGetlineBuffer
  ConfigGetlineCall ConfigReadStart ConfigHeapCalls ProcessCore ProcessDiagnostics ProcessInput ProgramLink.
From SemFlow Require ClightLocal.

Local Transparent mpred Nveric Sveric.

Local Notation next_step := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition getline_cont code k ve te := Clight.Kcall (Some _t'1) code ve te
  (Clight.Kseq (Sset _length (Etempvar _t'1 tlong)) k).

Theorem enters_generated_getline (ge : Clight.genv) code k ve te m lb cb f fn :
  find_getline (fn_body code) = [getline_fragment] ->
  PTree.get _line ve = Some (lb, uchar_ptr) ->
  PTree.get _capacity ve = Some (cb, tulong) ->
  PTree.get _input te = Some f -> isptr f ->
  PTree.get _getline ve = None -> Genv.find_symbol ge _getline = Some fn ->
  Genv.find_funct_ptr ge fn = Some getline_external ->
  ordinary_steps ge
    (Clight.State code (hd Sskip (find_getline (fn_body code))) k ve te m)
    (getline_request (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f (getline_cont code k ve te) m).
Proof.
  intros Fragment Line Cap Input Ptr Unshadowed Symbol ExternalDef.
  rewrite Fragment. cbn [hd]. unfold getline_fragment, getline_cont, getline_request.
  eapply next_step; [apply ClightLocal.step_seq |].
  eapply next_step; [|apply done].
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_global.
    + apply deref_loc_reference. reflexivity.
  - eapply eval_Econs with (v1 := Vptr lb Ptrofs.zero).
    + apply eval_Eaddrof. now apply eval_Evar_local.
    + reflexivity.
    + eapply eval_Econs with (v1 := Vptr cb Ptrofs.zero).
      * apply eval_Eaddrof. now apply eval_Evar_local.
      * reflexivity.
      * eapply eval_Econs with (v1 := f); [now apply eval_Etempvar | |constructor].
        now destruct f.
  - exact ExternalDef.
Qed.

Theorem getline_return_assigns_length ge code k ve te reply m :
  let temps := PTree.set _t'1 (getline_value reply) te in
  ordinary_steps ge (Clight.Returnstate (getline_value reply) (getline_cont code k ve te) m)
    (Clight.State code Sskip k ve (PTree.set _length (getline_value reply) temps) m).
Proof.
  cbn zeta. unfold getline_cont.
  eapply next_step; [apply ClightLocal.step_returnstate |].
  eapply next_step; [apply ClightLocal.step_skip_seq |].
  eapply next_step; [|apply done]. apply ClightLocal.step_set.
  apply eval_Etempvar, PTree.gss.
Qed.

(* The application takes the generated ordinary steps to the exact pending
   libc call. Every modeled return resumes the generated assignment and
   supplies its VST postcondition on the same resulting dry memory. *)
Theorem config_read_scheduled_getline (ge : Clight.genv) code w pid p log k ve te jm lb cb f fn slot
    before initial old other R :
  let line := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  let source := Clight.State code (hd Sskip (find_getline (fn_body code))) k ve te (m_dry jm) in
  let pending := getline_request line cap f (getline_cont code k ve te) (m_dry jm) in
  let start := input_host (diagnostic_host w log) pid f initial (line_heap before other) in
  let waiting := input_host (diagnostic_host (update_life w pid p (Running pending)) log) pid f initial (line_heap before other) in
  mapping w = None -> PTree.get pid (processes w) = Some p -> life p = Running source ->
  find_getline (fn_body code) = [getline_fragment] ->
  PTree.get _line ve = Some (lb, uchar_ptr) -> PTree.get _capacity ve = Some (cb, tulong) ->
  PTree.get _input te = Some f -> isptr f ->
  PTree.get _getline ve = None -> Genv.find_symbol ge _getline = Some fn ->
  Genv.find_funct_ptr ge fn = Some getline_external ->
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  getline_frame p line cap f slot before initial old other R (m_phi jm) ->
  input_c_steps ge pid start waiting /\
  forall reply status buffer state current returned,
    libc_getline p line cap f before initial old pending reply status buffer state current returned ->
    exists jm',
      let resumed := input_host (diagnostic_host (update_life w pid p (Running returned)) log) pid f state (line_heap buffer other) in
      let temps := PTree.set _length (getline_value reply) (PTree.set _t'1 (getline_value reply) te) in
      let finished := Clight.State code Sskip k ve temps (m_dry jm') in
      input_step ge waiting (InputLine pid reply status) resumed /\
      input_c_steps ge pid resumed
        (input_host (diagnostic_host (update_life w pid p (Running finished)) log) pid f state (line_heap buffer other)) /\
      getline_effect initial reply state status /\ getline_errno status old current /\
      buffer_extent buffer /\ getline_buffer_fits reply buffer /\ heap_matches (line_heap buffer other) jm' /\
      getline_return_frame p line cap f slot buffer state current other reply R (m_phi jm').
Proof.
  cbn zeta. intros Map At Live Fragment Line Cap InPtr IsPtr Shadow Symbol ExternalDef Extent Heap Owned.
  pose proof (enters_generated_getline ge code k ve te (m_dry jm) lb cb f fn
    Fragment Line Cap InPtr IsPtr Shadow Symbol ExternalDef) as Entered.
  split.
  - eapply ordinary_input_steps_schedule; eassumption.
  - intros reply status buffer state current returned Called.
    destruct (getline_call_realizes_contract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Extent Heap Owned Called)
      as (jm' & Returned & Effect & Errno & NewExtent & Fit & NewHeap & Post).
    exists jm'. cbn zeta. split.
    + set (pending := getline_request (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f (getline_cont code k ve te) (m_dry jm)) in *.
      rewrite <- (replace_current_life w pid p (Running pending) (Running returned)).
      eapply InputLineStep with (p := process (parent_pid p) (errno_cell p) (Running pending));
        cbn; try exact Map; try exact Extent; try apply PTree.gss; try reflexivity.
      inversion Called; subst; econstructor; eassumption.
    + split; [|exact (conj Effect (conj Errno (conj NewExtent (conj Fit (conj NewHeap Post)))))].
      rewrite <- (replace_current_life w pid p (Running returned) (Running
        (Clight.State code Sskip k ve
          (PTree.set _length (getline_value reply) (PTree.set _t'1 (getline_value reply) te)) (m_dry jm')))).
      eapply ordinary_input_steps_schedule; [rewrite Returned; apply getline_return_assigns_length |exact Map |apply PTree.gss |reflexivity].
Qed.

(* Local variables and external names survive translation-unit scoping.
   Check the call fragments and declarations after the six-unit link. *)
Theorem linked_reader_stdio :
  match linked with
  | Some program =>
      (match PTree.get _config_read (prog_defmap program) with
       | Some (Gfun (Ctypes.Internal code)) =>
           find_getline (fn_body code) = [getline_fragment] /\
           find_file_status (fn_body code) = [file_status_fragment]
       | _ => False
       end) /\
      PTree.get _getline (prog_defmap program) = Some (Gfun getline_external) /\
      PTree.get _feof (prog_defmap program) = Some (Gfun (indicator_external EndOfFile)) /\
      PTree.get _ferror (prog_defmap program) = Some (Gfun (indicator_external InputError))
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.
