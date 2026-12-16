From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import binop_lemmas4 juicy_mem compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev TraceClight TraceRowsEntry TraceWriteHeaderEntry TraceWriteHeaderFinish.
From SemFlow Require ClightLocal IpcMutexComposition MainCleanupTrace ProcessLinuxFile ProgramLink TraceCall TraceRecordProof TraceRecordWrite
  TraceWriteAll TraceWriteHeaderCall WritevMemory.

Local Transparent mpred Nveric Sveric.

Local Definition rows_stmt := match TraceRowsEntry.rows_loop with Sloop body _ => body | _ => Sskip end.
Local Definition batch_code := match rows_stmt with Ssequence _ batch => batch | _ => Sskip end.
Local Definition batch_loop := match batch_code with Ssequence _ (Ssequence loop _) => loop | _ => Sskip end.
Local Definition batch_tail := match batch_code with Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Local Definition batch_body := match batch_loop with Sloop body _ => body | _ => Sskip end.
Local Definition format_iteration := match batch_body with Ssequence _ iter => iter | _ => Sskip end.
Local Definition format_guard := match format_iteration with Ssequence (Ssequence _ guard) _ => guard | _ => Sskip end.
Local Definition increment_row := match format_iteration with Ssequence _ tail => tail | _ => Sskip end.
Local Definition batch_cont caller := Kseq batch_tail
  (Kloop1 rows_stmt Sskip (Kseq TraceRowsEntry.rows_tail caller)).
Local Definition format_cont caller := Kseq format_guard (Kseq increment_row (Kloop1 batch_body Sskip (batch_cont caller))).
Definition at_trace_first_batch caller b fd head text parts count index m :=
  State MainCleanupTrace.trace_write_func batch_loop (batch_cont caller) (trace_write_env head text parts)
    (PTree.set _rows (Vint Int.zero) (trace_rows_regs b fd count index)) m.
Local Definition row_text := Tstruct __1595 noattr.
Local Definition format_fn := ProgramLink.rename_func TraceCall.trace_rename f_format_row.
Local Definition format_symbol := TraceCall.trace_rename _format_row.
Local Definition format_types := [tptr TraceRecordProof.t_record; tuint; tptr row_text; tptr TraceWriteAll.t_iovec].
Local Definition batch_regs regs := PTree.set _t'3 Vtrue regs.
Definition format_row_cont caller ve regs := Kcall (Some _t'4) MainCleanupTrace.trace_write_func ve (batch_regs regs) (format_cont caller).
Definition at_format_row caller ve regs b index text parts row m :=
  Callstate (Ctypes.Internal format_fn)
    [TraceRecordWrite.slot_ptr b index; TraceRecordProof.vint (index + 1);
     Vptr text (Ptrofs.repr (144 * row)); Vptr parts (Ptrofs.repr (48 * row))]
    (format_row_cont caller ve regs) m.

Local Ltac control next := eapply Relation_Operators.rt1n_trans; [split; [next | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Local Lemma eval_uint_lt ge ve regs m x y i j :
  regs ! x = Some (TraceRecordProof.vint i) -> regs ! y = Some (TraceRecordProof.vint j) ->
  0 <= i < j -> j <= Int.max_unsigned ->
  @Clight.eval_expr ge ve regs m (Ebinop Olt (Etempvar x tuint) (Etempvar y tuint) tint) Vtrue.
Proof.
  intros X Y Range Bound.
  eapply eval_Ebinop with (v1 := TraceRecordProof.vint i) (v2 := TraceRecordProof.vint j);
    [now apply eval_Etempvar | now apply eval_Etempvar |].
  change (Some (Val.of_bool (Int.ltu (Int.repr i) (Int.repr j))) = Some Vtrue).
  unfold Int.ltu. rewrite !Int.unsigned_repr by lia. destruct zlt; lia || reflexivity.
Qed.

Theorem linked_trace_rows_starts_batch program caller b fd head text parts count index m :
  0 <= index < count -> count <= Int.max_unsigned ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (at_trace_rows_loop caller b fd head text parts count index m)
    (at_trace_first_batch caller b fd head text parts count index m).
Proof.
  intros Range Bound. unfold at_trace_rows_loop, at_trace_first_batch.
  control ltac:(apply ClightLocal.step_loop). seq.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply eval_uint_lt; [apply PTree.gss | unfold trace_rows_regs; rewrite PTree.gso by discriminate; apply PTree.gss | exact Range | exact Bound] | reflexivity]).
  skip. seq. control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero); constructor). skip.
  seq. apply Relation_Operators.rt1n_refl.
Qed.

Definition at_trace_batch_test caller ve regs m := State MainCleanupTrace.trace_write_func
  batch_loop (batch_cont caller) ve regs m.

Local Lemma linked_format_symbol :
  match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) format_symbol = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some (Ctypes.Internal format_fn)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Lemma eval_row_record program ve regs m b index :
  ProgramLink.linked = Some program -> regs ! _shared = Some (Vptr b Ptrofs.zero) ->
  regs ! _index = Some (TraceRecordProof.vint index) -> 0 <= index <= Int.max_unsigned ->
  @Clight.eval_expr (globalenv program) ve regs m TraceRecordWrite.slot_expr (TraceRecordWrite.slot_ptr b index).
Proof.
  intros Linked Shared Index Range. pose proof TraceRecordWrite.linked_layout as Layout. rewrite Linked in Layout.
  pose proof (proj1 Layout) as Size.
  assert (Member : TraceRecordWrite.member_at (globalenv program) _Shared _trace 792).
  { eapply TraceRecordWrite.layout_member; [exact Layout | left; reflexivity]. }
  unfold TraceRecordWrite.member_at in Member.
  destruct ((genv_cenv (globalenv program)) ! _Shared) as [co |] eqn:Composite; [|contradiction].
  unfold TraceRecordWrite.slot_expr. eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.repr 792)) (v2 := TraceRecordProof.vint index).
  - eapply eval_Elvalue with (bf := Full) (loc := b) (ofs := Ptrofs.repr 792).
    + change (Ptrofs.repr 792) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 792)).
      eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := 792) (co := co);
        [|reflexivity | exact Composite | exact Member].
      eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
      * now apply eval_Ederef, eval_Etempvar.
      * apply deref_loc_copy. reflexivity.
    + apply deref_loc_reference. reflexivity.
  - now apply eval_Etempvar.
  - change (Some (Vptr b (Ptrofs.add (Ptrofs.repr 792) (Ptrofs.mul
      (Ptrofs.repr (@Ctypes.sizeof (globalenv program) TraceRecordProof.t_record))
      (Ptrofs.repr (Int.unsigned (Int.repr index)))))) = Some (TraceRecordWrite.slot_ptr b index)).
    rewrite Size, Int.unsigned_repr by lia.
    unfold TraceRecordWrite.slot_ptr, TraceRecordWrite.slot_offset. now rewrite ptrofs_mul_repr, ptrofs_add_repr.
Qed.

Local Definition row_number := Ebinop Oadd (Etempvar _index tuint) (Econst_int Int.one tint) tuint.
Local Definition row_offset := Ebinop Omul (Econst_int (Int.repr 3) tint) (Etempvar _rows tint) tint.
Local Definition array_slot id elem cap offset := Ebinop Oadd (Evar id (tarray elem cap)) offset (tptr elem).

Local Lemma eval_array_slot (ge : genv) ve regs m id elem cap b by_expr i stride :
  ve ! id = Some (b, tarray elem cap) -> @Ctypes.sizeof ge elem = stride ->
  0 <= i <= Int.max_signed -> typeof by_expr = tint ->
  @Clight.eval_expr ge ve regs m by_expr (TraceRecordProof.vint i) ->
  @Clight.eval_expr ge ve regs m (array_slot id elem cap by_expr) (Vptr b (Ptrofs.repr (stride * i))).
Proof.
  intros Binding Size Range OffsetType Offset.
  unfold array_slot. eapply eval_Ebinop with (v1 := Vptr b Ptrofs.zero) (v2 := TraceRecordProof.vint i).
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_local.
    + apply deref_loc_reference. reflexivity.
  - exact Offset.
  - rewrite OffsetType. change (Some (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.mul
      (Ptrofs.repr (@Ctypes.sizeof ge elem)) (Ptrofs.repr (Int.signed (Int.repr i)))))) =
      Some (Vptr b (Ptrofs.repr (stride * i)))).
    rewrite Size, Int.signed_repr by rep_lia. now rewrite Ptrofs.add_zero_l, ptrofs_mul_repr.
Qed.

Theorem linked_trace_batch_calls_format_row program caller ve regs m b index count text parts row :
  ProgramLink.linked = Some program -> 0 <= index < count -> count <= Int.max_unsigned -> 0 <= row < 32 ->
  regs ! _shared = Some (Vptr b Ptrofs.zero) -> regs ! _index = Some (TraceRecordProof.vint index) ->
  regs ! _count = Some (TraceRecordProof.vint count) -> regs ! _rows = Some (TraceRecordProof.vint row) ->
  ve ! format_symbol = None ->
  ve ! _text = Some (text, trace_text_type) -> ve ! _parts = Some (parts, trace_parts_type) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (at_trace_batch_test caller ve regs m) (at_format_row caller ve regs b index text parts row m).
Proof.
  intros Linked Range CountBound Row Shared Index Count Rows Global Text Parts.
  pose proof linked_format_symbol as Symbol. rewrite Linked in Symbol. destruct Symbol as (fn & Position & Function).
  pose proof TraceWriteHeaderEntry.linked_header_stack_layout as Layout. rewrite Linked in Layout. destruct Layout as (IovecSize & ArraySize & _).
  assert (RowSize : @Ctypes.sizeof (globalenv program) row_text = 144).
  { change (@Ctypes.sizeof (globalenv program) row_text * 32 = 4608) in ArraySize. lia. }
  assert (BelowBatch : Int.lt (Int.repr row) (Int.repr 32) = true).
  { unfold Int.lt. rewrite !Int.signed_repr by rep_lia. destruct zlt; lia || reflexivity. }
  assert (RowNumber : @Clight.eval_expr (globalenv program) ve (batch_regs regs) m row_number (TraceRecordProof.vint (index + 1))).
  { eapply eval_Ebinop with (v1 := TraceRecordProof.vint index) (v2 := Vint Int.one);
      [apply eval_Etempvar; unfold batch_regs; now rewrite PTree.gso by discriminate | constructor |].
    change (Some (Vint (Int.add (Int.repr index) Int.one)) = Some (TraceRecordProof.vint (index + 1))).
    unfold Int.add. rewrite Int.unsigned_repr by lia. reflexivity. }
  assert (IovecIndex : @Clight.eval_expr (globalenv program) ve (batch_regs regs) m row_offset (TraceRecordProof.vint (3 * row))).
  { eapply eval_Ebinop with (v1 := Vint (Int.repr 3)) (v2 := TraceRecordProof.vint row);
      [constructor | apply eval_Etempvar; unfold batch_regs; now rewrite PTree.gso by discriminate |].
    change (Some (Vint (Int.mul (Int.repr 3) (Int.repr row))) = Some (TraceRecordProof.vint (3 * row))).
    unfold Int.mul. rewrite (Int.unsigned_repr row) by rep_lia. reflexivity. }
  unfold at_trace_batch_test. control ltac:(apply ClightLocal.step_loop). do 2 seq.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply eval_Ebinop with (v1 := TraceRecordProof.vint row) (v2 := Vint (Int.repr 32));
      [now apply eval_Etempvar | constructor
      | change (Some (Val.of_bool (Int.lt (Int.repr row) (Int.repr 32))) = Some Vtrue); now rewrite BelowBatch]
    | reflexivity]).
  control ltac:(eapply ClightLocal.step_set with (v := Vtrue); eapply eval_Ecast with (v1 := Vtrue);
    [eapply eval_uint_lt; eassumption | reflexivity]). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [apply eval_Etempvar, PTree.gss | reflexivity]). skip. do 2 seq.
  unfold at_format_row, format_row_cont.
  eapply Relation_Operators.rt1n_trans; [split | apply Relation_Operators.rt1n_refl].
  - eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := format_types) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + change (@Clight.eval_expr (globalenv program) ve (batch_regs regs) m
        (Evar format_symbol (Tfunction format_types tint cc_default)) (Vptr fn Ptrofs.zero)).
      eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
      * apply eval_Evar_global; [exact Global | exact Position].
      * apply deref_loc_reference. reflexivity.
    + unfold format_types. eapply eval_Econs with (v1 := TraceRecordWrite.slot_ptr b index).
      * eapply (eval_row_record program); [exact Linked | unfold batch_regs; rewrite PTree.gso by discriminate; exact Shared
          | unfold batch_regs; rewrite PTree.gso by discriminate; exact Index | lia].
      * reflexivity.
      * eapply eval_Econs with (v1 := TraceRecordProof.vint (index+1)); [exact RowNumber | reflexivity |].
        eapply eval_Econs with (v1 := Vptr text (Ptrofs.repr (144 * row))).
        -- eapply (eval_array_slot (globalenv program) ve (batch_regs regs) m _ row_text 32 text _ row 144);
            [exact Text | exact RowSize | rep_lia | reflexivity |].
           apply eval_Etempvar. unfold batch_regs. now rewrite PTree.gso by discriminate.
        -- reflexivity.
        -- eapply eval_Econs with (v1 := Vptr parts (Ptrofs.repr (48 * row))).
           ++ replace (48 * row) with (16 * (3 * row)) by lia.
              eapply (eval_array_slot (globalenv program) ve (batch_regs regs) m _ TraceWriteAll.t_iovec 96 parts _ (3 * row) 16);
                [exact Parts | exact IovecSize | rep_lia | reflexivity | exact IovecIndex].
           ++ reflexivity.
           ++ constructor.
    + exact Function.
    + reflexivity.
  - reflexivity.
Qed.

Theorem linked_trace_rows_calls_first_format_row program caller b fd head text parts count index m :
  ProgramLink.linked = Some program -> 0 <= index < count -> count <= Int.max_unsigned ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (at_trace_rows_loop caller b fd head text parts count index m)
    (at_format_row caller (trace_write_env head text parts)
      (PTree.set _rows (Vint Int.zero) (trace_rows_regs b fd count index)) b index text parts 0 m).
Proof.
  intros Linked Range Bound.
  pose proof (linked_trace_rows_starts_batch program caller b fd head text parts count index m Range Bound) as Start.
  set (regs := PTree.set _rows (Vint Int.zero) (trace_rows_regs b fd count index)).
  assert (Shared : regs ! _shared = Some (Vptr b Ptrofs.zero)).
  { unfold regs, trace_rows_regs, trace_write_regs. do 6 (rewrite PTree.gso by discriminate). apply PTree.gss. }
  assert (Index : regs ! _index = Some (TraceRecordProof.vint index)).
  { unfold regs, trace_rows_regs. rewrite PTree.gso by discriminate. apply PTree.gss. }
  assert (Count : regs ! _count = Some (TraceRecordProof.vint count)).
  { unfold regs, trace_rows_regs. do 2 (rewrite PTree.gso by discriminate). apply PTree.gss. }
  assert (Rows : regs ! _rows = Some (TraceRecordProof.vint 0)) by (unfold regs; apply PTree.gss).
  assert (Global : (trace_write_env head text parts) ! format_symbol = None).
  { unfold trace_write_env. do 3 (rewrite PTree.gso by (vm_compute; discriminate)). apply PTree.gempty. }
  assert (Text : (trace_write_env head text parts) ! _text = Some (text, trace_text_type)).
  { unfold trace_write_env. rewrite PTree.gso by discriminate. apply PTree.gss. }
  assert (Parts : (trace_write_env head text parts) ! _parts = Some (parts, trace_parts_type))
    by (unfold trace_write_env; apply PTree.gss).
  pose proof (linked_trace_batch_calls_format_row program caller _ regs m b index count text parts 0
    Linked Range Bound ltac:(lia) Shared Index Count Rows Global Text Parts) as Call.
  apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Start | exact Call].
Qed.

Theorem scheduled_trace_write_header_reaches_first_row program w now sleeps out p caller jm view b global sh count e F :
  let pid := file_owner out in
  let fd := file_descriptor out in
  let header := TraceWriteHeaderCall.header_vector global sh in
  let payload_mem := TraceWriteAll.payload_at (TraceWriteAll.vector_payload header) in
  let counter := TraceRecordProof.trace_count (Vptr b Ptrofs.zero) count in
  let final_out := output_file pid fd (file_contents out ++ csv_header_bytes) in
  ProgramLink.linked = Some program -> Genv.find_symbol (globalenv program) TraceWriteHeaderCall.header_symbol = Some global ->
  PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (trace_write_entry caller (Vptr b Ptrofs.zero) fd (m_dry jm)) ->
  mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> readable_share sh -> 0 < count <= Int.max_unsigned ->
  app_pred (payload_mem * (TraceWriteAll.errno_word (errno_cell p) e * (counter * F)))%logic (m_phi jm) ->
  exists head text parts final request reply,
    let regs := PTree.set _rows (Vint Int.zero) (trace_rows_regs b fd count 0) in
    let call := at_format_row caller (trace_write_env head text parts) regs b 0 text parts 0 (m_dry final) in
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out) request /\
    ProcessLinuxFile.linux_file_step request (FileWritev (Transferred 40%nat)) reply /\
    ProcessLinuxFile.linux_file_c_steps pid reply
      (file_host (timed_host (update_life w pid p (Running call)) now sleeps) final_out) /\
    head <> shared_block view /\ text <> shared_block view /\ parts <> shared_block view /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\ ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (TraceWriteAll.descriptors (Vptr head Ptrofs.zero) [header] *
      (payload_mem * (TraceWriteAll.errno_word (errno_cell p) e * (trace_rows_at text parts * (counter * F)))))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Symbol Idle Found At Mapped Valid Current Readable Nonempty Owned.
  set (pid := file_owner out) in *.
  set (fd := file_descriptor out) in *.
  set (counter := TraceRecordProof.trace_count (Vptr b Ptrofs.zero) count) in *.
  destruct (scheduled_trace_write_full_header program w now sleeps out p caller (Vptr b Ptrofs.zero) jm view global sh e
    (counter * F)%logic Linked Symbol Idle Found At Mapped Valid Current Readable Owned)
    as (head & text & parts & final & request & reply & Begin & Transfer & Header & Head & Text & Parts & Synced & Ghost & WithCounter).
  set (hdr := TraceWriteHeaderCall.header_vector global sh) in *.
  set (final_out := output_file pid fd (file_contents out ++ csv_header_bytes)) in *.
  set (rest := (TraceWriteAll.descriptors (Vptr head Ptrofs.zero) [hdr] *
      (TraceWriteAll.payload_at (TraceWriteAll.vector_payload hdr) *
       (TraceWriteAll.errno_word (errno_cell p) e * (trace_rows_at text parts * F))))%logic).
  assert (ReadableCount : app_pred (counter * rest)%logic (m_phi final)).
  { eapply WritevMemory.use_derives; [|exact WithCounter]. unfold rest. cancel. }
  set (at_count := at_trace_rows caller (Vptr b Ptrofs.zero) fd head text parts (m_dry final)).
  set (w_count := update_life w pid p (Running at_count)).
  set (p_count := process (parent_pid p) (errno_cell p) (Running at_count)).
  pose proof (scheduled_trace_write_acquires_count program w_count now sleeps final_out pid p_count caller final view b fd head text parts
    count rest Linked Idle (PTree.gss _ _ _) eq_refl Mapped Synced ReadableCount) as Acquire.
  unfold w_count, p_count, update_life, replace_processes in Acquire. cbn in Acquire. rewrite PTree.set2 in Acquire.
  set (at_loop := at_trace_rows_loop caller b fd head text parts count 0 (m_dry final)) in *.
  set (w_loop := update_life w pid p (Running at_loop)).
  set (p_loop := process (parent_pid p) (errno_cell p) (Running at_loop)).
  pose proof (linked_trace_rows_calls_first_format_row program caller b fd head text parts count 0 (m_dry final)
    Linked ltac:(lia) (proj2 Nonempty)) as Call.
  fold at_loop in Call.
  pose proof (IpcMutexComposition.schedule_in_view program pid w_loop p_loop _ _ view now sleeps final_out
    Linked Idle (PTree.gss _ _ _) eq_refl Mapped (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Call Synced)) as Invoke.
  unfold w_loop, p_loop, update_life, replace_processes in Invoke. cbn in Invoke. rewrite PTree.set2 in Invoke.
  exists head, text, parts, final, request, reply. cbn zeta.
  refine (conj Begin (conj Transfer (conj _ (conj Head (conj Text (conj Parts (conj Synced (conj Ghost WithCounter)))))))).
  apply clos_rt_rt1n. eapply rt_trans; [apply clos_rt1n_rt; exact Header |].
  eapply rt_trans; apply clos_rt1n_rt; [exact Acquire | exact Invoke].
Qed.
