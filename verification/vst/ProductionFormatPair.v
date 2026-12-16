From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionCollectLoop ProductionCsvRecord ProductionExecution ProductionFairCollection
  ProductionFormat ProductionFormatBranch ProductionFormatInputs ProductionFormatLiterals ProductionFormatPrefix
  ProductionFormatStore ProductionFormatSuffix ProductionMainHeader ProductionRecordImage ProductionTraceStorage
  ProductionWorkerDispatch ProductionWriteSite TraceClight TraceFormatEntry TraceRecordProof.
From SemFlow Require ConfigActors ConfigLibc ProductionDiagnostics ProgramLink TraceRecordWrite TraceRowsCall WritevMemory.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma prefix_render p ep m r code cfg cell pid a : ProgramLink.linked = Some p -> trace_image p ep m ->
  0 <= r < trace_cap -> 0 <= code <= 5 -> 0 < pid <= Int.max_signed ->
  ConfigLibc.dry_cstring m (actor_at cfg cell) (actor_bytes a) ->
  render m (literal_ptr p ___stringlit_8) (prefix_args p r code cfg cell pid) (row_prefix (r+1) code a pid).
Proof.
  intros Link Image Bound Code Pid Actor.
  destruct (trace_event_name p ep m code Link Image Code) as (_ & _ & Name).
  destruct (trace_literal p ep m ___stringlit_8 prefix_format Link Image ltac:(right;left;reflexivity)) as [_ Fmt].
  pose proof (RenderPrefix _ _ (Int.repr (r+1)) _ _ (Int64.repr pid) _ _ Fmt Name Actor) as Render.
  unfold trace_cap in Bound. rewrite Int.unsigned_repr, Int64.signed_repr in Render by rep_lia. exact Render.
Qed.
Lemma suffix_render p ep m code kind x y result : ProgramLink.linked = Some p -> trace_image p ep m ->
  0 <= kind <= 255 -> 0 <= x <= 32 -> 0 <= y <= 32 ->
  render m (literal_ptr p (suffix_id code)) (suffix_args code kind x y result) (row_suffix code kind x y result).
Proof.
  intros Link Image Kind X Y. unfold suffix_id,suffix_args,row_suffix.
  destruct (counts_case code).
  - destruct (trace_literal p ep m ___stringlit_11 counts_format Link Image ltac:(do 4 right;left;reflexivity)) as [_ Fmt].
    pose proof (RenderCounts _ _ (Int.repr kind) (Int.repr x) (Int.repr y) Fmt) as Render.
    rewrite !Int.unsigned_repr in Render by rep_lia. exact Render.
  - destruct (value_case code).
    + destruct (trace_literal p ep m ___stringlit_10 value_format Link Image ltac:(do 3 right;left;reflexivity)) as [_ Fmt].
      pose proof (RenderValue _ _ (Int.repr kind) result Fmt) as Render. rewrite Int.unsigned_repr in Render by rep_lia. exact Render.
    + destruct (trace_literal p ep m ___stringlit_9 request_format Link Image ltac:(do 2 right;left;reflexivity)) as [_ Fmt].
      pose proof (RenderRequest _ _ (Int.repr kind) Fmt) as Render. rewrite Int.unsigned_repr in Render by rep_lia. exact Render.
Qed.
Lemma row_image_frame b r actor id pid code result kind x y m m' P :
  Mem.unchanged_on P m m' -> (forall z, P b z) -> image_at m b r actor id pid code result kind x y ->
  image_at m' b r actor id pid code result kind x y.
Proof.
  intros Keep Protect (A & B & C & D & E & F & G & H). unfold image_at. cbn zeta.
  repeat split; (eapply Mem.load_unchanged_on; [exact Keep|intros;apply Protect|eassumption]).
Qed.
Definition text_buffer text := memory_block Tsh 4608 (Vptr text Ptrofs.zero).
Definition row_text_bytes m text row pre post :=
  Mem.loadbytes m text (144*row) (Zlength pre) = Some (map Byte pre) /\
  Mem.loadbytes m text (144*row+96) (Zlength post) = Some (map Byte post).
Definition row_start caller b r text row parts u v s m :=
  format_body caller (TraceRecordWrite.slot_ptr b r) (vint (r+1)) (Vptr text (Ptrofs.repr (144*row))) parts
    u v s (fn_body TraceRowsCall.format_fn) m.

Theorem write_site_pair points p call run origin view ep fd out caller b r text row parts u v s jm F
    cfg cell id pid code result kind x y a i :
  let pre := row_prefix (r+1) code a pid in let post := row_suffix code kind x y result in
  let ve := format_env u v s in
  ProgramLink.linked = Some p -> execution p (linux points) call run -> fairly_scheduled p (linux points) call run ->
  text <> shared_block view -> text <> b -> 0 <= row < 32 -> 0 <= r < trace_cap -> 0 <= code <= 5 ->
  0 < pid <= Int.max_signed -> 0 <= kind <= 255 -> 0 <= x <= 32 -> 0 <= y <= 32 ->
  Zlength pre < 96 -> Zlength post < 48 ->
  image_at (m_dry jm) b r (actor_at cfg cell) id (Int.repr pid) code result kind x y ->
  ConfigLibc.dry_cstring (m_dry jm) (actor_at cfg cell) (actor_bytes a) ->
  (forall j, (text_buffer text * F)%logic (m_phi j) -> trace_image p ep (m_dry j)) ->
  (text_buffer text * F)%logic (m_phi jm) -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  write_site call origin view ep fd out (row_start caller b r text row parts u v s (m_dry jm)) (at_state run i) ->
  exists j after regs ret, (i < j)%nat /\ suffix_regs regs b r text row parts (vint (Zlength pre)) /\ scratch ret /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (outside_field text (144*row) 144) (m_dry jm) (m_dry after) /\
    row_text_bytes (m_dry after) text row pre post /\ (text_buffer text * F)%logic (m_phi after) /\
    write_site call origin view ep fd out (print_done post (suffix_cont caller ve regs ret) (m_dry after)) (at_state run j).
Proof.
  intros pre post ve Link Exec Fair Private Apart Row Range Code Pid Kind X Y Fits Fits' Data Actor Static Own Sync Site.
  pose proof (Static jm Own) as Image.
  destruct (linked_prefix_call p (root_pid call) (process None ep (Running (row_start caller b r text row parts u v s (m_dry jm))))
    (host_of (at_state run i)) ep caller b r text row parts u v s _ cfg cell id pid code result kind x y Link Image Range Code Pid Data)
    as (te & Reg & Path).
  destruct (write_site_readonly _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Site Sync Path) as (t & T & Call).
  pose proof (prefix_render p ep _ r code cfg cell pid a Link Image Range Code Pid Actor) as Render.
  destruct (write_site_snprintf _ _ _ _ _ _ _ _ _ t text 4608 (144*row) 96 _ _ _ jm pre F Exec Fair Private Sync
    ltac:(lia) ltac:(lia) ltac:(rep_lia) Fits Render Own Call) as (k & mid & K & Import & Keep & Bytes & Frame & Printed).
  pose proof (Static mid Frame) as Loaded.
  pose proof (row_image_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Keep ltac:(intro; left;exact (not_eq_sym Apart)) Data) as Data'.
  destruct (linked_suffix_call p (root_pid call) (process None ep (Running (print_done pre (prefix_cont caller ve te) (m_dry mid))))
    (host_of (at_state run k)) ep caller b r text row parts u v s _ _ id _ code result kind x y te pre Link Loaded Range Code Data' Reg)
    as (regs & ret & Regs & Tmp & Branch).
  destruct (write_site_readonly _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Printed Import Branch) as (l & L & Call').
  pose proof (suffix_render p ep _ code kind x y result Link Loaded Kind X Y) as Render'.
  destruct (write_site_snprintf _ _ _ _ _ _ _ _ _ l text 4608 (144*row+96) 48 _ _ _ mid post F Exec Fair Private Import
    ltac:(lia) ltac:(lia) ltac:(rep_lia) Fits' Render' Frame Call') as (j & after & J & Final & Keep' & Bytes' & Frame' & Done).
  exists j,after,regs,ret. split; [lia|]. refine (conj Regs (conj Tmp (conj Final (conj _ (conj (conj _ Bytes') (conj Frame' Done)))))).
  - eapply Mem.unchanged_on_trans with (m2 := m_dry mid);
      eapply Mem.unchanged_on_implies; [exact Keep| |exact Keep'|]; unfold outside_field; intros; intuition lia.
  - eapply Mem.loadbytes_unchanged_on; [exact Keep'| |exact Bytes]. intros. right. left. lia.
Qed.
