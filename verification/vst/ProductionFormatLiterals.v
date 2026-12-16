From Coq Require Import Bool Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import AST Clight Globalenvs Integers Memdata Memory Values.
From SemFlow Require Import ProductionCsvRecord ProductionExecution ProductionFormat ProductionReaderLiterals
  ProductionTraceStorage ProductionStoredLiteral TraceCall TraceClight.
From SemFlow Require ConfigLibc ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.

Definition literal_block p id := reader_literal_block p (trace_rename id).
Definition literal_ptr p id := Vptr (literal_block p id) Ptrofs.zero.
Definition event_id (code : Z) := match code with
  | 0 => ___stringlit_7 | 1 => ___stringlit_6 | 2 => ___stringlit_5 | 3 => ___stringlit_4
  | 4 => ___stringlit_3 | _ => ___stringlit_2 end.
Definition format_texts := [(___stringlit_1,[dash]); (___stringlit_8,prefix_format);
  (___stringlit_9,request_format); (___stringlit_10,value_format); (___stringlit_11,counts_format)] ++
  map (fun z => (event_id z, event_name z)) [0;1;2;3;4;5].

Local Lemma checked : match ProgramLink.linked with Some p =>
  forallb (fun entry => ProductionReaderLiterals.reader_literal_initialized p
    (trace_rename (fst entry),snd entry)) format_texts = true | None => False end.
Proof. vm_compute. reflexivity. Qed.
Local Lemma listed : forall id xs, In (id,xs) format_texts -> In (trace_rename id) trace_ids.
Proof.
  intros id xs InList. apply in_or_app. left. apply in_map. cbn [format_texts map app In] in InList |- *.
  repeat destruct InList as [Eq|InList]; [..|contradiction]; injection Eq as E F; subst id;
    cbn [event_id In]; tauto.
Qed.

Theorem trace_literal p ep m id xs : ProgramLink.linked = Some p -> trace_image p ep m ->
  In (id,xs) format_texts ->
  Genv.find_symbol (globalenv p) (trace_rename id) = Some (literal_block p id) /\
  ConfigLibc.dry_cstring m (literal_ptr p id) xs.
Proof.
  intros Link Image Listed. apply (stored_literal _ _ _ _ _ Image (listed _ _ Listed)).
  pose proof checked as Facts. rewrite Link in Facts.
  exact (proj1 (forallb_forall _ _) Facts _ Listed).
Qed.

Local Definition names_bytes p := match trace_info p (trace_rename _names) with
  | Some v => Genv.bytes_of_init_data_list (Genv.globalenv (loader_program p)) (gvar_init v)
  | None => [] end.
Local Definition name_value p code := decode_val Mptr
  (firstn 8 (skipn (Z.to_nat (8*code)) (names_bytes p))).
Local Lemma checked_names : match ProgramLink.linked with Some p =>
  (match trace_info p (trace_rename _names) with
   | Some v => gvar_volatile v = false /\ init_data_list_size (gvar_init v) = 48
   | None => False end) /\
  map (name_value p) [0;1;2;3;4;5] = map (fun code => literal_ptr p (event_id code)) [0;1;2;3;4;5]
  | None => False end.
Proof. vm_compute. split; [split; reflexivity|reflexivity]. Qed.

Local Lemma table_load m b ofs data : Mem.loadbytes m b 0 48 = Some data ->
  0 <= ofs <= 40 -> (8 | ofs) ->
  Mem.load Mptr m b ofs = Some (decode_val Mptr (firstn 8 (skipn (Z.to_nat ofs) data))).
Proof.
  intros Bytes Range Align. replace 48 with (ofs+(8+(40-ofs))) in Bytes by lia.
  apply Mem.loadbytes_split in Bytes as (a & rest & A & Rest & ->); try lia.
  apply Mem.loadbytes_split in Rest as (x & y & X & Y & ->); try lia.
  pose proof (Mem.loadbytes_length _ _ _ _ _ A) as La. pose proof (Mem.loadbytes_length _ _ _ _ _ X) as Lx.
  change (length x = 8%nat) in Lx. rewrite <- La, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
  rewrite List.firstn_app, Lx, Nat.sub_diag, firstn_O, app_nil_r.
  replace (firstn 8 x) with x by (rewrite <- Lx,firstn_all; reflexivity).
  rewrite Z.add_0_l in X. apply Mem.loadbytes_load; [exact X|exact Align].
Qed.

Theorem trace_event_name p ep m code : ProgramLink.linked = Some p -> trace_image p ep m -> 0 <= code <= 5 ->
  Genv.find_symbol (globalenv p) (trace_rename _names) = Some (literal_block p _names) /\
  Mem.load Mptr m (literal_block p _names) (8*code) = Some (literal_ptr p (event_id code)) /\
  ConfigLibc.dry_cstring m (literal_ptr p (event_id code)) (event_name code).
Proof.
  intros Link Image Bound. assert (Member : In code [0;1;2;3;4;5]) by (cbn [In]; lia).
  assert (Listed : In (event_id code,event_name code) format_texts).
  { apply in_or_app. right. apply in_map_iff. exists code. auto. }
  pose proof (trace_literal _ _ _ _ _ Link Image Listed) as [_ Name].
  destruct Image as ([globals Loaded] & Image).
  destruct (Image (trace_rename _names) (or_intror (or_introl eq_refl))) as (Symbol & _ & _ & Keep).
  refine (conj Symbol (conj _ Name)). pose proof checked_names as Facts. rewrite Link in Facts.
  destruct Facts as [Info Values]. rewrite map_ext_in_iff in Values. rewrite <- (Values _ Member).
  unfold name_value. apply table_load; [|lia|exists code; lia].
  unfold names_bytes, literal_block, trace_size in *.
  destruct (trace_info p (trace_rename _names)) as [v|] eqn:Var; [|contradiction].
  destruct Info as [Plain Size]. rewrite <- Size. apply (Keep _ Loaded).
  exact (proj2 (proj2 (proj2 (Genv.init_mem_characterization _ _ Var Loaded))) Plain).
Qed.
