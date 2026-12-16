From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import AST Clight Globalenvs Integers Memdata Memory Values.
From SemFlow Require Import ProductionExecution ProductionTraceStorage ProductionWriteVectors TraceWriteAll TraceWriteHeaderCall TraceWriteHeaderEntry.
From SemFlow Require MainClight ProgramLink TraceClight.
Local Open Scope Z_scope.

Definition header_readable m global := Mem.loadbytes m global 0 40 = Some (map Byte csv_header_bytes).

Local Lemma linked_header_info : match ProgramLink.linked with
  | Some program => match Genv.find_symbol (globalenv program) header_symbol with
    | Some b => Genv.find_var_info (Genv.globalenv (loader_program program)) b = Some TraceClight.v_header
    | None => False end
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma header_prefix m global : Mem.loadbytes m global 0 (40+1) = Some (map Byte (csv_header_bytes ++ [Byte.zero])) ->
  header_readable m global.
Proof.
  intro Bytes.
  apply Mem.loadbytes_split in Bytes as (first & rest & First & Last & Full); try lia.
  pose proof (Mem.loadbytes_length _ _ _ _ _ First) as Len.
  apply (f_equal (firstn 40)) in Full. change (length first = 40%nat) in Len.
  rewrite List.firstn_app, Len, Nat.sub_diag, firstn_O, app_nil_r in Full.
  replace (firstn 40 first) with first in Full by (rewrite <- Len, firstn_all; reflexivity).
  unfold header_readable. rewrite First, <- Full. reflexivity.
Qed.

Theorem loaded_header program globals m cell global :
  ProgramLink.linked = Some program -> Genv.init_mem (loader_program program) = Some globals ->
  Genv.find_symbol (globalenv program) MainClight._stderr = Some cell ->
  Mem.unchanged_on (fun a _ => a <> cell /\ Mem.valid_block globals a) globals m ->
  Genv.find_symbol (globalenv program) header_symbol = Some global ->
  global <> cell /\ Mem.valid_block globals global /\ header_readable m global.
Proof.
  intros Link Loaded Stderr Kept Symbol. pose proof linked_header_info as Info. rewrite Link, Symbol in Info.
  assert (Apart : global <> cell).
  { intro Eq. subst cell. pose proof (Genv.genv_vars_inj _ _ _ Symbol Stderr) as Eq.
    vm_compute in Eq. discriminate Eq. }
  pose proof (Genv.find_var_info_not_fresh _ _ Loaded Info) as Live.
  destruct (Genv.init_mem_characterization _ _ Info Loaded) as (_ & _ & _ & Content).
  assert (Bytes : Mem.loadbytes globals global 0 (40+1) = Some (map Byte (csv_header_bytes ++ [Byte.zero])))
    by exact (Content eq_refl).
  refine (conj Apart (conj Live _)). apply header_prefix.
  eapply Mem.loadbytes_unchanged_on; [exact Kept|intros; now split|exact Bytes].
Qed.

Theorem static_header program eb eo m global : ProgramLink.linked = Some program ->
  trace_image program (Vptr eb eo) m -> Genv.find_symbol (globalenv program) header_symbol = Some global ->
  Mem.valid_block m global /\ global <> eb /\ header_readable m global.
Proof.
  intros Linked ([globals Loaded] & Image) Symbol.
  destruct (Image header_symbol (or_introl eq_refl)) as (At & Live & Err & Content).
  rewrite Symbol in At. injection At as Eq. rewrite <- Eq in Live,Err,Content.
  split; [exact Live|]. split; [exact (Err _ _ eq_refl)|].
  pose proof linked_header_info as Info. rewrite Linked,Symbol in Info.
  unfold trace_size,trace_info in Content. rewrite <- Eq, Info in Content.
  apply header_prefix. apply Content with (globals := globals); [exact Loaded|].
  exact (proj2 (proj2 (proj2 (Genv.init_mem_characterization _ _ Info Loaded))) eq_refl).
Qed.

Lemma header_images m head eb global : global <> head -> global <> eb -> header_readable m global ->
  Forall vector_ok [header_vector global Tsh] /\
  payload_images m head eb (map vector_payload [header_vector global Tsh]).
Proof.
  intros Head Err Read. split.
  - constructor; [|constructor]. unfold vector_ok, header_vector.
    cbn [vector_payload vector_offset payload_address payload_share payload_bytes].
    split; [exact I|]. split; [exact readable_share_top|].
    split; [change (0 < 40)%nat; lia|change (40 <= Ptrofs.max_unsigned); rep_lia].
  - intros p [<-|[]]. exists global,Ptrofs.zero. refine (conj eq_refl (conj Head (conj Err (conj _ Read)))).
    change (40 <= Ptrofs.max_unsigned). rep_lia.
Qed.
