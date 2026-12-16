From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight.
From SemFlow Require ConfigWords ConfigNumber ConfigId ConfigOwned Input Protocol DecimalPrefix.
Import ConfigOwned.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Record TaskEntry := entry { slot : TaskFields; key : list byte }.
#[local] Instance fields_default : Inhabitant TaskFields :=
  task_fields (id_allocation 1%positive 1) Vundef Vundef Vundef.
#[local] Instance entry_default : Inhabitant TaskEntry := entry default [].
Definition entry_location x := id_storage (slot x).
Definition known_allocations xs := map entry_location xs.
Definition entry_text x := cstring Tsh (key x) (id_pointer (entry_location x)).
Definition entry_extent x := id_size (entry_location x) = Zlength (key x) + 1.
Definition task_texts xs := fold_right_sepcon (map entry_text xs).
Definition table_used xs cfg := task_array Tsh (map slot xs) cfg.
Definition table_unused (xs : list TaskEntry) cfg := array_at_ Tsh t_config tasks_path (Zlength xs) 100 cfg.
Definition task_table xs cfg :=
  (task_count Tsh (Zlength xs) cfg * (table_used xs cfg * table_unused xs cfg))%logic.

Record Word := word { address : val; chars : list ascii }.
Definition word_bytes w := ConfigNumber.token_bytes (chars w).
Definition word_at sh w := cstring sh (word_bytes w) (address w).
Definition task_fields_at sh p keyword id typ producer value :=
  data_at sh (tarray (tptr tuchar) 5)
    [address keyword; address id; address typ; address producer; address value] p.

Definition vord n := Vint (Int.repr n).
Definition group_counts pa pb ca cb cfg :=
  field_at Tsh t_config [StructField _group_count] (map vord [pa; pb; ca; cb]) cfg.
Definition lane_index lane := match lane with Protocol.A => 0 | Protocol.B => 1 end.
Definition producer_count (pa pb : Z) lane := match lane with Protocol.A => pa | Protocol.B => pb end.
Definition producer_base pa lane := match lane with Protocol.A => 0 | Protocol.B => pa end.
Definition lane_token lane := ConfigWords.bytes (Input.type_name lane).
Definition canonical_bytes w := ConfigNumber.token_bytes (ConfigId.canonical (chars w)).
Definition positive w := exists id, Input.integer (string_of_list_ascii (chars w)) id /\ 0 < id.
Definition bounded w lo hi n := Input.bounded (string_of_list_ascii (chars w)) lo hi n.

Definition candidate pa pb (tasks : list TaskEntry) id typ p v lane ordinal value :=
  Zlength tasks < 100 /\ word_bytes typ = lane_token lane /\
  bounded p 1 (producer_count pa pb lane) ordinal /\ bounded v (-1000) 1000 value /\
  positive id /\ ~ In (canonical_bytes id) (map key tasks).

Inductive Rejection := TooMany | BadType | BadNumbers | BadId | Duplicate.
Inductive Reply := Reject (why : Rejection) | NoMemory | Added (task : TaskEntry).
Definition rejection_literal why := match why with
  | TooMany => ___stringlit_3 | BadType => ___stringlit_6 | BadNumbers => ___stringlit_7
  | BadId => ___stringlit_8 | Duplicate => ___stringlit_9 end.
Definition reply_pointer gv reply := match reply with
  | Reject why => gv (rejection_literal why) | NoMemory => gv ___stringlit_10 | Added _ => nullval end.
Definition reply_tasks tasks reply := match reply with Added t => tasks ++ [t] | _ => tasks end.
Definition reply_ok pa pb tasks id typ p v reply :=
  let good := candidate pa pb tasks id typ p v in
  match reply with
  | Reject _ => ~ (exists lane n value, good lane n value)
  | NoMemory => exists lane n value, good lane n value
  | Added t => exists lane n value, good lane n value /\ entry_extent t /\ key t = canonical_bytes id /\
      task_type (slot t) = vord (lane_index lane) /\ task_value (slot t) = vord value /\
      task_producer (slot t) = size_word (producer_base pa lane + n - 1)
  end.

Definition literal_text (gv : globals) symbol literal := cstring Ers (ConfigWords.bytes literal) (gv symbol).
Definition type_literals gv :=
  (cstring Ers (lane_token Protocol.A) (gv ___stringlit_4) *
   cstring Ers (lane_token Protocol.B) (gv ___stringlit_5))%logic.
Definition task_diagnostics gv :=
  fold_right_sepcon
    [literal_text gv ___stringlit_3 "too many tasks"%string;
     literal_text gv ___stringlit_6 "invalid task type"%string;
     literal_text gv ___stringlit_7 "invalid producer or value"%string;
     literal_text gv ___stringlit_8 "task ID must be a positive decimal integer"%string;
     literal_text gv ___stringlit_9 "duplicate task ID"%string;
     literal_text gv ___stringlit_10 "cannot allocate task ID"%string].

Definition duplicate_address r := match r with Some a => id_pointer a | None => nullval end.
Definition duplicate_allocations (ids : list IdAllocation) r := match r with Some a => ids ++ [a] | None => ids end.
Definition duplicate_content bytes r := match r with
  | Some a => cstring Tsh bytes (id_pointer a) | None => emp end.

Definition duplicate_result ids (bytes : list byte) r := match r with
  | Some a => id_size a = Zlength bytes + 1 /\ ~ In (id_block a) (map id_block ids)
  | None => True end.

Definition strdup_spec := DECLARE _strdup
  WITH sh : share, p : val, bytes : list byte, ep : val, old : int, ids : list IdAllocation
  PRE [ tptr tuchar ] PROP (readable_share sh) PARAMS (p)
    SEP (cstring sh bytes p; ConfigNumber.errno_at ep old; heap_ids ids)
  POST [ tptr tuchar ] EX r : option IdAllocation, EX e : int,
    PROP (duplicate_result ids bytes r)
    RETURN (duplicate_address r)
    SEP (cstring sh bytes p; ConfigNumber.errno_at ep e;
         heap_ids (duplicate_allocations ids r); duplicate_content bytes r).

Definition parse_task_spec := DECLARE _parse_task
  WITH cfg : val, fields : val, sh : share, gv : globals,
       pa : Z, pb : Z, ca : Z, cb : Z, tasks : list TaskEntry, other : list IdAllocation,
       keyword : Word, id : Word, typ : Word, p : Word, v : Word, ep : val, old : int
  PRE [ tptr t_config, tptr (tptr tuchar) ]
    PROP (1 <= pa <= 8; 1 <= pb <= 8; 1 <= ca <= 8; 1 <= cb <= 8;
          0 <= Zlength tasks <= 100; Forall entry_extent tasks; readable_share sh;
          DecimalPrefix.token_has_no_space (chars p); DecimalPrefix.token_has_no_space (chars v))
    PARAMS (cfg; fields) GLOBALS (gv)
    SEP (task_table tasks cfg; task_texts tasks; heap_ids (other ++ known_allocations tasks);
         group_counts pa pb ca cb cfg; task_fields_at sh fields keyword id typ p v;
         word_at sh keyword; word_at sh id; word_at sh typ; word_at sh p; word_at sh v;
         type_literals gv; ConfigId.id_literals gv; task_diagnostics gv;
         ConfigNumber.errno_at ep old)
  POST [ tptr tuchar ] EX reply : Reply, EX err : int,
    PROP (reply_ok pa pb tasks id typ p v reply) RETURN (reply_pointer gv reply)
    SEP (task_table (reply_tasks tasks reply) cfg; task_texts (reply_tasks tasks reply);
         heap_ids (other ++ known_allocations (reply_tasks tasks reply)); group_counts pa pb ca cb cfg;
         task_fields_at sh fields keyword id typ p v;
         word_at sh keyword; word_at sh id; word_at sh typ; word_at sh p; word_at sh v;
         type_literals gv; ConfigId.id_literals gv; task_diagnostics gv;
         ConfigNumber.errno_at ep err).

Definition Gprog : funspecs := ltac:(with_library prog
  [ConfigWords.strcmp_spec; ConfigNumber.number_spec; ConfigId.normalize_spec; strdup_spec; parse_task_spec]).

Lemma lanes_distinct : lane_token Protocol.A <> lane_token Protocol.B.
Proof. vm_compute; discriminate. Qed.
Lemma token_lane_unique l r : lane_token l = lane_token r -> l = r.
Proof. destruct l, r; auto; intro H; exfalso; apply lanes_distinct; congruence. Qed.

Lemma task_texts_app xs ys : task_texts (xs ++ ys) = (task_texts xs * task_texts ys)%logic.
Proof. unfold task_texts. now rewrite map_app, fold_right_sepcon_app. Qed.

Lemma entry_at_index xs i : 0 <= i < Zlength xs ->
  task_texts xs =
  (task_texts (sublist 0 i xs) *
   (entry_text (Znth i xs) * task_texts (sublist (i + 1) (Zlength xs) xs)))%logic.
Proof.
  intro Range.
  assert (Split : xs = sublist 0 i xs ++ Znth i xs :: sublist (i + 1) (Zlength xs) xs).
  { change (xs = sublist 0 i xs ++ ([Znth i xs] ++ sublist (i + 1) (Zlength xs) xs)).
    rewrite <- (sublist_len_1 i xs) by lia.
    rewrite <- (sublist_split i (i + 1) (Zlength xs)) by lia.
    rewrite <- (sublist_split 0 i (Zlength xs)) by lia. now rewrite sublist_same. }
  rewrite Split at 1. rewrite task_texts_app. cbn [task_texts map fold_right_sepcon]. reflexivity.
Qed.

Lemma table_entry xs cfg i : 0 <= i < Zlength xs ->
  table_used xs cfg =
  (array_at Tsh t_config tasks_path 0 i (sublist 0 i (map task_repr (map slot xs))) cfg *
   data_at Tsh t_task (task_repr (slot (Znth i xs))) (task_addr cfg i) *
   array_at Tsh t_config tasks_path (i + 1) (Zlength xs)
     (sublist (i + 1) (Zlength xs) (map task_repr (map slot xs))) cfg)%logic.
Proof.
  intro Range. unfold table_used. rewrite (expose_task Tsh (map slot xs) cfg i) by (rewrite Zlength_map; lia).
  rewrite Zlength_map, Znth_map by lia. reflexivity.
Qed.

Lemma unused_first xs cfg : 0 <= Zlength xs < 100 ->
  table_unused xs cfg =
  (data_at_ Tsh t_task (task_addr cfg (Zlength xs)) *
   array_at_ Tsh t_config tasks_path (Zlength xs + 1) 100 cfg)%logic.
Proof.
  intro Room. unfold table_unused, array_at_.
  rewrite (split2_array_at _ _ _ _ (Zlength xs + 1)) by (try rewrite Zlength_Zrepeat; lia).
  rewrite !Zlength_Zrepeat by lia. rewrite !sublist_Zrepeat by lia.
  replace (Zlength xs + 1 - Zlength xs - 0) with 1 by lia.
  replace (100 - Zlength xs - (Zlength xs + 1 - Zlength xs)) with (100 - (Zlength xs + 1)) by lia.
  apply f_equal2; [|reflexivity].
  transitivity (field_at Tsh t_config (one_task (Zlength xs)) (default_val t_task) cfg).
  - apply (@array_at_len_1 ConfigWords.CompSpecs Tsh t_config tasks_path (Zlength xs)); apply JMeq_refl.
  - unfold task_addr, data_at_. rewrite field_at_data_at. reflexivity.
Qed.

Lemma used_append xs cfg x : 0 <= Zlength xs ->
  table_used (xs ++ [x]) cfg =
  (table_used xs cfg * data_at Tsh t_task (task_repr (slot x)) (task_addr cfg (Zlength xs)))%logic.
Proof.
  intro Len. unfold table_used, task_array. rewrite !map_app, !Zlength_map, Zlength_app, !Zlength_map.
  cbn [map]. rewrite Zlength_cons, Zlength_nil. change (1 + 0) with 1.
  rewrite (split2_array_at _ _ _ _ (Zlength xs)) by (try rewrite Zlength_app, !Zlength_map, Zlength_cons, Zlength_nil; lia).
  rewrite Z.sub_0_r. rewrite (sublist_app1 _ 0 (Zlength xs)) by (rewrite ?Zlength_map; lia).
  rewrite sublist_same by (rewrite ?Zlength_map; lia).
  rewrite (sublist_app2 (Zlength xs)) by (rewrite ?Zlength_map; lia).
  rewrite Zlength_app, !Zlength_map, Zlength_cons, Zlength_nil. change (Z.succ 0) with 1.
  replace (Zlength xs - Zlength xs) with 0 by lia.
  replace (Zlength xs + 1 - Zlength xs) with 1 by lia.
  change (sublist 0 1 [task_repr (slot x)]) with [task_repr (slot x)].
  apply f_equal2; [reflexivity |].
  transitivity (field_at Tsh t_config (one_task (Zlength xs)) (task_repr (slot x)) cfg).
  - apply (@array_at_len_1 ConfigWords.CompSpecs Tsh t_config tasks_path (Zlength xs)); apply JMeq_refl.
  - unfold task_addr. rewrite field_at_data_at. reflexivity.
Qed.

Theorem task_texts_can_be_freed xs : Forall entry_extent xs ->
  task_texts xs |-- owned (known_allocations xs).
Proof.
  induction 1 as [|x xs Extent Extents IH]; [apply derives_refl |].
  change (entry_text x * task_texts xs |-- allocation_at (entry_location x) * owned (known_allocations xs)).
  apply sepcon_derives; [|exact IH].
  unfold entry_extent in Extent. unfold entry_text, allocation_at, cstring.
  rewrite Extent. normalize.
  pose proof (Zlength_nonneg (key x)) as Len.
  pose proof (@data_at_memory_block ConfigWords.CompSpecs Tsh (tarray tschar (Zlength (key x) + 1))
                (map Vbyte (key x ++ [Byte.zero])) (id_pointer (entry_location x))) as Block.
  replace (sizeof (tarray tschar (Zlength (key x) + 1))) with (Zlength (key x) + 1) in Block
    by (simpl; lia).
  exact Block.
Qed.

Definition already_scanned xs id i := forall j, 0 <= j < i -> key (Znth j xs) <> id.

Lemma scanned_successor xs id i : already_scanned xs id i ->
  key (Znth i xs) <> id -> already_scanned xs id (i + 1).
Proof. intros Before Current j J. destruct (Z.eq_dec j i) as [-> | Different]; auto. apply Before; lia. Qed.

Lemma scanned_all xs id : already_scanned xs id (Zlength xs) -> ~ In id (map key xs).
Proof.
  intros Checked Found. apply in_map_iff in Found as (x & Equal & Member).
  apply In_Znth in Member as (i & Range & At). apply (Checked i Range). congruence.
Qed.

Ltac impossible_guard :=
  match goal with
  | Guard : typed_true tint _ |- _ =>
      change (typed_true tint (Val.of_bool false)) in Guard;
      apply ConfigNumber.guard_true in Guard; discriminate
  | Guard : typed_false tint _ |- _ =>
      change (typed_false tint (Val.of_bool true)) in Guard;
      apply ConfigNumber.guard_false in Guard; discriminate
  end.

Theorem body_parse_task : semax_body ConfigWords.Vprog Gprog f_parse_task parse_task_spec.
Proof.
  start_function. unfold task_table, task_count. repeat progress flatten_sepcon_in_SEP.
  forward.
  forward_if.
  - assert (Full : Zlength tasks = 100).
    { unfold Int64.eq in H7. rewrite !Int64.unsigned_repr in H7 by rep_lia.
      destruct (zeq (Zlength tasks) 100); congruence. }
    assert (Rejected : reply_ok pa pb tasks id typ p v (Reject TooMany)).
    { cbn [reply_ok]. intros (lane & n & value & Less & _). lia. }
    forward. Exists (Reject TooMany) old. cbn [reply_tasks reply_pointer rejection_literal].
    unfold task_table, task_count. entailer!.
  - assert (Room : Zlength tasks < 100).
    { assert (Zlength tasks <> 100) by (intro Hlen; apply H7; now rewrite Hlen). lia. }
    unfold task_fields_at, word_at, type_literals.
    repeat progress flatten_sepcon_in_SEP.
    forward. forward_call (sh, Ers, address typ, gv ___stringlit_4, word_bytes typ, lane_token Protocol.A).
    Intros is_a.
    set (Typed := (EX lane : Protocol.Kind, PROP (word_bytes typ = lane_token lane)
      LOCAL (temp _type (vord (lane_index lane)); temp _config cfg; temp _fields fields;
             lvar _producer tint v_producer; lvar _value tint v_value; gvars gv)
      SEP (task_table tasks cfg; task_texts tasks; heap_ids (other ++ known_allocations tasks);
           group_counts pa pb ca cb cfg; task_fields_at sh fields keyword id typ p v;
           word_at sh keyword; word_at sh id; word_at sh typ; word_at sh p; word_at sh v;
           type_literals gv; ConfigId.id_literals gv; task_diagnostics gv;
           ConfigNumber.errno_at ep old; data_at_ Tsh tint v_producer; data_at_ Tsh tint v_value))%assert).
    forward_if Typed.
    + assert (IsA : word_bytes typ = lane_token Protocol.A) by intuition.
      forward. unfold Typed. Exists Protocol.A.
      unfold task_table, task_count, task_fields_at, word_at, type_literals. entailer!.
    + assert (NotA : word_bytes typ <> lane_token Protocol.A) by intuition.
      forward. forward_call (sh, Ers, address typ, gv ___stringlit_5, word_bytes typ, lane_token Protocol.B).
      Intros is_b.
      forward_if Typed.
      * assert (IsB : word_bytes typ = lane_token Protocol.B) by intuition.
        forward. unfold Typed. Exists Protocol.B.
        unfold task_table, task_count, task_fields_at, word_at, type_literals. entailer!.
      * assert (NotB : word_bytes typ <> lane_token Protocol.B) by intuition.
        assert (Rejected : reply_ok pa pb tasks id typ p v (Reject BadType)).
        { cbn [reply_ok]. intros (lane & n & value & _ & LaneWord & _).
          destruct lane; contradiction. }
        forward. Exists (Reject BadType) old.
        cbn [reply_tasks reply_pointer rejection_literal].
        unfold task_table, task_count, task_fields_at, word_at, type_literals. entailer!.
    + unfold Typed. Intros lane.
      unfold task_table, task_count, task_fields_at, word_at, group_counts.
      repeat progress flatten_sepcon_in_SEP.
      assert (LaneRange : 0 <= lane_index lane <= 1) by (destruct lane; cbn [lane_index]; lia).
      assert (GroupRange : 1 <= producer_count pa pb lane <= 8) by (destruct lane; assumption).
      assert (GroupAtLane : Znth (lane_index lane) [pa; pb; ca; cb] =
                            producer_count pa pb lane) by (destruct lane; reflexivity).
      forward. forward. rewrite GroupAtLane. unfold word_bytes.
      forward_call (address p, v_producer, Vundef, 1, producer_count pa pb lane, sh, chars p, ep, old).
      { unfold ConfigNumber.int_range. rep_lia. }
      Intros parsed. destruct parsed as [number_result err1]. Intros. cbn [fst snd] in *.
      forward_if.
      * destruct number_result as [n |]; [impossible_guard |].
        assert (Rejected : reply_ok pa pb tasks id typ p v (Reject BadNumbers)).
        { cbn [reply_ok]. intros (other_lane & n & value & _ & LaneWord & Ordinal & _).
          assert (other_lane = lane) by (apply token_lane_unique; congruence).
          subst other_lane.
          match goal with Bad : ConfigNumber.number_outcome _ _ _ None |- _ => exact (Bad n Ordinal) end. }
        forward. Exists (Reject BadNumbers) err1. cbn [reply_tasks reply_pointer rejection_literal].
        unfold task_table, task_count, task_fields_at, word_at, word_bytes, group_counts. entailer!.
      * destruct number_result as [ordinal |]; [|impossible_guard].
        forward. forward_call (address v, v_value, Vundef, -1000, 1000, sh, chars v, ep, err1).
        { unfold ConfigNumber.int_range. rep_lia. }
        Intros parsed. destruct parsed as [value_result err2]. Intros. cbn [fst snd] in *.
        forward_if.
        -- destruct value_result as [n |]; [impossible_guard |].
           assert (Rejected : reply_ok pa pb tasks id typ p v (Reject BadNumbers)).
           { cbn [reply_ok]. intros (other_lane & n & value & _ & _ & _ & ValidValue & _).
             match goal with Bad : ConfigNumber.number_outcome _ _ _ None |- _ => exact (Bad value ValidValue) end. }
           forward. Exists (Reject BadNumbers) err2. cbn [reply_tasks reply_pointer rejection_literal].
           unfold task_table, task_count, task_fields_at, word_at, word_bytes, group_counts. entailer!.
        -- destruct value_result as [value |]; [|impossible_guard].
           forward.
           forward_call (sh, address id, chars id, gv).
           forward.
           set (token := chars id) in *.
           set (idp := address id) in *.
           change (cstring sh (ConfigNumber.token_bytes token) idp) with (ConfigId.text_at sh token idp).
           assert_PROP (field_compatible (ConfigId.text_type token) [] idp) as TokenFit
             by (sep_apply (ConfigId.text_fit sh token idp); entailer!).
           assert_PROP (~ In Byte.zero (ConfigNumber.token_bytes token)) as NoNul
             by (unfold ConfigId.text_at, cstring; entailer!).
           assert (PosTest : ConfigId.accepted (ConfigId.canonical token) = true <-> positive id)
             by apply ConfigId.canonical_accepts_exactly_positive_decimal.
           unfold ConfigId.answer.
           destruct (ConfigId.accepted (ConfigId.canonical token)) eqn:Checked.
           2: { assert (Rejected : reply_ok pa pb tasks id typ p v (Reject BadId)).
                { cbn [reply_ok]. intros (l & n & value' & _ & _ & _ & _ & Valid & _).
                  now apply PosTest in Valid. }
                forward_if; try impossible_guard.
                forward. Exists (Reject BadId) err2. cbn [reply_tasks reply_pointer rejection_literal].
                unfold task_table, task_count, task_fields_at, word_at, word_bytes, group_counts, ConfigId.text_at.
                entailer!; apply VST.msl.seplog.derives_refl.
                contradiction. }
           assert (Positive : positive id) by (apply PosTest; reflexivity).
           pose proof (ConfigId.text_split_at sh token idp (ConfigId.prefix_length token)
               (ConfigId.prefix_length_le token) TokenFit NoNul) as Split.
           rewrite ConfigId.id_cut in Split.
           set (cid := offset_val (Z.of_nat (ConfigId.prefix_length token)) idp) in *.
           rewrite Split. unfold ConfigId.text_at at 1. repeat progress flatten_sepcon_in_SEP.
           assert_PROP (isptr cid) as CanonPtr by entailer!.
           forward_if; try solve [destruct cid; contradiction || discriminate].
           { entailer!.
             assert (denote_tc_test_eq cid (Vlong (Int64.repr 0)) =
                      (!! (Int64.repr 0 = Int64.zero) && weak_valid_pointer cid)%logic) as ->
               by (destruct cid; try contradiction; reflexivity).
             apply andp_right; [apply prop_right; reflexivity |].
             apply valid_pointer_weak'.
             eapply derives_trans with (Q := (cstring sh (ConfigNumber.token_bytes (ConfigId.canonical token)) cid * TT)%logic).
             - cancel.
             - apply sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity; assumption. }
           set (bytes := ConfigNumber.token_bytes (ConfigId.canonical token)) in *.
           set (Prefix := ConfigId.raw_prefix sh (firstn (ConfigId.prefix_length token) token) idp) in *.
           set (Rest := [Prefix; cstring sh bytes cid; ConfigId.id_literals gv;
             cstring sh (ConfigNumber.token_bytes (chars v)) (address v);
             data_at Tsh tint (vord value) v_value; ConfigNumber.errno_at ep err2;
             cstring sh (ConfigNumber.token_bytes (chars p)) (address p);
             data_at Tsh tint (vord ordinal) v_producer; task_count Tsh (Zlength tasks) cfg;
             table_used tasks cfg; table_unused tasks cfg; task_texts tasks;
             heap_ids (other ++ known_allocations tasks); group_counts pa pb ca cb cfg;
             task_fields_at sh fields keyword id typ p v;
             cstring sh (ConfigNumber.token_bytes (chars keyword)) (address keyword);
             cstring sh (ConfigNumber.token_bytes (chars typ)) (address typ);
             type_literals gv; task_diagnostics gv]).
           set (Scan := fun i => (PROP (0 <= i <= Zlength tasks; already_scanned tasks bytes i)
             LOCAL (temp _i (size_word i); temp _id cid; temp _type (vord (lane_index lane));
                    temp _config cfg; lvar _producer tint v_producer; lvar _value tint v_value; gvars gv)
             (SEPx Rest))%assert).
           forward.
           forward_loop (EX i : Z, Scan i)
             break: (PROP (~ In bytes (map key tasks))
               LOCAL (temp _id cid; temp _type (vord (lane_index lane)); temp _config cfg;
                      lvar _producer tint v_producer; lvar _value tint v_value; gvars gv)
               (SEPx Rest)).
           ++ unfold Scan, Rest. Exists 0. unfold task_count, group_counts, task_fields_at.
              entailer!. unfold already_scanned; lia.
           ++ unfold Scan. Intros i. unfold Rest, task_count. forward.
              forward_if.
              ** assert (Range : 0 <= i < Zlength tasks) by (unfold size_word in *; rep_lia).
                 set (current := Znth i tasks) in *.
                 pose proof (table_entry tasks cfg i Range) as Cell. fold current in Cell.
                 rewrite Cell. repeat progress flatten_sepcon_in_SEP.
                 assert_PROP (field_compatible t_config (one_task i) cfg) as Fit.
                 { replace (data_at Tsh t_task (task_repr (slot current)) (task_addr cfg i))
                     with (field_at Tsh t_config (one_task i) (task_repr (slot current)) cfg)
                     by (rewrite field_at_data_at; reflexivity).
                   entailer!. }
                 pose proof (proj1 Fit) as IsCfg.
                 destruct cfg as [| | | | |cfg_block cfg_offset]; try contradiction.
                 set (cfg := Vptr cfg_block cfg_offset) in *.
                 pose proof (task_addr_eval cfg i ltac:(lia) Fit) as Address.
                 unfold_data_at (data_at Tsh t_task (task_repr (slot current)) (task_addr cfg i)).
                 repeat progress flatten_sepcon_in_SEP.
                 assert_PROP (field_compatible t_task [StructField _id] (task_addr cfg i)) as IdFit by entailer!.
                 set (id_addr := field_address t_task [StructField _id] (task_addr cfg i)).
                 repeat rewrite <- seq_assoc. forward0.
                 { ensure_normal_ret_assert. hoist_later_in_pre.
                   unfold Post.

                   eapply semax_PTree_field_load_with_hint with
                        (t_root := t_task) (p := task_addr cfg i)
                        (gfs := [StructField _id]) (p_from_e := id_addr)
                        (v_val := id_pointer (entry_location current)); try reflexivity.
                   - change (Some (eval_field t_task _id
                       (force_val (sem_binary_operation' Oadd (tarray t_task 100) tulong
                         (eval_field t_config _tasks cfg) (size_word i)))) = Some id_addr).
                     unfold id_addr. rewrite Address, field_compatible_field_address by exact IdFit. reflexivity.
                   - search_field_at_in_SEP.
                   - apply readable_share_top.
                   - apply JMeq_refl.
                   - entailer!.
                   - unfold cfg. entailer!. }
                 try unfold Post.
                 match goal with |- context [remove_localdef_temp ?id ?q] =>
                   replace (remove_localdef_temp id q) with q by reflexivity end.
                 pose proof (entry_at_index tasks i Range) as Entries. fold current in Entries.
                 rewrite Entries. unfold entry_text at 1. repeat progress flatten_sepcon_in_SEP.
                 forward_call (Tsh, sh, id_pointer (entry_location current), cid, key current, bytes).
                 Intros equal.
                 forward_if.
                 { assert (Found : key current = bytes) by intuition.
                   assert (Rejected : reply_ok pa pb tasks id typ p v (Reject Duplicate)).
                   { cbn [reply_ok]. intros (l & n & value' & _ & _ & _ & _ & _ & Fresh).
                     apply Fresh. change (In bytes (map key tasks)).
                     rewrite <- Found. apply in_map. subst current. now apply Znth_In. }
                   forward. Exists (Reject Duplicate) err2. cbn [reply_tasks reply_pointer rejection_literal].
                   unfold task_table, task_count, word_at, word_bytes, Prefix, ConfigId.text_at in *.
                   fold token idp. rewrite Cell, Entries, Split. unfold entry_text, ConfigId.text_at.
                   unfold_data_at (data_at Tsh t_task (task_repr (slot current)) (task_addr cfg i)).
                   entailer!; try apply VST.msl.seplog.derives_refl. }
                 assert (Different : key current <> bytes) by intuition.
                 assert (Next : already_scanned tasks bytes (i + 1)).
                 { apply scanned_successor; assumption. }
                 forward.
                 unfold Scan, Rest, task_count. Exists (i + 1).
                 rewrite Cell, Entries. unfold entry_text.
                 unfold_data_at (data_at Tsh t_task (task_repr (slot current)) (task_addr cfg i)).
                 unfold size_word. rewrite add64_repr. entailer!.
              ** assert (AtEnd : i = Zlength tasks) by (unfold size_word in *; rep_lia).
                 assert (~ In bytes (map key tasks)) by (apply scanned_all; now rewrite <- AtEnd).
                 forward. unfold Rest, task_count. entailer!.
           ++ unfold Rest. Intros.
              assert (CanAdd : candidate pa pb tasks id typ p v lane ordinal value).
              { unfold candidate. refine (conj Room (conj H9 (conj H10 (conj H12 (conj Positive _))))).
                exact H15. }
              forward_call (sh, cid, bytes, ep, err2, other ++ known_allocations tasks).
              Intros ret. destruct ret as [allocation err]. cbn [fst snd] in *.
              destruct allocation as [a |].
              ** cbn [duplicate_result duplicate_address duplicate_content duplicate_allocations] in *.
                 forward_if.
                 { entailer!.
                   change (denote_tc_test_eq (id_pointer a) (Vlong (Int64.repr 0))) with
                     ((!! (Int64.repr 0 = Int64.zero) && weak_valid_pointer (id_pointer a))%logic).
                   apply andp_right; [apply prop_right; reflexivity |].
                   apply valid_pointer_weak'.
                   eapply derives_trans with (Q := (cstring Tsh bytes (id_pointer a) * TT)%logic).
                   - cancel.
                   - apply sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity.
                     apply readable_share_top. }
                 { congruence. }
                 forward_if (temp _t'8 (vord (producer_base pa lane))).
                 { assert (lane = Protocol.A) by (destruct lane; cbn [lane_index] in H18; auto; lia).
                   subst lane. forward. entailer!. }
                 { assert (lane = Protocol.B) by (destruct lane; cbn [lane_index] in H18; auto; lia).
                   subst lane. unfold group_counts. forward. forward. unfold group_counts. entailer!. }
                 forward. unfold task_count. forward.
                 rewrite (unused_first tasks cfg ltac:(lia)). repeat progress flatten_sepcon_in_SEP.
                 assert_PROP (field_compatible t_config (one_task (Zlength tasks)) cfg) as Fit.
                 { replace (data_at_ Tsh t_task (task_addr cfg (Zlength tasks)))
                     with (field_at_ Tsh t_config (one_task (Zlength tasks)) cfg)
                     by (unfold task_addr, data_at_, field_at_; rewrite field_at_data_at; reflexivity).
                   entailer!. }
                 pose proof (task_addr_eval cfg (Zlength tasks) ltac:(lia) Fit) as Address.
                 forward.
                 lazymatch goal with
                 | |- semax _ (PROPx _ (LOCALx (temp _task ?p :: _) _)) _ _ =>
                     replace p with (task_addr cfg (Zlength tasks)) by (symmetry; exact Address)
                 end.
                 forward. forward. forward. forward. forward. forward.
                 pose proof (proj2 H10) as OrdinalBounds.
                 assert (BaseBounds : 0 <= producer_base pa lane <= 8)
                   by (destruct lane; cbn [producer_base]; lia).
                 rewrite (Int.unsigned_repr (producer_base pa lane)), (Int.signed_repr ordinal) by rep_lia.
                 change (Int.signed (Int.repr 1)) with 1. rewrite add64_repr, sub64_repr.
                 forward. forward. forward.
                 set (added := entry (task_fields a (vord (lane_index lane)) (vord value)
                   (size_word (producer_base pa lane + ordinal - 1))) bytes).
                 Exists (Added added) err. cbn [reply_tasks reply_pointer].
                 unfold task_table, table_unused, task_count. rewrite used_append by lia.
                 rewrite task_texts_app. unfold known_allocations. rewrite map_app. cbn [map]. rewrite app_assoc.
                 rewrite !Zlength_app, Zlength_cons, Zlength_nil. change (1 + 0) with 1.
                 unfold word_at, word_bytes. fold token idp.
                 change (cstring sh (ConfigNumber.token_bytes token) idp) with (ConfigId.text_at sh token idp).
                 rewrite Split. unfold ConfigId.text_at. fold bytes.
                 change (task_texts [added]) with (entry_text added * emp)%logic.
                 unfold entry_text, entry_location. cbn [added slot key id_storage]. rewrite sepcon_emp.
                 entailer!. exists lane, ordinal, value. split; [exact CanAdd |].
                 split; [exact (proj1 H16) | repeat split; reflexivity].
              ** cbn [duplicate_result duplicate_address duplicate_content duplicate_allocations] in *.
                 forward_if; try congruence.
                 forward. Exists NoMemory err. cbn [reply_tasks reply_pointer].
                 unfold task_table, task_count, word_at, word_bytes. fold token idp.
                 change (cstring sh (ConfigNumber.token_bytes token) idp) with (ConfigId.text_at sh token idp).
                 rewrite Split. unfold ConfigId.text_at. fold bytes.
                 entailer!. exists lane, ordinal, value. exact CanAdd.
  Unshelve. all: make_cs_preserve ConfigNumber.CompSpecs ConfigWords.CompSpecs.
Qed.
