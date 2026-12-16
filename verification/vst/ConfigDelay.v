From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigActors.
From SemFlow Require ConfigTask ConfigWords ConfigNumber DecimalPrefix Input.
Import ConfigTask (Word, address, chars, word_at, word_bytes, vord, bounded).

#[local] Existing Instance ConfigWords.CompSpecs.

Definition delay_fields_at sh p keyword target start work :=
  data_at sh (tarray (tptr tuchar) 4) [address keyword; address target; address start; address work] p.

Definition delay_candidate actors target start work i u v :=
  0 <= i < Zlength actors /\ word_bytes target = actor_name_bytes (Znth i actors) /\
  bounded start 0 3000 u /\ bounded work 0 3000 v.
Definition scanned_names actors target i := forall j, 0 <= j < i ->
  actor_name_bytes (Znth j actors) <> word_bytes target.
Definition delay_ok actors target start work reply := match reply with
  | Some (i, u, v) => delay_candidate actors target start work i u v /\ scanned_names actors target i
  | None => ~ exists i u v, delay_candidate actors target start work i u v
  end.
Definition delay_actors (actors : list ActorCell) (reply : option (Z * Z * Z)) := match reply with
  | Some (i, u, v) => upd_Znth i actors (update_delay (Znth i actors) u v)
  | None => actors
  end.
Definition delay_return (reply : option (Z * Z * Z)) := Val.of_bool (if reply then true else false).

Definition parse_delay_spec := DECLARE _parse_delay
  WITH cfg : val, fields : val, sh : share, actors : list ActorCell,
       keyword : Word, target : Word, start : Word, work : Word, ep : val, old : int
  PRE [ tptr t_config, tptr (tptr tuchar) ]
    PROP (0 <= Zlength actors <= 32; Forall valid_actor actors; readable_share sh;
          DecimalPrefix.token_has_no_space (chars start); DecimalPrefix.token_has_no_space (chars work))
    PARAMS (cfg; fields)
    SEP (actor_table actors cfg; delay_fields_at sh fields keyword target start work;
         word_at sh keyword; word_at sh target; word_at sh start; word_at sh work; ConfigNumber.errno_at ep old)
  POST [ tbool ] EX reply : option (Z * Z * Z), EX er : int,
    PROP (delay_ok actors target start work reply) RETURN (delay_return reply)
    SEP (actor_table (delay_actors actors reply) cfg; delay_fields_at sh fields keyword target start work;
         word_at sh keyword; word_at sh target; word_at sh start; word_at sh work; ConfigNumber.errno_at ep er).

Definition Gprog : funspecs := ltac:(with_library prog [ConfigWords.strcmp_spec; ConfigNumber.number_spec; parse_delay_spec]).

Definition after_start work (sr wr : option Z) := match sr with
  | Some _ => ConfigNumber.number_outcome (chars work) 0 3000 wr
  | None => wr = None
  end.
Definition bad_numbers (sr wr : option Z) := Val.of_bool
  (match sr, wr with Some _, Some _ => false | _, _ => true end).
Definition scratch_value r := match r with Some n => vord n | None => Vundef end.

Theorem body_parse_delay : semax_body ConfigWords.Vprog Gprog f_parse_delay parse_delay_spec.
Proof.
  start_function. unfold delay_fields_at, word_at, word_bytes.
  forward.
  forward_call (address start, v_start, Vundef, 0, 3000, sh, chars start, ep, old).
  { unfold ConfigNumber.int_range. rep_lia. }
  Intros ret. destruct ret as [sr er]. Intros. cbn [fst snd] in *.
  set (NumberPost := EX sr : option Z, EX wr : option Z, EX err : int,
    PROP (ConfigNumber.number_outcome (chars start) 0 3000 sr; after_start work sr wr)
    LOCAL (temp _t'2 (bad_numbers sr wr); temp _config cfg; temp _fields fields;
           lvar _start tint v_start; lvar _work tint v_work)
    SEP (actor_table actors cfg; delay_fields_at sh fields keyword target start work;
         word_at sh keyword; word_at sh target; word_at sh start; word_at sh work; ConfigNumber.errno_at ep err;
         data_at Tsh tint (scratch_value sr) v_start; data_at Tsh tint (scratch_value wr) v_work)).
  forward_if NumberPost.
  - destruct sr as [u|]; try ConfigTask.impossible_guard.
    forward. unfold NumberPost. Exists (@None Z) (@None Z) er.
    unfold after_start, bad_numbers, scratch_value, delay_fields_at, word_at, word_bytes.
    entailer!.
  - destruct sr as [u|]; try ConfigTask.impossible_guard.
    forward.
    forward_call (address work, v_work, Vundef, 0, 3000, sh, chars work, ep, er).
    { unfold ConfigNumber.int_range. rep_lia. }
    Intros ret. destruct ret as [wr err]. Intros. cbn [fst snd] in *.
    destruct wr as [v|]; forward; unfold NumberPost.
    + Exists (Some u) (Some v) err.
      unfold after_start, bad_numbers, scratch_value, delay_fields_at, word_at, word_bytes. entailer!.
    + Exists (Some u) (@None Z) err.
      unfold after_start, bad_numbers, scratch_value, delay_fields_at, word_at, word_bytes. entailer!.
  - unfold NumberPost. Intros r_start r_work err.
    destruct r_start as [u|], r_work as [v|]; cbn [bad_numbers after_start scratch_value] in *.
    all: try solve [congruence].
    all: forward_if; try solve [congruence | rep_lia | ConfigTask.impossible_guard |
      match goal with Eq : Int.one = Int.zero |- _ =>
        apply (f_equal Int.unsigned) in Eq; discriminate
      end].
    all: try solve [
      assert (Bad : delay_ok actors target start work None) by
        (cbn [delay_ok]; intros (i & u' & v' & _ & _ & U & V);
         match goal with
         | N : ConfigNumber.number_outcome _ _ _ None |- _ => first [exact (N u' U) | exact (N v' V)]
         end);
      forward; Exists (@None (Z * Z * Z)) err; cbn [delay_return delay_actors]; entailer!].
    set (Resources := [actor_table actors cfg; delay_fields_at sh fields keyword target start work;
      word_at sh keyword; word_at sh target; word_at sh start; word_at sh work;
      ConfigNumber.errno_at ep err; data_at Tsh tint (vord u) v_start; data_at Tsh tint (vord v) v_work]).
    set (Scan := fun i => (PROP (0 <= i <= Zlength actors; scanned_names actors target i)
      LOCAL (temp _i (size_word i); temp _config cfg; temp _fields fields;
             lvar _start tint v_start; lvar _work tint v_work) (SEPx Resources))%assert).
    forward.
    forward_loop (EX i : Z, Scan i)
      break: (PROP (scanned_names actors target (Zlength actors))
        LOCAL (lvar _start tint v_start; lvar _work tint v_work) (SEPx Resources)).
    + unfold Scan, Resources. Exists 0. entailer!. unfold scanned_names; lia.
    + unfold Scan. Intros i. unfold Resources, actor_table, actor_count.
      repeat progress flatten_sepcon_in_SEP. forward. forward_if.
      * assert (Range : 0 <= i < Zlength actors) by (unfold size_word in *; rep_lia).
        pose proof (expose_actor actors cfg i Range) as Cell.
        set (current := Znth i actors) in *. rewrite Cell. repeat progress flatten_sepcon_in_SEP.
        assert_PROP (field_compatible t_config (one_actor i) cfg) as Fit.
        { replace (data_at Tsh t_actor (actor_rep current) (actor_address cfg i))
             with (field_at Tsh t_config (one_actor i) (actor_rep current) cfg)
             by (unfold actor_address; rewrite field_at_data_at; reflexivity).
          entailer!. }
        pose proof (actor_address_eval cfg i ltac:(lia) Fit) as Address.
        forward.
        lazymatch goal with
        | |- semax _ (PROPx _ (LOCALx (temp _actor ?p :: _) _)) _ _ =>
            replace p with (actor_address cfg i) by (symmetry; exact Address)
        end.
        set (ap := actor_address cfg i) in *.
        assert (Valid : valid_actor current).
        { subst current. now apply Forall_Znth. }
        unfold_data_at (data_at Tsh t_actor (actor_rep current) ap).
        repeat progress flatten_sepcon_in_SEP.
        assert_PROP (field_compatible t_actor name_path ap) as NameFit by entailer!.
        pose proof (actor_name_as_cstring current ap Valid) as AsCString.
        unfold name_path in AsCString.
        cbn [actor_rep fst snd]. rewrite AsCString.
        unfold delay_fields_at, word_at, word_bytes.
        forward.
        forward_call (Tsh, sh, name_pointer ap, address target, actor_name_bytes current,
          ConfigNumber.token_bytes (chars target)).
        { lazymatch goal with
          | |- context [eval_field ?t _name ap] =>
              replace (eval_field t _name ap) with (name_pointer ap)
                by (symmetry; exact (eval_actor_name ap NameFit))
          end.
          entailer!. }
        Intros comparison. forward_if.
        -- assert (Same : actor_name_bytes current = ConfigNumber.token_bytes (chars target)) by intuition.
           assert (Accepted : delay_ok actors target start work (Some (i, u, v))).
           { split; [|exact H8]. unfold delay_candidate, word_bytes. fold current.
             refine (conj Range (conj (eq_sym Same) (conj H4 H5))). }
           rewrite <- AsCString.
           forward. forward. forward. forward. forward.
           Exists (Some (i, u, v)) err. cbn [delay_return delay_actors].
           unfold actor_table, actor_count. rewrite Zlength_upd_Znth by lia.
           rewrite replace_actor_cell by lia. fold current.
           unfold_data_at (data_at Tsh t_actor (actor_rep (update_delay current u v)) (actor_address cfg i)).
           cbn [actor_rep update_delay actor_key actor_delay Input.startup_ms Input.work_ms fst snd].
           unfold delay_fields_at, word_at, word_bytes. entailer!.
        -- assert (Different : actor_name_bytes current <> word_bytes target) by (unfold word_bytes; intuition).
           assert (Next : scanned_names actors target (i + 1)).
           { intros j J. destruct (Z.eq_dec j i) as [-> | Other]; [exact Different |]. apply H8; lia. }
           forward. unfold Scan, Resources, actor_table, actor_count.
           Exists (i + 1). rewrite Cell.
           unfold_data_at (data_at Tsh t_actor (actor_rep current) ap).
           cbn [actor_rep fst snd]. rewrite AsCString.
           unfold delay_fields_at, word_at, word_bytes.
           unfold size_word. rewrite add64_repr. entailer!.
      * assert (i = Zlength actors) as -> by (unfold size_word in *; rep_lia).
        forward. unfold Resources, actor_table, actor_count. entailer!.
    + unfold Resources. Intros.
      assert (NoActor : delay_ok actors target start work None).
      { cbn [delay_ok]. intros (i & u' & v' & Range & Equal & _).
        apply (H7 i Range). symmetry. exact Equal. }
      forward. Exists (@None (Z * Z * Z)) err. cbn [delay_return delay_actors]. entailer!.
  Unshelve. all: make_cs_preserve ConfigNumber.CompSpecs ConfigWords.CompSpecs.
Qed.
