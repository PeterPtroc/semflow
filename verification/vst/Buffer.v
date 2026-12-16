From VST.floyd Require Import proofauto.
From SemFlow Require Import BufferClight.

Example buffer_translation_target :
  Info.arch = "aarch64"%string /\ Info.abi = "standard"%string /\
  Info.bitsize = 64 /\ Info.big_endian = false /\ Info.normalized = true.
Proof. repeat split. Qed.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition t_buffer := Tstruct _Buffer noattr.
Definition t_task := Tstruct _Task noattr.
Definition slot_type : Type := (val * (val * (val * val)))%type.
Definition slots_type := list slot_type.
Definition fields (k na nb : Z) (slots : slots_type) : reptype t_buffer :=
  (Vint (Int.repr k), ([Vint (Int.repr na); Vint (Int.repr nb)], slots)).
Definition legal_counts (k na nb : Z) := 2 <= k <= 32 /\
  0 <= na < k /\ 0 <= nb < k /\ na + nb <= k.

Definition size_spec :=
  DECLARE _size
  WITH sh : share, p : val, k : Z, na : Z, nb : Z, slots : slots_type
  PRE [ tptr t_buffer ]
    PROP (readable_share sh; legal_counts k na nb)
    PARAMS (p)
    SEP (data_at sh t_buffer (fields k na nb slots) p)
  POST [ tuint ]
    PROP () RETURN (Vint (Int.repr (na + nb)))
    SEP (data_at sh t_buffer (fields k na nb slots) p).

Definition check_spec :=
  DECLARE _check
  WITH sh : share, p : val, k : Z, na : Z, nb : Z, slots : slots_type
  PRE [ tptr t_buffer ]
    PROP (readable_share sh; legal_counts k na nb)
    PARAMS (p)
    SEP (data_at sh t_buffer (fields k na nb slots) p)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh t_buffer (fields k na nb slots) p).

Definition init_spec :=
  DECLARE _buffer_init
  WITH sh : share, p : val, k : Z, cap0 : val, count_a0 : val, count_b0 : val, slots : slots_type
  PRE [ tptr t_buffer, tuint ]
    PROP (writable_share sh; 2 <= k <= 32)
    PARAMS (p; Vint (Int.repr k))
    SEP (data_at sh t_buffer (cap0, ([count_a0; count_b0], slots)) p)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh t_buffer (fields k 0 0 slots) p).

(* Only the prefix of occupied slots carries jobs. The rest can be uninitialized
   or contain stale values. IDs are inherited pointers into immutable input. *)
Record item := mk_item {
  item_id : val;
  item_b : bool;
  item_value : int;
  item_owner : int64
}.
#[local] Instance item_default : Inhabitant item := mk_item Vundef false Int.zero Int64.zero.
Definition lane_index (b : bool) : Z := if b then 1 else 0.
Definition lane_value b := Vint (Int.repr (lane_index b)).
Definition lane_items b := filter (fun j => Bool.eqb b (item_b j)).
Definition occupancy b live := Zlength (lane_items b live).
Definition repr_item (j : item) : slot_type :=
  (item_id j, (lane_value (item_b j), (Vint (item_value j), Vlong (item_owner j)))).
Definition slot_repr (live : list item) (spare : slots_type) : slots_type :=
  map repr_item live ++ spare.
Definition buffer_ok k na nb live :=
  legal_counts k na nb /\ na = occupancy false live /\ nb = occupancy true live /\
  Forall (fun j => isptr (item_id j)) live.

Definition count_delta (changed lane : bool) : Z := if Bool.eqb changed lane then 1 else 0.
Definition first_in_lane (b : bool) (live : list item) (i : Z) :=
  0 <= i < Zlength live /\ item_b (Znth i live) = b /\
  (forall n, 0 <= n < i -> item_b (Znth n live) <> b).

Definition task_copy_spec :=
  DECLARE _task_copy
  WITH shd : share, shs : share, dst : val, src : val, j : item, old : slot_type
  PRE [ tptr t_task, tptr t_task ]
    PROP (writable_share shd; readable_share shs; isptr (item_id j)) PARAMS (dst; src)
    SEP (data_at shd t_task old dst; data_at shs t_task (repr_item j) src)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at shd t_task (repr_item j) dst; data_at shs t_task (repr_item j) src).

Definition put_spec :=
  DECLARE _buffer_put
  WITH sh : share, sj : share, sid : share, p : val, src : val,
       k : Z, na : Z, nb : Z, live : list item, spare : slots_type, j : item, ch : Z
  PRE [ tptr t_buffer, tptr t_task ]
    PROP (writable_share sh; readable_share sj; readable_share sid;
          buffer_ok k na nb live; Zlength (slot_repr live spare) = 32;
          na + nb < k;
          (if item_b j then nb else na) < k - 1;
          isptr (item_id j); 49 <= ch <= 57)
    PARAMS (p; src)
    SEP (data_at sh t_buffer (fields k na nb (slot_repr live spare)) p;
         data_at sj t_task (repr_item j) src;
         data_at sid tuchar (Vint (Int.repr ch)) (item_id j))
  POST [ tvoid ]
    PROP (buffer_ok k (na + count_delta (item_b j) false)
                       (nb + count_delta (item_b j) true) (live ++ [j]))
    RETURN ()
    SEP (data_at sh t_buffer
           (fields k (na + count_delta (item_b j) false) (nb + count_delta (item_b j) true)
              (slot_repr (live ++ [j]) (sublist 1 (Zlength spare) spare))) p;
         data_at sj t_task (repr_item j) src;
         data_at sid tuchar (Vint (Int.repr ch)) (item_id j)).

Definition get_spec :=
  DECLARE _buffer_get
  WITH sh : share, dstsh : share, p : val, dst : val, b : bool,
       k : Z, na : Z, nb : Z, live : list item, spare : slots_type, old : slot_type
  PRE [ tptr t_buffer, tint, tptr t_task ]
    PROP (writable_share sh; writable_share dstsh; buffer_ok k na nb live;
          Zlength (slot_repr live spare) = 32)
    PARAMS (p; lane_value b; dst)
    SEP (data_at sh t_buffer (fields k na nb (slot_repr live spare)) p;
         data_at dstsh t_task old dst)
  POST [ tbool ]
    EX found : bool,
    PROP () RETURN (Val.of_bool found)
    SEP (if found then
           EX i : Z, EX spare' : slots_type,
           !! (first_in_lane b live i /\ Zlength (slot_repr (remove_Znth i live) spare') = 32 /\
              buffer_ok k (na - count_delta b false) (nb - count_delta b true) (remove_Znth i live)) &&
           (data_at sh t_buffer
              (fields k (na - count_delta b false) (nb - count_delta b true)
                (slot_repr (remove_Znth i live) spare')) p *
            data_at dstsh t_task (repr_item (Znth i live)) dst)
         else
           !! (occupancy b live = 0) &&
           (data_at sh t_buffer (fields k na nb (slot_repr live spare)) p *
            data_at dstsh t_task old dst)).

Definition Gprog : funspecs :=
  ltac:(with_library prog [size_spec; check_spec; init_spec; task_copy_spec; put_spec; get_spec]).

Theorem body_size : semax_body Vprog Gprog f_size size_spec.
Proof.
  start_function.
  unfold legal_counts in *; repeat match goal with H : _ /\ _ |- _ => destruct H end.
  unfold fields in *.
  forward.
  forward.
  forward.
  entailer!.
  change (Vint (Int.add (Int.repr na) (Int.repr nb)) = Vint (Int.repr (na + nb))).
  now rewrite add_repr.
Qed.

Ltac check_passes post :=
  forward_if post;
  [ forward; entailer!
  | assert_PROP False by (entailer!; rep_lia); contradiction
  | ].

Ltac unchanged_buffer sh p k na nb slots :=
  check_passes (PROP () LOCAL (temp _buffer p)
                       SEP (data_at sh t_buffer (fields k na nb slots) p)).

(* The interrupted-shift marker is outside both legal lane ranges.
   The true arm terminates the process and has no ordinary return. *)
Local Ltac exclude_marker sh p k na nb slots :=
  forward;
  forward_if (PROP () LOCAL (temp _buffer p)
                   SEP (data_at sh t_buffer (fields k na nb slots) p));
  [ assert_PROP False by (entailer!; rep_lia); contradiction
  | forward; entailer!
  | ].

Theorem body_check : semax_body Vprog Gprog f_check check_spec.
Proof.
  start_function.
  unfold legal_counts in *; repeat match goal with H : _ /\ _ |- _ => destruct H end.
  unfold fields in *.
  exclude_marker sh p k na nb slots.
  exclude_marker sh p k na nb slots.
  forward.
  unchanged_buffer sh p k na nb slots.
  forward.
  unchanged_buffer sh p k na nb slots.
  forward.
  forward.
  unchanged_buffer sh p k na nb slots.
  forward.
  forward.
  unchanged_buffer sh p k na nb slots.
  forward_call (sh, p, k, na, nb, slots).
  forward.
  unchanged_buffer sh p k na nb slots.
  forward.
Qed.

Theorem body_init : semax_body Vprog Gprog f_buffer_init init_spec.
Proof.
  start_function.
  forward.
  forward.
  forward.
  forward_call (sh, p, k, 0, 0, slots).
  - unfold legal_counts; lia.
  - entailer!.
Qed.

Theorem body_task_copy : semax_body Vprog Gprog f_task_copy task_copy_spec.
Proof.
  start_function.
  destruct old as [oldid [oldtype [oldvalue oldowner]]].
  destruct j as [jid b number owner].
  unfold repr_item, lane_value.
  destruct b; repeat forward; entailer!.
Qed.
