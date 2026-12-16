From Coq Require Import List ZArith Lia Bool Strings.Ascii Strings.String.
From SemFlow Require Import Protocol.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(* 对照 src/config.c 阅读。六种空白都能分隔字段，关键字和字段个数决定
   一条记录何时结束。lex 先倒序积累当前单词，遇到空白或输入结束再反转。 *)
Definition whitespace (c : ascii) : bool :=
  existsb (Nat.eqb (nat_of_ascii c)) [9; 10; 11; 12; 13; 32]%nat.
Fixpoint lex (rev_word input : list ascii) : list string :=
  match input with
  | [] => match rev_word with [] => [] | _ => [string_of_list_ascii (rev rev_word)] end
  | c :: tail =>
      if whitespace c then
        match rev_word with
        | [] => lex [] tail
        | _ => string_of_list_ascii (rev rev_word) :: lex [] tail
        end
      else lex (c :: rev_word) tail
  end.

(* 从一个数字开始，每追加一位就把原值乘 10 再加新数字。Z 可表示任意
   长度的十进制整数，故 7、007、+7 对应相同的 ID，判重时等价。 *)
Definition digit (c : ascii) (n : Z) :=
  n = Z.of_nat (nat_of_ascii c) - 48 /\ 0 <= n <= 9.
Inductive decimal : list ascii -> Z -> Prop :=
| OneDigit c n : digit c n -> decimal [c] n
| MoreDigits c tail n m : digit c n -> decimal tail m ->
    decimal (tail ++ [c]) (10 * m + n).
Inductive integer : string -> Z -> Prop :=
| UnsignedDigits token n : decimal token n -> integer (string_of_list_ascii token) n
| PositiveSign token n : decimal token n -> integer (String "+" (string_of_list_ascii token)) n
| NegativeSign token n : decimal token n -> integer (String "-" (string_of_list_ascii token)) (-n).
Definition bounded word lo hi n := integer word n /\ lo <= n <= hi.

Inductive Role := Produces | Consumes.
Record ActorKey := actor_key { role : Role; kind : Kind; ordinal : Z }.
Record Configuration := configuration {
  capacity : Z; pa_count : Z; pb_count : Z; ca_count : Z; cb_count : Z
}.
Definition group_size conf role kind :=
  match role, kind with
  | Produces, A => pa_count conf | Produces, B => pb_count conf
  | Consumes, A => ca_count conf | Consumes, B => cb_count conf
  end.
Definition actor_exists conf a := 1 <= ordinal a <= group_size conf (role a) (kind a).
Definition actor_name a : string :=
  (match role a with Produces => "P" | Consumes => "C" end) ++
  (match kind a with A => "A" | B => "B" end) ++
  String (ascii_of_nat (Z.to_nat (48 + ordinal a))) EmptyString.
Definition type_name t := match t with A => "A" | B => "B" end.

Record Task := task { task_id : Z; task_kind : Kind; producer : Z; task_value : Z }.
Record Delay := delay { startup_ms : Z; work_ms : Z }.
Inductive InputRecord := DelayOf (a : ActorKey) (d : Delay) | Assigned (j : Task).
Definition process_task j := 2 * task_value j + 1.

(* 描述 CONFIG 后的记录。每次匹配一整条 DELAY 或 TASK，再检查余下字段。
   生产者编号必须落在该任务所属类别的生产者组内。 *)
Inductive data_records (conf : Configuration) : list string -> list InputRecord -> Prop :=
| EndOfInput : data_records conf [] []
| DelayRecord name start work a u v rest rs :
    name = actor_name a -> actor_exists conf a -> bounded start 0 3000 u -> bounded work 0 3000 v ->
    data_records conf rest rs ->
    data_records conf ("DELAY" :: name :: start :: work :: rest) (DelayOf a (delay u v) :: rs)
| TaskRecord i typ p value id t prod v rest rs :
    integer i id -> 0 < id -> typ = type_name t -> bounded p 1 (group_size conf Produces t) prod ->
    bounded value (-1000) 1000 v -> data_records conf rest rs ->
    data_records conf ("TASK" :: i :: typ :: p :: value :: rest) (Assigned (task id t prod v) :: rs).

(* 只提取 TASK，保留其输入顺序。DELAY 不占用任务名额。 *)
Fixpoint tasks rs :=
  match rs with [] => [] | Assigned j :: tail => j :: tasks tail | DelayOf _ _ :: tail => tasks tail end.

(* 对完整输入再做全局约束。NoDup 作用于所有任务的 ID，跨类别也要唯一。 *)
Inductive input_tokens : list string -> Configuration -> list InputRecord -> Prop :=
| ConfigRecord kw paw pbw caw cbw k pa pb ca cb tail rs :
    bounded kw 2 32 k -> bounded paw 1 8 pa -> bounded pbw 1 8 pb ->
    bounded caw 1 8 ca -> bounded cbw 1 8 cb ->
    data_records (configuration k pa pb ca cb) tail rs ->
    (List.length (tasks rs) <= 100)%nat -> NoDup (map task_id (tasks rs)) ->
    input_tokens ("CONFIG" :: kw :: paw :: pbw :: caw :: cbw :: tail) (configuration k pa pb ca cb) rs.

(* 演示定理的输入前提。原始字节不含 NUL，分词后能解析成给定配置和记录。 *)
Definition valid_input bytes conf rs := ~ In (ascii_of_nat 0) bytes /\ input_tokens (lex [] bytes) conf rs.
Definition actor_key_eqb (x y : ActorKey) : bool := String.eqb (actor_name x) (actor_name y).
(* 从左到右扫描，初值为零，最后一条匹配该进程的 DELAY 生效。 *)
Definition effective_delay rs a :=
  fold_left (fun current r => match r with
                             | DelayOf x d => if actor_key_eqb a x then d else current
                             | Assigned _ => current end) rs (delay 0 0).

(* 按类别和组内编号过滤出每名生产者的计划，对应 worker.c 中的 produce。
   样例的 PA1 依次负责 7、5，PB1 负责 3。计划决定各自的顺序，两个进程
   的实际交错由协议步骤决定。 *)
Definition same_kind t u := match t, u with A, A | B, B => true | _, _ => false end.
Definition tasks_for t p rs := filter (fun j => same_kind (task_kind j) t && Z.eqb (producer j) p) (tasks rs).
Definition plans_for conf t rs := map (fun p => tasks_for t (Z.of_nat p) rs)
  (seq 1 (Z.to_nat (group_size conf Produces t))).
Definition input_initial conf rs := initial (capacity conf) (plans_for conf A rs) (plans_for conf B rs)
  (Z.to_nat (ca_count conf)) (Z.to_nat (cb_count conf)).

Theorem valid_input_bounds bytes conf rs : valid_input bytes conf rs ->
  2 <= capacity conf <= 32 /\ 1 <= pa_count conf <= 8 /\ 1 <= pb_count conf <= 8 /\
  1 <= ca_count conf <= 8 /\ 1 <= cb_count conf <= 8 /\
  (List.length (tasks rs) <= 100)%nat /\ NoDup (map task_id (tasks rs)).
Proof.
  intros [_ H]; destruct H; unfold bounded in *; cbn [capacity pa_count pb_count ca_count cb_count];
    tauto.
Qed.

Theorem configured_task_results conf words rs : data_records conf words rs ->
  Forall (fun j => 0 < task_id j /\ -1999 <= process_task j <= 2001 /\
    1 <= producer j <= group_size conf Produces (task_kind j)) (tasks rs).
Proof.
  intro H; induction H; cbn [tasks].
  - apply Forall_nil.
  - assumption.
  - constructor; [|assumption]. unfold bounded in *;
    unfold process_task; cbn [task_value producer task_id task_kind]; intuition lia.
Qed.

(* 边界例子。只给 CONFIG 也是合法输入，所有生产者一开始就没有待放任务。 *)
Example empty_task_input_valid :
  valid_input (list_ascii_of_string "CONFIG 3 1 1 1 1") (configuration 3 1 1 1 1) [].
Proof.
  split; [vm_compute; intuition discriminate |].
  change (input_tokens ["CONFIG";"3";"1";"1";"1";"1"] (configuration 3 1 1 1 1) []).
  apply ConfigRecord.
  6: constructor.
  6: exact (Nat.le_0_l _).
  6: constructor.
    all: split; [|lia].
  all: match goal with |- integer ?word _ =>
    apply (UnsignedDigits (list_ascii_of_string word)); apply OneDigit; vm_compute; intuition congruence
  end.
Qed.
