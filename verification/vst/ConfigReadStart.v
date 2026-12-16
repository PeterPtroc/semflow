From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight.
From SemFlow Require ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition uchar_ptr := tptr tuchar.
Definition field_array := tarray uchar_ptr 6.

(* Split the top-level right-associated sequence at the first loop. *)
Fixpoint first_loop_prefix (s : statement) : statement :=
  match s with
  | Ssequence (Sloop _ _) _ => Sskip
  | Ssequence p q => Ssequence p (first_loop_prefix q)
  | _ => Sskip
  end.

Definition reader_prologue := first_loop_prefix (fn_body f_config_read).
Definition prologue_context := func_tycontext f_config_read ConfigWords.Vprog [] nil.

Definition reader_stack line fields capacity ctx :=
  [lvar _line uchar_ptr line; lvar _fields field_array fields;
   lvar _capacity tulong capacity; lvar _context uchar_ptr ctx].

Definition initial_reader_temps (input cfg : val) :=
  [temp _input input; temp _config cfg;
   temp _line_no (Vlong Int64.zero); temp _start_line (Vlong Int64.zero);
   temp _count (Vlong Int64.zero); temp _expected (Vlong Int64.zero);
   temp _has_config (Val.of_bool false); temp _error nullval; temp _result (Vint Int.mone)].

Theorem config_read_initializes_reader {Espec : OracleKind} line fields capacity ctx input cfg :
  semax prologue_context
    (PROPx [] (LOCALx ([temp _input input; temp _config cfg] ++ reader_stack line fields capacity ctx)
     (SEPx [data_at_ Tsh uchar_ptr line; data_at_ Tsh field_array fields;
            data_at_ Tsh tulong capacity; data_at_ Tsh uchar_ptr ctx])))
    reader_prologue
    (normal_ret_assert
      (PROPx [] (LOCALx (initial_reader_temps input cfg ++ reader_stack line fields capacity ctx)
       (SEPx [data_at Tsh uchar_ptr nullval line; data_at_ Tsh field_array fields;
              data_at Tsh tulong (Vlong Int64.zero) capacity; data_at_ Tsh uchar_ptr ctx])))).
Proof.
  unfold reader_prologue, prologue_context, initial_reader_temps, reader_stack, field_array, uchar_ptr.
  cbn [fn_body f_config_read first_loop_prefix app].
  simplify_func_tycontext. abbreviate_semax. Intros.
  do 9 forward.
  entailer!.
Qed.
