(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

(** The Clight language: a simplified version of Compcert C where all
  expressions are pure and assignments and function calls are
  statements, not expressions. *)
From hahn Require Import Hahn.
From imm Require Import Execution.
Require Import Coqlib.
Require Import Errors.
Require Import Maps.
Require Import Integers.
Require Import Floats.
Require Import Values.
Require Import AST.
Require Import Memory.
Require Import Events.
Require Import Globalenvs.
Require Import Smallstep.
Require Import Ctypes.
Require Import Cop.

(** * Abstract syntax *)

(** ** Expressions *)

(** Clight expressions correspond to the "pure" subset of C expressions.
  The main omissions are string literals and assignment operators
  ([=], [+=], [++], etc).  In Clight, assignment is a statement,
  not an expression.  Additionally, an expression can also refer to
  temporary variables, which are a separate class of local variables
  that do not reside in memory and whose address cannot be taken.

  As in Compcert C, all expressions are annotated with their types,
  as needed to resolve operator overloading and type-dependent behaviors. *)

Inductive expr : Type :=
  | Econst_int: int -> type -> expr       (**r integer literal *)
  | Econst_float: float -> type -> expr   (**r double float literal *)
  | Econst_single: float32 -> type -> expr (**r single float literal *)
  | Econst_long: int64 -> type -> expr    (**r long integer literal *)
  | Evar: ident -> type -> expr           (**r variable *)
  | Etempvar: ident -> type -> expr       (**r temporary variable *)
  | Ederef: expr -> type -> expr          (**r pointer dereference (unary [*]) *)
  | Eaddrof: expr -> type -> expr         (**r address-of operator ([&]) *)
  | Eunop: unary_operation -> expr -> type -> expr  (**r unary operation *)
  | Ebinop: binary_operation -> expr -> expr -> type -> expr (**r binary operation *)
  | Ecast: expr -> type -> expr   (**r type cast ([(ty) e]) *)
  | Efield: expr -> ident -> type -> expr (**r access to a member of a struct or union *)
  | Esizeof: type -> type -> expr         (**r size of a type *)
  | Ealignof: type -> type -> expr.       (**r alignment of a type *)

(** Extract the type part of a type-annotated Clight expression. *)

Definition typeof (e: expr) : type :=
  match e with
  | Econst_int _ ty => ty
  | Econst_float _ ty => ty
  | Econst_single _ ty => ty
  | Econst_long _ ty => ty
  | Evar _ ty => ty
  | Etempvar _ ty => ty
  | Ederef _ ty => ty
  | Eaddrof _ ty => ty
  | Eunop _ _ ty => ty
  | Ebinop _ _ _ ty => ty
  | Ecast _ ty => ty
  | Efield _ _ ty => ty
  | Esizeof _ ty => ty
  | Ealignof _ ty => ty
  end.
(** ** Statements *)

(** Clight statements are similar to those of Compcert C, with the addition
  of assignment (of a rvalue to a lvalue), assignment to a temporary,
  and function call (with assignment of the result to a temporary).
  The three C loops are replaced by a single infinite loop [Sloop s1
  s2] that executes [s1] then [s2] repeatedly.  A [continue] in [s1]
  branches to [s2]. *)

Definition label := ident.

Inductive statement : Type :=
  | Sskip : statement                   (**r do nothing *)
  | Sassign : expr -> expr -> statement (**r assignment [lvalue = rvalue] *)
  | Sset : ident -> expr -> statement   (**r assignment [tempvar = rvalue] *)
  | Scall: option ident -> expr -> list expr -> statement (**r function call *)
  | Sbuiltin: option ident -> external_function -> list type -> list expr -> statement (**r builtin invocation *)
  | Ssequence : statement -> statement -> statement  (**r sequence *)
  | Sifthenelse : expr  -> statement -> statement -> statement (**r conditional *)
  | Sloop: statement -> statement -> statement (**r infinite loop *)
  | Sbreak : statement                      (**r [break] statement *)
  | Scontinue : statement                   (**r [continue] statement *)
  | Sreturn : option expr -> statement      (**r [return] statement *)
  | Sswitch : expr -> labeled_statements -> statement  (**r [switch] statement *)
  | Slabel : label -> statement -> statement
  | Sgoto : label -> statement
  (* | Sfence: statement (** Fence statement *)
  | Sthreadcreate: expr -> expr -> statement (** Thread creation primitive *)
  | Satomic: atomic_statement -> list type -> list expr -> statement * Atomic Operation *)

with labeled_statements : Type :=            (**r cases of a [switch] *)
  | LSnil: labeled_statements
  | LScons: option Z -> statement -> labeled_statements -> labeled_statements
                      (**r [None] is [default], [Some x] is [case x] *)
(* with atomic_statement: Type := 
  | AScas : atomic_statement 
  | ASinc : atomic_statement.   *)
. 
(** The C loops are derived forms. *)
Definition Swhile (e: expr) (s: statement) :=
  Sloop (Ssequence (Sifthenelse e Sskip Sbreak) s) Sskip.

Definition Sdowhile (s: statement) (e: expr) :=
  Sloop s (Sifthenelse e Sskip Sbreak).

Definition Sfor (s1: statement) (e2: expr) (s3: statement) (s4: statement) :=
  Ssequence s1 (Sloop (Ssequence (Sifthenelse e2 Sskip Sbreak) s3) s4).

(** ** Functions *)

(** A function definition is composed of its return type ([fn_return]),
  the names and types of its parameters ([fn_params]), the names
  and types of its local variables ([fn_vars]), and the body of the
  function (a statement, [fn_body]). *)

Record function : Type := mkfunction {
  fn_return: type;
  fn_callconv: calling_convention;
  fn_params: list (ident * type);
  fn_vars: list (ident * type);
  fn_temps: list (ident * type);
  fn_body: statement
}.

Definition var_names (vars: list(ident * type)) : list ident :=
  List.map (@fst ident type) vars.

(** Functions can either be defined ([Internal]) or declared as
  external functions ([External]). *)

Definition fundef := Ctypes.fundef function.

(** The type of a function definition. *)

Definition type_of_function (f: function) : type :=
  Tfunction (type_of_params (fn_params f)) (fn_return f) (fn_callconv f).

Definition type_of_fundef (f: fundef) : type :=
  match f with
  | Internal fd => type_of_function fd
  | External id args res cc => Tfunction args res cc
  end.

(** ** Programs *)

(** As defined in module [Ctypes], a program, or compilation unit, is
  composed of:
- a list of definitions of functions and global variables;
- the names of functions and global variables that are public (not static);
- the name of the function that acts as entry point ("main" function).
- a list of definitions for structure and union names
- the corresponding composite environment
- a proof that this environment is consistent with the definitions. *)

Definition program := Ctypes.program function.

(** * Operational semantics *)

(** The semantics uses two environments.  The global environment
  maps names of functions and global variables to memory block references,
  and function pointers to their definitions.  (See module [Globalenvs].)
  It also contains a composite environment, used by type-dependent operations. *)

Record genv := { genv_genv :> Genv.t fundef type; genv_cenv :> composite_env}.

Definition globalenv (p: program) :=
  {| genv_genv := Genv.globalenv p; genv_cenv := p.(prog_comp_env) |}. 

(** The local environment maps local variables to block references and
  types.  The current value of the variable is stored in the
  associated memory block. *)

Definition env := PTree.t (block * type). (* map variable -> location & type *)

Definition empty_env: env := (PTree.empty (block * type)).

(** The temporary environment maps local temporaries to values. *)

Definition temp_env := PTree.t val.

(** [deref_loc ty m b ofs bf v] computes the value of a datum
  of type [ty] residing in memory [m] at block [b], offset [ofs],
  and bitfield designation [bf].
  If the type [ty] indicates an access by value, the corresponding
  memory load is performed.  If the type [ty] indicates an access by
  reference or by copy, the pointer [Vptr b ofs] is returned. *)

Inductive deref_loc (ty: type) (m: mem) (b: block) (ofs: ptrofs) : 
                                             bitfield -> val -> Prop :=
  | deref_loc_value: forall chunk v,
      access_mode ty = By_value chunk ->
      Mem.loadv chunk m (Vptr b ofs) = Some v ->
      deref_loc ty m b ofs Full v
  | deref_loc_reference:
      access_mode ty = By_reference ->
      deref_loc ty m b ofs Full (Vptr b ofs)
  | deref_loc_copy:
      access_mode ty = By_copy ->
      deref_loc ty m b ofs Full (Vptr b ofs)
  | deref_loc_bitfield: forall sz sg pos width v,
      load_bitfield ty sz sg pos width m (Vptr b ofs) v ->
      deref_loc ty m b ofs (Bits sz sg pos width) v.

(** Symmetrically, [assign_loc ty m b ofs bf v m'] returns the
  memory state after storing the value [v] in the datum
  of type [ty] residing in memory [m] at block [b], offset [ofs],
  bitfield designation [bf].
  This is allowed only if [ty] indicates an access by value or by copy.
  [m'] is the updated memory state. *)

Inductive assign_loc (ce: composite_env) (ty: type) (m: mem) (b: block) (ofs: ptrofs):
                                            bitfield -> val -> mem -> Prop :=
  | assign_loc_value: forall v chunk m',
      access_mode ty = By_value chunk ->
      Mem.storev chunk m (Vptr b ofs) v = Some m' ->
      assign_loc ce ty m b ofs Full v m'
  | assign_loc_copy: forall b' ofs' bytes m',
      access_mode ty = By_copy ->
      (sizeof ce ty > 0 -> (alignof_blockcopy ce ty | Ptrofs.unsigned ofs')) ->
      (sizeof ce ty > 0 -> (alignof_blockcopy ce ty | Ptrofs.unsigned ofs)) ->
      b' <> b \/ Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs
              \/ Ptrofs.unsigned ofs' + sizeof ce ty <= Ptrofs.unsigned ofs
              \/ Ptrofs.unsigned ofs + sizeof ce ty <= Ptrofs.unsigned ofs' ->
      Mem.loadbytes m b' (Ptrofs.unsigned ofs') (sizeof ce ty) = Some bytes ->
      Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = Some m' ->
      assign_loc ce ty m b ofs Full (Vptr b' ofs') m'
  | assign_loc_bitfield: forall sz sg pos width v m' v',
      store_bitfield ty sz sg pos width m (Vptr b ofs) v m' v' ->
      assign_loc ce ty m b ofs (Bits sz sg pos width) v m'.

Section SEMANTICS.

Variable ge: genv.

(** Allocation of function-local variables.
  [alloc_variables e1 m1 vars e2 m2] allocates one memory block
  for each variable declared in [vars], and associates the variable
  name with this block.  [e1] and [m1] are the initial local environment
  and memory state.  [e2] and [m2] are the final local environment
  and memory state. *)

Inductive alloc_variables: env -> mem ->
                           list (ident * type) ->
                           env -> mem -> Prop :=
  | alloc_variables_nil:
      forall e m,
      alloc_variables e m nil e m
  | alloc_variables_cons:
      forall e m id ty vars m1 b1 m2 e2,
      Mem.alloc m 0 (sizeof ge ty) = (m1, b1) ->
      alloc_variables (PTree.set id (b1, ty) e) m1 vars e2 m2 ->
      alloc_variables e m ((id, ty) :: vars) e2 m2.

(** Initialization of local variables that are parameters to a function.
  [bind_parameters e m1 params args m2] stores the values [args]
  in the memory blocks corresponding to the variables [params].
  [m1] is the initial memory state and [m2] the final memory state. *)

Inductive bind_parameters (e: env):
                           mem -> list (ident * type) -> list val ->
                           mem -> Prop :=
  | bind_parameters_nil:
      forall m,
      bind_parameters e m nil nil m
  | bind_parameters_cons:
      forall m id ty params v1 vl b m1 m2,
      PTree.get id e = Some(b, ty) ->
      assign_loc ge ty m b Ptrofs.zero Full v1 m1 ->
      bind_parameters e m1 params vl m2 ->
      bind_parameters e m ((id, ty) :: params) (v1 :: vl) m2.

(** Initialization of temporary variables *)

Fixpoint create_undef_temps (temps: list (ident * type)) : temp_env :=
  match temps with
  | nil => PTree.empty val
  | (id, t) :: temps' => PTree.set id Vundef (create_undef_temps temps')
 end.

(** Initialization of temporary variables that are parameters to a function. *)

Fixpoint bind_parameter_temps (formals: list (ident * type)) (args: list val)
                              (le: temp_env) : option temp_env :=
 match formals, args with
 | nil, nil => Some le
 | (id, t) :: xl, v :: vl => bind_parameter_temps xl vl (PTree.set id v le)
 | _, _ => None
 end.

(** Return the list of blocks in the codomain of [e], with low and high bounds. *)

Definition block_of_binding (id_b_ty: ident * (block * type)) :=
  match id_b_ty with (id, (b, ty)) => (b, 0, sizeof ge ty) end.

Definition blocks_of_env (e: env) : list (block * Z * Z) :=
  List.map block_of_binding (PTree.elements e).

(** Optional assignment to a temporary *)

Definition set_opttemp (optid: option ident) (v: val) (le: temp_env) :=
  match optid with
  | None => le
  | Some id => PTree.set id v le
  end.

(** Selection of the appropriate case of a [switch], given the value [n]
  of the selector expression. *)

Fixpoint select_switch_default (sl: labeled_statements): labeled_statements :=
  match sl with
  | LSnil => sl
  | LScons None s sl' => sl
  | LScons (Some i) s sl' => select_switch_default sl'
  end.

Fixpoint select_switch_case (n: Z) (sl: labeled_statements): option labeled_statements :=
  match sl with
  | LSnil => None
  | LScons None s sl' => select_switch_case n sl'
  | LScons (Some c) s sl' => if zeq c n then Some sl else select_switch_case n sl'
  end.

Definition select_switch (n: Z) (sl: labeled_statements): labeled_statements :=
  match select_switch_case n sl with
  | Some sl' => sl'
  | None => select_switch_default sl
  end.

(** Turn a labeled statement into a sequence *)

Fixpoint seq_of_labeled_statement (sl: labeled_statements) : statement :=
  match sl with
  | LSnil => Sskip
  | LScons _ s sl' => Ssequence s (seq_of_labeled_statement sl')
  end.

(** ** Evaluation of expressions *)

Section EXPR.

Variable e: env.
Variable le: temp_env.
Variable m: mem.


(** [eval_expr ge e le m a v] defines the evaluation of expression [a]
  in r-value position.  [v] is the value of the expression.
  [e] is the current environment and [m] is the current memory state. *)

Inductive eval_expr: Events.thread_id -> nat -> nat -> expr -> exec_trace -> val -> Prop :=
  | eval_Econst_int:    forall tid ne i ty,
      eval_expr tid ne ne (Econst_int i ty) EE0 (Vint i)
  | eval_Econst_float:  forall tid ne f ty,
      eval_expr tid ne ne (Econst_float f ty) EE0 (Vfloat f)
  | eval_Econst_single: forall tid ne f ty,
      eval_expr tid ne ne (Econst_single f ty) EE0 (Vsingle f)
  | eval_Econst_long:   forall tid ne i ty,
      eval_expr tid ne ne (Econst_long i ty) EE0 (Vlong i)
  | eval_Etempvar: forall tid ne id ty v,
      le!id = Some v ->
      eval_expr tid ne ne (Etempvar id ty) EE0 v
  | eval_Eaddrof: forall tid ne a etrc ty loc ofs,
      let ne1 := (ne + length etrc)%nat in 
      eval_lvalue tid ne ne1 a etrc loc ofs Full ->
      eval_expr tid ne ne1 (Eaddrof a ty) etrc (Vptr loc ofs)
  | eval_Eunop:  forall tid ne etrc op a ty v1 v,
      let ne1 := (ne + length etrc)%nat in 
      eval_expr tid ne ne1 a etrc v1 ->
      sem_unary_operation op v1 (typeof a) m = Some v ->
      eval_expr tid ne ne1 (Eunop op a ty) etrc v
  | eval_Ebinop: forall tid ne op a1 a2 etrc1 etrc2 ty v1 v2 v,
      let ne1 := (ne + (length etrc1))%nat in 
      let ne2 := (ne1 + (length etrc2))%nat in 
      eval_expr tid ne ne1 a1 etrc1 v1 ->
      eval_expr tid ne1 ne2 a2 etrc2 v2 ->
      sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = Some v ->
      eval_expr tid ne ne2 (Ebinop op a1 a2 ty) (etrc1 ++ etrc2) v
  | eval_Ecast:  forall tid ne etrc a ty v1 v,
      let ne1 := (ne + (length etrc))%nat in 
      eval_expr tid ne ne1 a etrc v1 ->
      sem_cast v1 (typeof a) ty m = Some v ->
      eval_expr tid ne ne1 (Ecast a ty) etrc v
  | eval_Esizeof: forall tid ne ty1 ty,
      eval_expr tid ne ne (Esizeof ty1 ty) EE0 (Vptrofs (Ptrofs.repr (sizeof ge ty1)))
  | eval_Ealignof: forall tid ne ty1 ty,
      eval_expr tid ne ne (Ealignof ty1 ty) EE0 (Vptrofs (Ptrofs.repr (alignof ge ty1)))
  (* This is where reads happen. *)
  | eval_Elvalue_load: forall tid ne etrc a loc ofs v,
      let ne1 := (ne + (length etrc))%nat in 
      eval_lvalue tid ne ne1 a etrc loc ofs Full ->
      access_is_by_value (access_mode (typeof a)) = true -> 
      deref_loc (typeof a) m loc ofs Full v ->
      let Eid := Events.ThreadEvent tid ne in  
      let exec := mkEEvent Eid (Events.Aload false Events.Opln (Vptr loc ofs) v) ∅ ∅ ∅ in 
      eval_expr tid ne (ne1 + 1) a (etrc ++ (exec::nil))  v
  | eval_Elvalue_bf: forall tid ne etrc a loc ofs v c sz sg pos width,
      Mem.loadv (chunk_for_carrier sz) m (Vptr loc ofs) = Some (Vint c) -> 
      let ne1 := (ne + (length etrc))%nat in  
      eval_lvalue tid ne ne1 a etrc loc ofs (Bits sz sg pos width) ->
      deref_loc (typeof a) m loc ofs (Bits sz sg pos width) v ->
      let Eid := Events.ThreadEvent tid ne in  
      let exec := mkEEvent Eid (Events.Aload false Events.Opln (Vptr loc ofs) (Vint c)) ∅ ∅ ∅ in 
      eval_expr tid ne (ne1 + 1) a (etrc ++ (exec::nil))  v
  | eval_Elvalue: forall tid ne etrc a loc ofs v,
      let ne1 := (ne + (length etrc))%nat in 
      eval_lvalue tid ne ne1 a etrc loc ofs Full ->
      access_is_by_value (access_mode (typeof a)) = false ->   
      deref_loc (typeof a) m loc ofs Full v ->
      eval_expr tid ne ne1 a etrc v

(** [eval_lvalue ge e m a b ofs] defines the evaluation of expression [a]
  in l-value position.  The result is the memory location [b, ofs]
  that contains the value of the expression [a], and the bitfield [bf]
  designation. *)

with eval_lvalue: Events.thread_id -> nat -> nat -> expr -> exec_trace -> block -> ptrofs -> bitfield -> Prop :=
  | eval_Evar_local: forall tid ne id l ty,
      e!id = Some(l, ty) ->
      eval_lvalue tid ne ne (Evar id ty) EE0 l Ptrofs.zero Full
  | eval_Evar_global: forall tid ne id l ty,
      e!id = None ->
      Genv.find_symbol ge id = Some l ->
      eval_lvalue tid ne ne (Evar id ty) EE0 l Ptrofs.zero Full
  | eval_Ederef: forall tid ne etrc a ty l ofs,
      let ne1 := (ne + length etrc)%nat in 
      eval_expr tid ne ne1 a etrc (Vptr l ofs) ->
      eval_lvalue tid ne ne1 (Ederef a ty) etrc l ofs Full
 | eval_Efield_struct:   forall tid ne etrc a i ty l ofs id co att delta bf,
      let ne1 := (ne + length etrc)%nat in 
      eval_expr tid ne ne1 a etrc (Vptr l ofs) ->
      typeof a = Tstruct id att ->
      ge.(genv_cenv)!id = Some co ->
      field_offset ge i (co_members co) = OK (delta, bf) ->
      eval_lvalue tid ne ne1 (Efield a i ty) etrc l (Ptrofs.add ofs (Ptrofs.repr delta)) bf
 | eval_Efield_union:   forall tid ne etrc a i ty l ofs id co att delta bf,
      let ne1 := (ne + length etrc)%nat in
      eval_expr tid ne ne1 a etrc (Vptr l ofs) ->
      typeof a = Tunion id att ->
      ge.(genv_cenv)!id = Some co ->
      union_field_offset ge i (co_members co) = OK (delta, bf) ->
      eval_lvalue tid ne ne1 (Efield a i ty) etrc l (Ptrofs.add ofs (Ptrofs.repr delta)) bf.

Scheme eval_expr_ind2 := Minimality for eval_expr Sort Prop
  with eval_lvalue_ind2 := Minimality for eval_lvalue Sort Prop.
Combined Scheme eval_expr_lvalue_ind from eval_expr_ind2, eval_lvalue_ind2.

(** [eval_exprlist ge e m al tyl vl] evaluates a list of r-value
  expressions [al], cast their values to the types given in [tyl],
  and produces the list of cast values [vl].  It is used to
  evaluate the arguments of function calls. *)

Inductive eval_exprlist: Events.thread_id -> nat -> nat -> list expr -> list type -> exec_trace -> list val -> Prop :=
  | eval_Enil: forall tid ne, 
      eval_exprlist tid ne ne nil nil EE0 nil
  | eval_Econs:   forall tid ne etrc1 etrc2 a bl ty tyl v1 v2 vl,
      let ne1 := (ne + (length etrc1))%nat in 
      let ne2 := (ne1 + (length etrc2))%nat in 
      eval_expr tid ne ne1 a etrc1 v1 ->
      sem_cast v1 (typeof a) ty m = Some v2 ->
      eval_exprlist tid ne1 ne2 bl tyl etrc2 vl ->
      eval_exprlist tid ne ne2 (a :: bl) (ty :: tyl) (etrc1 ++ etrc2) (v2 :: vl).
End EXPR.

(** ** Transition semantics for statements and functions *)

(** Continuations *)

Inductive cont: Type :=
  | Kstop: cont
  | Kseq: statement -> cont -> cont       (**r [Kseq s2 k] = after [s1] in [s1;s2] *)
  | Kloop1: statement -> statement -> cont -> cont (**r [Kloop1 s1 s2 k] = after [s1] in [Sloop s1 s2] *)
  | Kloop2: statement -> statement -> cont -> cont (**r [Kloop2 s1 s2 k] = after [s2] in [Sloop s1 s2] *)
  | Kswitch: cont -> cont       (**r catches [break] statements arising out of [switch] *)
  | Kcall: option ident ->                  (**r where to store result *)
           function ->                      (**r calling function *)
           env ->                           (**r local env of calling function *)
           temp_env ->                      (**r temporary env of calling function *)
           cont -> cont.

(** Pop continuation until a call or stop *)

Fixpoint call_cont (k: cont) : cont :=
  match k with
  | Kseq s k => call_cont k
  | Kloop1 s1 s2 k => call_cont k
  | Kloop2 s1 s2 k => call_cont k
  | Kswitch k => call_cont k
  | _ => k
  end.

Definition is_call_cont (k: cont) : Prop :=
  match k with
  | Kstop => True
  | Kcall _ _ _ _ _ => True
  | _ => False
  end.

(** States *)

Inductive thread_state: Type :=
  | TState
      (tid:Events.thread_id)
      (ne:nat)
      (mem_events:exec_trace)
      (f: function)
      (s: statement)
      (k: cont)
      (e: env)
      (le: temp_env)
      (m: mem) : thread_state
  | TCallstate
      (tid:Events.thread_id)
      (ne:nat)
      (mem_events:exec_trace)
      (fd: fundef)
      (args: list val)
      (k: cont)
      (m: mem) : thread_state
  | TReturnstate
      (tid:Events.thread_id)
      (ne:nat)
      (mem_events:exec_trace)
      (res: val)
      (k: cont)
      (m: mem) : thread_state.

(** Find the statement and manufacture the continuation
  corresponding to a label *)

Fixpoint find_label (lbl: label) (s: statement) (k: cont)
                    {struct s}: option (statement * cont) :=
  match s with
  | Ssequence s1 s2 =>
      match find_label lbl s1 (Kseq s2 k) with
      | Some sk => Some sk
      | None => find_label lbl s2 k
      end
  | Sifthenelse a s1 s2 =>
      match find_label lbl s1 k with
      | Some sk => Some sk
      | None => find_label lbl s2 k
      end
  | Sloop s1 s2 =>
      match find_label lbl s1 (Kloop1 s1 s2 k) with
      | Some sk => Some sk
      | None => find_label lbl s2 (Kloop2 s1 s2 k)
      end
  | Sswitch e sl =>
      find_label_ls lbl sl (Kswitch k)
  | Slabel lbl' s' =>
      if ident_eq lbl lbl' then Some(s', k) else find_label lbl s' k
  | _ => None
  end

with find_label_ls (lbl: label) (sl: labeled_statements) (k: cont)
                    {struct sl}: option (statement * cont) :=
  match sl with
  | LSnil => None
  | LScons _ s sl' =>
      match find_label lbl s (Kseq (seq_of_labeled_statement sl') k) with
      | Some sk => Some sk
      | None => find_label_ls lbl sl' k
      end
  end.

(** Semantics for allocation of variables and binding of parameters at
  function entry.  Two semantics are supported: one where
  parameters are local variables, reside in memory, and can have their address
  taken; the other where parameters are temporary variables and do not reside
  in memory.  We parameterize the [step] transition relation over the
  parameter binding semantics, then instantiate it later to give the two
  semantics described above. *)

Variable function_entry: function -> list val -> mem -> env -> temp_env -> mem -> Prop.

(** Transition relation *)
Inductive thread_step: thread_state -> trace  -> thread_state -> Prop :=
  
  (** This is a write to a location *)
  | step_assign:  forall tid ne etrc etrc1 etrc2 f a1 a2 k e le m loc ofs bf v2 v m',
      let ne1 := (ne + (length etrc1))%nat in 
      let ne2 := (ne1 + (length etrc2))%nat in 
      eval_lvalue e le m tid ne ne1 a1 etrc1 loc ofs bf ->
      eval_expr e le m tid ne1 ne2 a2 etrc2 v2 ->
      sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
      assign_loc ge (typeof a1) m loc ofs bf v m' ->
      let Eid := Events.ThreadEvent tid ne2 in  
      let exec := mkEEvent Eid (Events.Astore Events.Xpln Events.Opln (Vptr loc ofs) v) ∅ ∅ ∅ in  
      thread_step  (TState tid ne (etrc ++ etrc1 ++ etrc2 ++ (exec::nil)) f (Sassign a1 a2) k e le m)
        E0  (TState tid (ne2 + 1)%nat (etrc ++ etrc1 ++ etrc2 ++ (exec::nil)) f Sskip k e le m')
  
  (** This is not a write to a location, its a logical tempvar local to a thread. *)
  | step_set: forall tid ne etrc etrc1 f id a k e le m v,
    let ne1 := (ne + (length etrc1))%nat in 
    eval_expr e le m tid ne ne1 a etrc1 v ->
    thread_step (TState tid ne etrc f (Sset id a) k e le m)
        E0  (TState tid ne1 (etrc ++ etrc1) f Sskip k e (PTree.set id v le) m)
  
  (** This is not directly a read or a write to a location. *)
  | step_call: forall tid ne etrc etrc1 etrc2 f optid a al k e le m tyargs tyres cconv vf vargs fd,
      let ne1 := (ne + (length etrc1))%nat in 
      let ne2 := (ne1 + (length etrc2))%nat in 
      classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
      eval_expr e le m tid ne ne1 a etrc1 vf ->
      eval_exprlist e le m tid ne1 ne2 al tyargs etrc2 vargs ->
      Genv.find_funct ge vf = Some fd ->
      type_of_fundef fd = Tfunction tyargs tyres cconv ->
    thread_step (TState tid ne etrc f (Scall optid a al) k e le m)
        E0  (TCallstate tid ne2 (etrc ++ etrc1 ++ etrc2) fd vargs (Kcall optid f e le k) m)
  
  | step_builtin: forall tid ne etrc etrc1 f optid ef tyargs al k e le m vargs t vres m',
    let ne1 := (ne + (length etrc1))%nat in  
    eval_exprlist e le m tid ne ne1 al tyargs etrc1 vargs ->
    external_call ef ge vargs m t vres m' ->
    thread_step (TState tid ne etrc f (Sbuiltin optid ef tyargs al) k e le m)
         t  (TState tid ne1 (etrc ++ etrc1) f Sskip k e (set_opttemp optid vres le) m')

  | step_seq:  forall tid ne etrc f s1 s2 k e le m,
    thread_step (TState tid ne etrc f (Ssequence s1 s2) k e le m)
        E0 (TState tid ne etrc f s1 (Kseq s2 k) e le m)
  
  | step_skip_seq: forall tid ne etrc f s k e le m,
    thread_step (TState tid ne etrc f Sskip (Kseq s k) e le m)
        E0 (TState tid ne etrc f s k e le m)
  
  | step_continue_seq: forall tid ne etrc f s k e le m,
    thread_step (TState tid ne etrc f Scontinue (Kseq s k) e le m)
        E0 (TState tid ne etrc f Scontinue k e le m)
  
  | step_break_seq: forall tid ne etrc f s k e le m,
    thread_step (TState tid ne etrc f Sbreak (Kseq s k) e le m)
        E0 (TState tid ne etrc f Sbreak k e le m)

  | step_ifthenelse:  forall tid ne etrc etrc1 f a s1 s2 k e le m v1 b,
    let ne1 := (ne + (length etrc1))%nat in 
    eval_expr e le m tid ne ne1 a etrc1 v1 ->
    bool_val v1 (typeof a) m = Some b ->
    thread_step (TState tid ne etrc f (Sifthenelse a s1 s2) k e le m)
        E0 (TState tid ne1 (etrc ++ etrc1) f (if b then s1 else s2) k e le m)

  | step_loop: forall tid ne etrc f s1 s2 k e le m,
    thread_step (TState tid ne etrc f (Sloop s1 s2) k e le m)
        E0 (TState tid ne etrc f s1 (Kloop1 s1 s2 k) e le m)
  
  | step_skip_or_continue_loop1:  forall tid ne etrc f s1 s2 k e le m x,
    x = Sskip \/ x = Scontinue ->
    thread_step (TState tid ne etrc f x (Kloop1 s1 s2 k) e le m)
    E0 (TState tid ne etrc f s2 (Kloop2 s1 s2 k) e le m)
  
  | step_break_loop1: forall tid ne etrc f s1 s2 k e le m,
    thread_step (TState tid ne etrc f Sbreak (Kloop1 s1 s2 k) e le m)
        E0 (TState tid ne etrc f Sskip k e le m)
  
  | step_skip_loop2: forall tid ne etrc f s1 s2 k e le m,
    thread_step (TState tid ne etrc f Sskip (Kloop2 s1 s2 k) e le m)
        E0 (TState tid ne etrc f (Sloop s1 s2) k e le m)
  
  | step_break_loop2: forall tid ne etrc f s1 s2 k e le m,
    thread_step (TState tid ne etrc f Sbreak (Kloop2 s1 s2 k) e le m)
        E0 (TState tid ne etrc f Sskip k e le m)

  | step_return_0: forall tid ne etrc f k e le m m',
    Mem.free_list m (blocks_of_env e) = Some m' ->
    thread_step (TState tid ne etrc f (Sreturn None) k e le m)
        E0 (TReturnstate tid ne etrc Vundef (call_cont k) m')
  
  | step_return_1: forall tid ne etrc etrc1 f a k e le m v v' m',
      let ne1 := (ne + (length etrc1))%nat in 
      eval_expr e le m tid ne ne1 a etrc1 v ->
      sem_cast v (typeof a) f.(fn_return) m = Some v' ->
      Mem.free_list m (blocks_of_env e) = Some m' ->
    thread_step (TState tid ne etrc f (Sreturn (Some a)) k e le m)
        E0 (TReturnstate tid ne1 (etrc ++ etrc1) v' (call_cont k) m')
  
  | step_skip_call: forall tid ne etrc f k e le m m',
    is_call_cont k ->
    Mem.free_list m (blocks_of_env e) = Some m' ->
    thread_step (TState  tid ne etrc f Sskip k e le m)
        E0 (TReturnstate tid ne etrc Vundef k m')

  | step_switch: forall tid ne etrc etrc1 f a sl k e le m v n,
    let ne1 := (ne + length etrc1)%nat in  
    eval_expr e le m tid ne ne1 a etrc1 v ->
    sem_switch_arg v (typeof a) = Some n ->
    thread_step (TState tid ne etrc f (Sswitch a sl) k e le m)
        E0 (TState tid ne1 (etrc ++ etrc1) f (seq_of_labeled_statement (select_switch n sl)) (Kswitch k) e le m)
  
  | step_skip_break_switch: forall tid ne etrc f x k e le m,
      x = Sskip \/ x = Sbreak ->
    thread_step (TState tid ne etrc f x (Kswitch k) e le m)
        E0 (TState tid ne etrc f Sskip k e le m)
  
  | step_continue_switch: forall tid ne etrc f k e le m,
    thread_step (TState tid ne etrc f Scontinue (Kswitch k) e le m)
        E0 (TState tid ne etrc f Scontinue k e le m)

  | step_label: forall tid ne etrc f lbl s k e le m,
    thread_step (TState tid ne etrc f (Slabel lbl s) k e le m)
        E0 (TState tid ne etrc f s k e le m)

  | step_goto: forall tid ne etrc f lbl k e le m s' k',
      find_label lbl f.(fn_body) (call_cont k) = Some (s', k') ->
    thread_step (TState tid ne etrc f (Sgoto lbl) k e le m)
        E0 (TState tid ne etrc f s' k' e le m)

  | step_internal_function: forall tid ne etrc f vargs k m e le m1,
    function_entry f vargs m e le m1 ->
    thread_step (TCallstate tid ne etrc (Internal f) vargs k m)
        E0 (TState tid ne etrc f f.(fn_body) k e le m1)

  | step_external_function: forall tid ne etrc ef targs tres cconv vargs k m vres t m',
      external_call ef ge vargs m t vres m' ->
    thread_step (TCallstate tid ne etrc (External ef targs tres cconv) vargs k m)
         t (TReturnstate tid ne etrc vres k m')

  | step_returnstate: forall tid ne etrc v optid f e le k m,
    thread_step (TReturnstate tid ne etrc v (Kcall optid f e le k) m)
        E0 (TState tid ne etrc f Sskip k e (set_opttemp optid v le) m).


(** ** Thread-wise semantics *)

Inductive initial_thread_state (p:program): thread_state -> Prop := 
  | initial_thread_state_intro: forall tid b f m0,
      let ge := Genv.globalenv p in
      Genv.init_mem p = Some m0 ->
      Genv.find_symbol ge p.(prog_main) = Some b ->
      Genv.find_funct_ptr ge b = Some f ->
      type_of_fundef f = Tfunction nil type_int32s cc_default -> 
      initial_thread_state p (TCallstate tid 0 EE0 f nil Kstop m0). 

Inductive final_thread_state: thread_state -> int -> Prop :=
  | final_thread_state_intro: forall tid ne etrc r m, 
      final_thread_state (TReturnstate tid ne etrc (Vint r) Kstop m) r. 


Lemma threadwise_semantics_receptive: 
  forall t1 t2 ts ts1, 
    match_traces ge t1 t2 ->
      thread_step ts t1 ts1 -> 
        exists ts2, thread_step ts t2 ts2.  
Proof. 
  intros.             
  assert (t1 = E0 -> exists ts2, thread_step ts t2 ts2).  
    intros. subst. inv H. exists ts1.  auto. 
  inversion H0; subst; auto. 
    -- exploit external_call_receptive; eauto.  intros [vres2 [m2 EC2]]. 
       econstructor; econstructor; eauto. 
    -- exploit external_call_receptive; eauto. intros [vres2 [m2 EC2]]. 
    exists (TReturnstate tid ne etrc vres2 k m2). econstructor; eauto.
Qed. 

(** ** Whole-program semantics *)
(* Record State := mkState {
  Sthreads : PTree.t thread_state;
  Sexec : Execution.execution
}.

Inductive step: State -> trace -> State -> Prop :=
  | exec_step_thread:
    forall tid s1 t etrc s2 ts1 ts2,
    Some ts1 = PTree.get tid s1.(Sthreads) ->
    Some ts2 = PTree.get tid s2.(Sthreads) ->
    thread_step ts1 t etrc ts2 ->
    s2.(Sexec) = add_events s1.(Sexec) etrc ->
    step s1 t s2
. *)

(** Execution of whole programs are described as sequences of transitions
  from an initial state to a final state.  An initial state is a [Callstate]
  corresponding to the invocation of the ``main'' function of the program
  without arguments and with an empty continuation. *)

Definition initial_execution : Execution.execution :=
  {| acts_set := ∅;
     threads_set := ∅;
     lab := fun _ => Events.Afence Events.Orlx;
     rmw := ∅₂;
     data := ∅₂;
     addr := ∅₂;
     ctrl := ∅₂;
     rmw_dep := ∅₂;
     rf := ∅₂;
     co := ∅₂;
  |}.

(* Inductive initial_state (p: program): State -> Prop :=
  | initial_state_intro: forall b f m0,
      let ge := Genv.globalenv p in
      Genv.init_mem p = Some m0 ->
      Genv.find_symbol ge p.(prog_main) = Some b ->
      Genv.find_funct_ptr ge b = Some f ->
      type_of_fundef f = Tfunction nil type_int32s cc_default ->
      let ts0 := (TCallstate xH 0 f nil Kstop m0) in 
      let thread_tree := PTree.set xH ts0 (PTree.empty thread_state) in 
      initial_state p (mkState thread_tree initial_execution).

(** A final state is a [Returnstate] with an empty continuation. *)

Inductive final_state: State -> int -> Prop :=
  | final_state_intro: forall ne r m ts exec,
      PTree.get xH ts = Some (TReturnstate xH ne (Vint r) Kstop m) -> 
      final_state (mkState ts exec) r.  *)

End SEMANTICS.

(** The two semantics for function parameters.  First, parameters as local variables. *)

Inductive function_entry1 (ge: genv) (f: function) (vargs: list val) (m: mem) (e: env) (le: temp_env) (m': mem) : Prop :=
  | function_entry1_intro: forall m1,
      list_norepet (var_names f.(fn_params) ++ var_names f.(fn_vars)) ->
      alloc_variables ge empty_env m (f.(fn_params) ++ f.(fn_vars)) e m1 ->
      bind_parameters ge e m1 f.(fn_params) vargs m' ->
      le = create_undef_temps f.(fn_temps) ->
      function_entry1 ge f vargs m e le m'.

Definition threadwise_step1 (ge: genv) := thread_step  ge (function_entry1 ge). 

(* Definition step1 (ge: genv) := step ge (function_entry1 ge).  *)

(** Second, parameters as temporaries. *)

Inductive function_entry2 (ge: genv)  (f: function) (vargs: list val) (m: mem) (e: env) (le: temp_env) (m': mem) : Prop :=
  | function_entry2_intro:
      list_norepet (var_names f.(fn_vars)) ->
      list_norepet (var_names f.(fn_params)) ->
      list_disjoint (var_names f.(fn_params)) (var_names f.(fn_temps)) ->
      alloc_variables ge empty_env m f.(fn_vars) e m' ->
      bind_parameter_temps f.(fn_params) vargs (create_undef_temps f.(fn_temps)) = Some le ->
      function_entry2 ge f vargs m e le m'.

Definition threadwise_step2 (ge: genv) := thread_step  ge (function_entry2 ge). 

(* Definition step2 (ge: genv) := step ge (function_entry2 ge). *)

(** Wrapping up these definitions in two small-step semantics. *)

Definition threadwise_semantics1 (p: program) :=
  let ge := globalenv p in
  Semantics_gen threadwise_step1 (initial_thread_state p) final_thread_state ge ge. 

(* Definition semantics1 (p: program) :=
  let ge := globalenv p in
  Semantics_gen threadwise_step1 (initial_thread_state p) final_state ge ge. *)

Definition threadwise_semantics2 (p: program) :=
  let ge := globalenv p in
  Semantics_gen threadwise_step2 (initial_thread_state p) final_thread_state ge ge. 

(* Definition semantics2 (p: program) :=
  let ge := globalenv p in
  Semantics_gen step2 (initial_state p) final_state ge ge. *)

(** This semantics is receptive to changes in events. *)
Lemma semantics_receptive:
  forall (p: program), receptive (threadwise_semantics1 p).
Proof with eauto. 
  intros. unfold threadwise_semantics1.  
  set (ge := globalenv p). constructor.  simpl. intros. 
(* receptiveness *)
  assert (t1 = E0 -> exists s2, threadwise_step1 ge s t2 s2). 
  intros. subst. inv H0. exists s1; auto. 
  inversion H; subst; eauto.    
  (* builtin *)
  - set (ts :=  (TState tid ne etrc f (Sbuiltin optid ef tyargs al) k e le m)). 
    set (ts1 :=(TState tid ne1 (etrc ++ etrc1) f Sskip k e (set_opttemp optid vres le) m')). 
    unfold threadwise_step1 in H.
    pose proof (threadwise_semantics_receptive ge (function_entry1 ge)  t1 t2 ts ts1 H0 H) as TSR.     
    destruct TSR as [ts2 TSR]. exists ts2. unfold threadwise_step1 . eauto.      
  (* external *) 
  - set (ts := (TCallstate tid ne etrc (External ef targs tres cconv) vargs k m)).  
    set (ts1 :=(TReturnstate tid ne etrc vres k m')).   
    unfold threadwise_step1 in H. 
    pose proof (threadwise_semantics_receptive ge (function_entry1 ge) t1 t2 ts ts1 H0 H) as TSR.
    destruct TSR as [ts2 TSR]. unfold threadwise_step1. exists ts2. eauto.   
  - (* trace length *)
    red; simpl; intros. inv H; simpl; try lia. 
    eapply external_call_trace_length; eauto. 
    eapply external_call_trace_length; eauto. 
Qed.
