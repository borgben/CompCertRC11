Require Import Coqlib Errors Maps.
Require Import Globalenvs.
Require Import Mach Asm AST.
Require Import Asmgen.
Require Import Datatypes.
Require Import Values.
Require Import Integers.
Require Import ZArith.
From imm Require Import Execution.
From imm Require Import Arm.
From imm Require Import imm.
From imm Require imm_s.
From imm Require Import Events.
From imm Require imm_sToARM.
From hahn Require Import Hahn.

(** Correctness proof using weak memory model **)

(* Record state {F V : Type} {REG : Type} := { *)
(*   program: list (ident * globdef F V); *)
(*   thread_pcs: list (thread_id * (ident * nat)); *)
(*   G: execution; *)
(**)
(*   next_ev_id: nat; *)
(*   (* ectrl: actid -> Prop; *) *)
(*   regset: REG; *)
(* }. *)

Definition per_thread A := list (thread_id * A).
Definition per_thread_init {A} (init : A) := (tid_init, init) :: nil.
Fixpoint for_thread {A : Type} (tid : thread_id) (data : per_thread A) :=
  match data with
  | nil => None
  | (dtid, dd) :: data => if (tid =? dtid)%positive
      then Some dd
      else for_thread tid data
  end.
Fixpoint map_thread {A : Type} (tid : thread_id) (threads : per_thread A) (f : A -> A) :=
  match threads with
  | nil => nil
  | (t, v) :: threads => if (tid =? t)%positive
      then (t, f v) :: threads
      else map_thread tid threads f
  end.

Definition mdepset := Mach.Regmap.t (actid -> Prop).

(* Definition mach_state := state (F := Mach.fundef) (V := unit) (REG := Mach.regset). *)
Record mach_state := {
  Mprogram: list (ident * globdef Mach.fundef unit);
  Mthread_pcs: per_thread (ident * nat);
  Mg: execution;

  Mnext_ev_id: nat;
  Mectrl: per_thread (actid -> Prop);
  Mregset: per_thread Mach.regset;
  Msp: per_thread location;
  Mdepset: per_thread mdepset;
}.

Definition adepset := Asm.Pregmap.t (actid -> Prop).

(* Definition asm_state := state (F := Asm.fundef) (V := unit) (REG := Asm.regset). *)
Record asm_state := {
  Aprogram: list (ident * globdef Asm.fundef unit);
  Athread_pcs: per_thread (ident * nat);
  Ag: execution;

  Anext_ev_id: nat;
  Aectrl: per_thread (actid -> Prop);
  Aregset: per_thread Asm.regset;
  Adepset: per_thread adepset;
}.

Record exec_eq (e1 e2 : execution) := mkExecEq {
  (* Maps event ids from e1 to e2 *)
  ACTID_MAPPING: actid -> actid;
  (* All pairs of read and write events in e1 with an rf edge between them, 
     have a matching read and write event in e2 with an rf edge between them,
     where both write events write the same value. *)
  EQ : forall r1 w1,
    is_true (is_r (e1.(lab)) r1) ->
    is_true (is_w (e1.(lab)) w1) ->
    e1.(rf) w1 r1 ->
    exists r2 w2,
      ACTID_MAPPING r1 = r2 /\
      ACTID_MAPPING w1 = w2 /\
      is_true (is_r (e2.(lab)) r2) /\
      is_true (is_w (e2.(lab)) w2) /\
      e2.(rf) w2 r2 /\
      val (e1.(lab)) w1 = val (e2.(lab)) w2;
}.

Definition ExecEq e1 e2 := exists (EQ : exec_eq e1 e2), True.

Record state_eq (s1 : mach_state) (s2 : asm_state) := mkStateEq {
  (* ACTID_MAPPING: actid -> actid; *)
  EXEC_EQ: exec_eq s1.(Mg) s2.(Ag);
  (* All events ins1 map to an event in s2 *)
  MAPPING_COMPL: forall e, s1.(Mg).(acts_set) e ->
    s2.(Ag).(acts_set) (EXEC_EQ.(ACTID_MAPPING s1.(Mg) s2.(Ag)) e);
      (* NOTE: Might need this*)
      (* All threads exist in both states *)
      (* regsets hold equal values for all registers after mapping from mach to asm *)
      (* - Does that include SP? *)
      (* depssets (not added yet) for each register point to the same event after mapping *)

  (* NOTE: This might be required for some further proofs *)
(* The program for s1 compiles into the program for s2 *)
  (* COMPILES: exists p1 p2, transf_program p1 = OK p2 *)
  (*   /\ p1.(prog_defs) = s1.(program) *)
  (*   /\ p2.(prog_defs) = s2.(program); *)
}.

Definition StateEq s1 s2 := exists (EQ : state_eq s1 s2), True.

Definition init_execution : execution :=
{| acts_set := ∅;
     threads_set := ∅;
     lab := fun _ => Afence Orlx;
     rmw := ∅₂;
     data := ∅₂;
     addr := ∅₂;
     ctrl := ∅₂;
     rmw_dep := ∅₂;
     rf := ∅₂;
     co := ∅₂;
  |}.

Definition mach_init (program : list (ident * globdef Mach.fundef unit)) (program_main : ident) :=
  {| Mprogram := program;
    (** TODO: tid_init is not the right value here. It is the thread ID for all init events, not an initial thread ID. Need to just define this ourselves. **)
     Mthread_pcs := per_thread_init (program_main, 0%nat);
     Mg := init_execution;

     Mnext_ev_id := 1;
     Mectrl := per_thread_init ∅;
     Mregset := per_thread_init (Mach.Regmap.init Vundef);
     Msp := per_thread_init 1%positive;
     Mdepset := per_thread_init (Mach.Regmap.init ∅);
   |}.

Definition asm_init (program : list (ident * globdef Asm.fundef unit)) (program_main : ident) :=
  {| Aprogram := program;
    (** TODO: tid_init is not the right value here. It is the thread ID for all init events, not an initial thread ID. Need to just define this ourselves. **)
     Athread_pcs := (tid_init, (program_main, 0%nat)) :: nil;
     Ag := init_execution;

     Anext_ev_id := 1;
     Aectrl := per_thread_init ∅;
     Aregset := per_thread_init (Asm.Pregmap.init Vundef);
     Adepset := per_thread_init (Asm.Pregmap.init ∅);
   |}.

Definition add_event G tid ev_id ev_lab ddata daddr dctrl drmw_dep drf dco := 
  let e := ThreadEvent tid ev_id in
  {| acts_set := eq e ∪₁ G.(acts_set);
     threads_set := G.(threads_set);
     lab := upd G.(lab) e ev_lab;
     rmw := G.(rmw);
     data := G.(data) ∪ ddata × (eq e);
     addr := G.(addr) ∪ daddr × (eq e);
     ctrl := G.(ctrl) ∪ dctrl × (eq e);
     rmw_dep := G.(rmw_dep) ∪ drmw_dep × (eq e);
     rf := G.(rf) ∪ drf × (eq e);
     co := G.(co) ∪ dco × (eq e);
  |}.

(* TODO: Figure out why `(snd p) + 1` doesn't like to work here. *)
Definition inc_pc (p: ident * nat) := (fst p, Nat.add (snd p) 1).

Definition prog_def_by_name {F V : Type} (prog : list (ident * globdef F V)) (ident : ident) :=
  find (fun i => AST.ident_eq (fst i) ident) prog.

(* NOTE: There is a standard lib version of this, but the import doesn't work? *)
Definition flatten_opt {A} (x : option (option A)) :=
  match x with
  | Some y => y
  | None => None
  end.

(* TODO: Is this correct, or do we need to deal with negative ofs *)
Definition offset_loc (loc : location) (ofs : Ptrofs.int) := 
  match Zpos loc + (Ptrofs.unsigned ofs) with
  | Zpos res => res
  | _ => 1%positive
  end.

Definition val_to_addr (val : Values.val) :=
  match val with
  | Vundef => 1 (* NOTE: Since its undef, this should just be undefined behaviour aka anything goes right? *)
  | Vint i => Int.unsigned i
  | Vlong i => Int64.unsigned i
  | Vfloat f => 1 (* TODO: Floats? *)
  | Vsingle f => 1 (* TODO: Floats? *)
  | Vptr b ofs => 1 (* TODO: This is probably important. How is this resolved in compcert proper?*)
  end.

Definition resolve_addressing (regset : Asm.regset) (addr : Asm.addressing) :=
  match addr with 
  | ADimm base ofs => val_to_addr (regset base) + (Int64.unsigned ofs)
  (* TODO: Other addressing modes *)
  | _ => 1
  end.


(* Definition asm_instr_from_s (s : state (F := Asm.fundef) (V := unit)) := *)
(*   flatten_opt (option_map (fun it => match snd it with *)
(*                         | Gfun f => match f with *)
(*                                     | Internal f => nth_error (Asm.fn_code f) (snd (code_pointer s)) *)
(*                                     | External _ => None *)
(*                                     end *)
(*                         | Gvar _ => None *)
(*                         end) (prog_def_by_name (program s) (fst (code_pointer s)))). *)

Inductive asm_step (tid : thread_id) (s1 : asm_state) (instr : Asm.instruction) (s2 : asm_state) : Prop :=
  | Pstrw reg addr l v regset depset ectrl
      (REGSET : Some regset = (for_thread tid s1.(Aregset)))
      (DEPSET : Some depset = (for_thread tid s1.(Adepset)))
      (ECTRL : Some ectrl = (for_thread tid s1.(Aectrl)))
      (L : Zpos l = resolve_addressing regset addr)
      (V : v = regset (IR reg))
      (II : instr = Pstrw reg addr)
      (PROG : s1.(Aprogram) = s2.(Aprogram))
      (REGSET : s1.(Aregset) = s2.(Aregset))
      (PC : for_thread tid s2.(Athread_pcs) = option_map inc_pc (for_thread tid s1.(Athread_pcs)))
      (NEXT_EV_ID : s2.(Anext_ev_id) = (s1.(Anext_ev_id) + 1)%nat)
      (UECTRL : s2.(Aectrl) = s1.(Aectrl))
      (* prog[thread_pc[tid]] = instr *)
      (UG : s2.(Ag) = add_event s1.(Ag) tid s1.(Anext_ev_id)
        (* TODO: Figure out the correct x_mode and mode for these. Might just be this. *)
        (Astore Xpln Opln l v)
        (depset (IR reg))
        ∅ (* TODO: addr dependencies (s1.(Adepset) addr)*)
        ectrl
        ∅ (* rmw_dep *)
        (* TODO: Update rf and co. *)
        ∅ (* rf *)
        ∅ (* co *)
      )
.

  Inductive asm_star: thread_id -> asm_state -> list (Asm.instruction) -> asm_state -> Prop :=
  | asm_star_refl : forall tid s,
      asm_star tid s nil s
  | asm_star_step : forall tid s1 s2 s3 instr instrs,
      asm_step tid s1 instr s2 ->
      asm_star tid s2 instrs s3 ->
      asm_star tid s1 (instr :: instrs) s3
.

Inductive mach_step (tid : thread_id) (s1: mach_state) (instr : Mach.instruction) (s2: mach_state) : Prop :=
  | Msetstack src ofs type l v regset depset ectrl sp
      (REGSET : Some regset = (for_thread tid s1.(Mregset)))
      (DEPSET : Some depset = (for_thread tid s1.(Mdepset)))
      (ECTRL : Some ectrl = (for_thread tid s1.(Mectrl)))
      (SP : Some sp = for_thread tid s1.(Msp))
      (L : l = offset_loc sp ofs)
      (V : v = regset src)
      (II : instr = Msetstack src ofs type)
      (PROG : s1.(Mprogram) = s2.(Mprogram))
      (SPEQ : s1.(Msp) = s2.(Msp))
      (REGSET : s1.(Mregset) = s2.(Mregset))
      (PC : for_thread tid s2.(Mthread_pcs) = option_map inc_pc (for_thread tid s1.(Mthread_pcs)))
      (NEXT_EV_ID : s2.(Mnext_ev_id) = (s1.(Mnext_ev_id) + 1)%nat)
      (* (ECTRL : s2.(ectrl) = s1.(ectrl)) *)
      (* prog[thread_pc[tid]] = instr *)
      (* TODO: Figure out the correct x_mode and mode for these. Might just be this. *)
      (UG : s2.(Mg) = add_event s1.(Mg) tid s1.(Mnext_ev_id)
        (Astore Xpln Opln l v)
        (depset src)
        ∅ (* TODO: addr dependencies (s1.(Mdepset) addr)*)
        ectrl
        ∅ (* rmw_dep *)
        (* TODO: Update rf and co. *)
        ∅ (* rf *)
        ∅ (* co *)
      )
.

Inductive mach_star: thread_id -> mach_state -> list (Mach.instruction) -> mach_state -> Prop :=
  | mach_star_refl : forall tid s,
      mach_star tid s nil s
  | mach_star_step : forall tid s1 s2 s3 instr instrs,
      mach_step tid s1 instr s2 ->
      mach_star tid s2 instrs s3 ->
      mach_star tid s1 (instr :: instrs) s3
.

(* Definition asm_program_exec (program: list (ident * globdef Asm.fundef unit)) (program_main : ident) (exec: execution) := *)
(*   exists s instrs, *)
(*     asm_star (init program program_main) instrs s /\ *)
(*     (** TODO: Need some marker that the program has finished executing at this point **) *)
(*     (G s) = exec. *)
(**)
(* Definition mach_program_exec (program: list (ident * globdef Mach.fundef unit)) (program_main : ident) (exec: execution) := *)
(*   exists s instrs, *)
(*     mach_star (init program program_main) instrs s /\ *)
(*     (G s) = exec. *)

Section PRESERVATION.

(* Variable prog: Mach.program. *)
(* Variable tprog: Asm.program. *)
(* Variable exec: execution. *)
(* Variable texec: execution. *)
(* Hypothesis TRANSF: transf_program prog = OK tprog. *)
(* Hypothesis exec_for_prog: mach_program_exec prog exec. *)
(* Hypothesis texec_for_tprog: asm_program_exec tprog texec. *)
(* Let ge := Genv.globalenv prog. *)
(* Let tge := Genv.globalenv tprog. *)

  (**
     In smallstep.v the trace binds the source and target executions together. They share
     a trace in their step functions, which constrains both the source and target execution.
  **)

  (**
     For all arm consistent states s1 s1' for program tprog, where there exists a asm_step s1 s1' ->
     For all arm consistent states s2 for program prog, where s1 and s2 match behaviourally ->
     there exists a state s2' for program prog, such that s2' is arm consistent and s1' and s2' match behaviourally.

   **)

(* TODO: I suck at naming things. Improve and search+replace. *)
Theorem upd_is_still_valid : forall G1 G2 mapping, 
    (forall e, G1.(acts_set) e -> G2.(acts_set) (mapping e)) ->
    forall ne1 ne2,
    (forall e, 
      (eq ne1 ∪₁ G1.(acts_set)) e ->
      (eq ne2 ∪₁ G2.(acts_set)) (upd mapping ne1 ne2 e)).
Proof.
  intros G1 G2 mapping H ne1 ne2 e Hunion.
  unfold upd.
  destruct Hunion; basic_solver.
Qed.

Axiom executions_equal : forall ACTID_MAPPING s1 s2, forall r1 w1,
    is_r (lab (Mg s1)) r1 ->
    is_w (lab (Mg s1)) w1 ->
    rf (Mg s1) w1 r1 ->
    exists r2 w2,
      ACTID_MAPPING r1 = r2 /\
      ACTID_MAPPING w1 = w2 /\
      is_r (lab (Ag s2)) r2 /\
      is_w (lab (Ag s2)) w2 /\
      rf (Ag s2) w2 r2 /\ val (lab (Mg s1)) w1 = val (lab (Ag s2)) w2.

(**
 TODO:
   - Add other instructions and their semantics.
   - Use the proof below to show that it holds for whole programs at once.
     + This is basically this:
       * forall s1' instrs, ArmConsistent s1' /\ asm_star (init tprog) instrs s1' ->
       * forall instrs', compile_program instrs' = Ok instrs ->
       * exists s2', ArmConsistent s2' /\ mach_star (init prog) instrs' s2'.
     + This needs us to relate instrs and instrs' to prog and tprog.
     + Also of course needs the behaviour proofs.
**)
(* Theorem transl_instr_correct: *)
(*   forall tid s1 s1' instrs, ArmConsistent s1.(Ag) /\ ArmConsistent s1'.(Ag) /\ asm_star tid s1 instrs s1' -> *)
(*   forall s2, imm_consistent s2.(Mg) /\ StateEq s2 s1 -> *)
(*   forall mach_instr f r15_is_parent k, transl_instr f mach_instr r15_is_parent k = OK (instrs ++ k) -> *)
(*   exists s2', imm_consistent s2'.(Mg) /\ mach_step tid s2 mach_instr s2' /\ StateEq s2' s1'. *)
(* Proof. *)
(* intros. *)
(* destruct H; destruct H2. *)
(* destruct mach_instr; unfold transl_instr in H1. *)
(* - (* Mgetstack *) *)
(*   shelve. *)
(* - (* Msetstack *) *)
(*   unfold storeind in H1; destruct t; destruct (preg_of m) eqn:srcEq; try discriminate H1. *)
(*   + unfold indexed_memory_access in H1. *)
(*     destruct (offset_representable 4 _) in H1. *)
(*     * inversion H1. *)
(*       change ((Asm.Pstrw i0 (ADimm XSP (Integers.Ptrofs.to_int64 i)) :: nil) ++ k = instrs ++ k) in H5. *)
(*       apply app_inv_tail in H5. *)
(*       symmetry in H5. *)
(*       destruct H3. *)
(*       -- discriminate H5. *)
(*       -- inversion H5. *)
(*          rewrite H7 in *. *)
(*          rewrite H8 in *. *)
(*          destruct H4. *)
(*          ++ destruct H3. *)
(*             (* destruct (inc_thread_pc s2.(Mthread_pcs) tid) as [new_pcs |] eqn:new_pcsEq. *) *)
(*             set (msp := for_thread tid s2.(Msp)). *)
(*             destruct msp as [msp|]. *)
(*             ** set (l2 := offset_loc msp i). *)
(*                set (mregset := for_thread tid s2.(Mregset)). *)
(*                --- destruct mregset as [mregset|]. *)
(*                    set (v2 := mregset m). *)
(*                    set (s2' := {| *)
(*                      Mprogram := s2.(Mprogram); *)
(*                      Mthread_pcs := map_thread tid s2.(Mthread_pcs) inc_pc; *)
(*                      Mg := add_event s2.(Mg) tid s2.(Mnext_ev_id) (Astore Xpln Opln l2 v2); *)
(*                      Mnext_ev_id := s2.(Mnext_ev_id) + 1; *)
(*                      Mregset := s2.(Mregset); *)
(*                      Msp := s2.(Msp); *)
(*                    |}). *)
(*                    exists s2'. *)
(*                    destruct H0. *)
(*                    split; [|split]. *)
(*                    +++ (* imm_consistent s2' *) *)
(*                        (* TODO: Consistency can likely be proven at the top level with less issues. *)
(*                                 Instead of doing a full proof at every step, just keep track of the *)
(*                                 things we need to prove at each step, then complete the proof in *)
(*                                 full at the top level. *)
(*                        *) *)
(*                        shelve. *)
(*                        (* destruct H0; destruct H4; destruct H6; destruct H9. *) *)
(*                        (* simpl in *. *) *)
(*                        (* split; [|split; [|split; [|split]]]. *) *)
(*                        (* +++ (* complete s2' *) *) *)
(*                        (*     unfold complete. *) *)
(*                        (*     (* TODO: Adding a non-read event to the graph doesn't change the *) *)
(*                        (*        set of read events, so this is proven trivially by using *) *)
(*                        (*        the completeness proof of the previous state. Just need *) *)
(*                        (*        to make coq agree with that. *) *) *)
(*                        (*     shelve. *) *)
(*                        (* +++ (* imm_hb.coherence s2' *) *) *)
(*                        (*     (* TODO: Needs rf edges in graph, which we don't add yet. *) *) *)
(*                        (*     shelve. *) *)
(*                        (* +++ (* acyc_ext s2' *) *) *)
(*                        (*     unfold acyc_ext. *) *)
(*                        (*     unfold ar. *) *)
(*                        (*     shelve. *) *)
(*                        (* +++ (* acyclic s2' *) *) *)
(*                        (*     shelve. *) *)
(*                        (* +++ (* rmw_atomicity s2' *) *) *)
(*                        (*     shelve. *) *)
(*                    +++ (* mach_step *) *)
(*                        apply Msetstack with (src := m) (ofs := i) (type := Tint) (l := l2) (v := v2); auto. *)
(*                    +++ (* StateEq s2' s1' *) *)
(*                        destruct H3. *)
(*                        destruct x. *)
(*                        destruct EXEC_EQ0. *)
(*                        set (ACTID_MAPPING := upd ACTID_MAPPING0 (ThreadEvent tid (Mnext_ev_id s2)) (ThreadEvent tid (Anext_ev_id s1))). *)
(*                        (* TODO: Needs actual proof, instead of axiom *) *)
(*                        set (EQ := executions_equal ACTID_MAPPING s2' s). *)
(*                        set (EXEC_EQ := mkExecEq s2'.(Mg) s.(Ag) ACTID_MAPPING EQ). *)
(*                        exists. *)
(*                        apply mkStateEq with (EXEC_EQ := EXEC_EQ). *)
(*                        *** simpl. *)
(*                            rewrite UG. *)
(*                            simpl. *)
(*                            apply upd_is_still_valid; auto. *)
(*                        *** trivial. *)
(*             ** (* TODO: tid not in threads, needs to be impossible *) *)
(*                shelve.  *)
(*          ++ (* No coq. Nil does not contain any items. *) *)
(*             inversion H1. *)
(*             apply (f_equal (@length instruction)) in H10. *)
(*             simpl in H10. *)
(*             rewrite app_length in H10. *)
(*             lia. *)
(*     * unfold loadimm64 in H1. *)
(*       destruct (is_logical_imm64 _) in H1. *)
(*       -- shelve. *)
(*       -- unfold loadimm in H1. *)
(*          shelve. *)
(*   + shelve. *)
(*   + shelve. *)
(*   + shelve. *)
(*   + shelve. *)
(*   + shelve. *)
(*   + shelve. *)
(* - (* Mgetparam *) *)
(*   shelve. *)
(* - (* Mop *) *)
(*   shelve. *)
(* - (* Mload *) *)
(*   shelve. *)
(*   (* unfold transl_load in H1. *) *)
(*   (* destruct m. *) *)
(*   (* + discriminate H1. *) *)
(*   (* + (* Pldrsb *) *) *)
(*   (*   shelve. *) *)
(*   (* + (* Pldrb *) *) *)
(*   (*   shelve. *) *)
(*   (* + (* Pldrsh *) *) *)
(*   (*   shelve. *) *)
(*   (* + (* Pldrh *) *) *)
(*   (*   shelve. *) *)
(*   (* + (* Pldrw *) *) *)
(*   (*   destruct (ireg_of m0) as [rd | ] eqn:H1eq; simpl in H1; try discriminate H1. *) *)
(*   (*   unfold transl_addressing in H1. *) *)
(*   (*   destruct a; destruct l; try discriminate H1; try destruct l; try discriminate H1; try destruct l; try discriminate H1. *) *)
(*   (*   * destruct (ireg_of m) as [r1 | ] eqn:r1eq; simpl in H1; try discriminate H1. *) *)
(*   (*     destruct (offset_representable 4 ofs) in H1. *) *)
(*   (*     -- inversion H1. *) *)
(*   (*        change ((Asm.Pldrw rd (ADimm r1 ofs) :: nil) ++ k = instrs ++ k) in H5. *) *)
(*   (*        apply app_inv_tail in H5. *) *)
(*   (*        symmetry in H5. *) *)
(*   (*        rewrite H5 in *. *) *)
(*   (*         *) *)
(*   (*        shelve. *) *)
(*   (*     -- shelve. *) *)
(*   (*   * shelve. *) *)
(*   (*   * shelve. *) *)
(*   (*   * shelve. *) *)
(*   (*   * shelve. *) *)
(*   (*   * shelve. *) *)
(*   (* + (* Pldrx *) *) *)
(*   (*   shelve. *) *)
(*   (* + (* Pldrs *) *) *)
(*   (*   shelve. *) *)
(*   (* + (* Pldrd *) *) *)
(*   (*   shelve. *) *)
(*   (* + (* Pldrw_a *) *) *)
(*   (*   shelve. *) *)
(*   (* + (* Pldrx_a *) *) *)
(*   (*   shelve. *) *)
(* - (* Mstore *) *)
(*   shelve. *)
(* - (* Mcall *) *)
(*   shelve. *)
(* - (* Mtailcall *) *)
(*   shelve. *)
(* - (* Mbuiltin *) *)
(*   shelve. *)
(* - (* Mlabel *) *)
(*   shelve. *)
(* - (* Mgoto *) *)
(*   shelve. *)
(* - (* Mcond *) *)
(*   shelve. *)
(* - (* Mjumptable *) *)
(*   shelve. *)
(* - (* Mreturn *) *)
(*   shelve. *)
(* - (* Mcreatethread *) *)
(*   shelve. *)
(* - (* Mfence *) *)
(*   shelve. *)
(* Admitted. *)

(*
Theorem transl_instr_correct:
  forall tid s1 s1' instrs, ArmConsistent s1.(Ag) /\ ArmConsistent s1'.(Ag) /\ asm_star tid s1 instrs s1' ->
  forall s2, imm_consistent s2.(Mg) /\ StateEq s2 s1 ->
  forall mach_instr f r15_is_parent k, transl_instr f mach_instr r15_is_parent k = OK (instrs ++ k) ->
  exists s2', imm_consistent s2'.(Mg) /\ mach_step tid s2 mach_instr s2' /\ StateEq s2' s1'.
*)

(* Theorem transf_program_correct: forall prog tprog texec, *)
(*   transf_program prog = OK tprog -> *)
(*   exists exec, *)
(*   imm_consistent exec /\ ExecEq exec texec. *)
(* Proof. *)
(* Admitted. *)
(* Proof. *)
(*   intros. *)
(*   unfold Mach.program in prog. *)
(*   destruct prog as [prog_defs prog_pubilc prog_main]. *)
(*   unfold Asm.program in tprog. *)
(*   destruct tprog as [tprog_defs tprog_pubilc tprog_main]. *)
(*   unfold transf_program in H1. *)
(*   unfold transform_partial_program in H1. *)
(*   unfold transform_partial_program2 in H1. *)
(*   simpl in H1. *)
(*   (* NOTE: There has to be a way to not repeat the definition here *) *)
(*   set (res := transf_globdefs *)
(*                (fun (_ : ident) (f : Mach.fundef) => transf_fundef f) *)
(*                (fun (_ : ident) (v : unit) => OK v) prog_defs) in *. *)
(*   destruct res as [gl' | e] eqn:Hf; simpl in H1; try (discriminate H1). *)
(*   inversion H1; subst. *)
(*   subst res. *)
(*   destruct H1. (* clean up H1 *) *)
(*   apply transf_globdefs_correct with (tprog_defs := tprog_defs) (tprog_main := tprog_main) (texec := texec); auto. *)
(* Qed. *)

   (*
      NOTE:
      - in aarch64/Asmgenproof.v:53 functions_transl, there is a proof that a function in prog
        corresponds to the compilation of that function in tprog.
      - Using this, we can run the simulated execution and build any proofs we need over the
        transf_function function, which has a linear set of instructions to execute.
      - Combining this with a way to step threads one by one (already done by varying tid in
        *_step), we can fully simulate multi threaded execution without issues.
   *)

Theorem transf_program_correct: forall prog tprog exec,
  transf_program prog = OK tprog ->
  ArmConsistent exec ->
  exists sc, imm_s.imm_consistent exec sc.
Proof.
  intros.
  exists ∅₂.
  apply imm_sToARM.IMM_s_consistent.
  - (* Hypothesis RMW_DEPS : rmw ⊆ ctrl ∪ data. *)
    (* All RMW deps also introduce matching ctrl or data dependency edges. *)
    (* TODO: Should be provable from the semantics of our program execution. *)
    shelve.
  - (* Hypothesis W_EX_ACQ_SB : ⦗W_ex_acq⦘ ⨾ sb ⊆ sb ⨾ ⦗F^ld⦘ ⨾  sb^?. *)
    (* Strong exclusive writes need to be followed by an ld fence directly *)
    (* TODO: Should be provable from the semantics of our program execution. We can show that, 
             the compile function will never output a exclusive write without also outputting an
             ld fence right after *)
    shelve.
  - (* Hypothesis DEPS_RMW_SB : rmw_dep ⨾ sb ⊆ ctrl. *)
    (* Any read that is a data dependency for an exclusive read for a CAS, 
       also has a ctrl edge to all following events. *)
    (* TODO: Not sure how to prove this. Might just be as simple as adding
             it into the ctrlset when evaluating the CAS in the semantics?
             Can't really do that maybe as that would be changing the semantics,
             but maybe its just correct in the semantics, need to check with
             ARM manual. *)
    shelve.
  - (* Hypothesis REX_IN_RMW_CTRL : ⦗R_ex⦘ ⨾ sb ⊆ ctrl. *)
    (* Any exclusive read has a ctrl edge to all following events. *)
    (* TODO: Same as above. Can we just add it into the ctrlset in the semantics? *)
    shelve.
  - auto.
  - (* (NOSC : E ∩₁ F ∩₁ Sc ⊆₁ ∅) *)
    (* There are no SC Fences ? I think? *)
    (* TODO: Prove from the language semantics + compiler never outputting instructions matching
             those. *)
    shelve.
Admitted.

End PRESERVATION.
