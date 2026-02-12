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
From imm Require Import Events.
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

(* Definition mach_state := state (F := Mach.fundef) (V := unit) (REG := Mach.regset). *)
Record mach_state := {
  Mprogram: list (ident * globdef Mach.fundef unit);
  Mthread_pcs: list (thread_id * (ident * nat));
  Mg: execution;

  Mnext_ev_id: nat;
(* ectrl: actid -> Prop; *)
  Mregset: Mach.regset;
  Msp: location;
}.

(* Definition asm_state := state (F := Asm.fundef) (V := unit) (REG := Asm.regset). *)
Record asm_state := {
  Aprogram: list (ident * globdef Asm.fundef unit);
  Athread_pcs: list (thread_id * (ident * nat));
  Ag: execution;

  Anext_ev_id: nat;
(* ectrl: actid -> Prop; *)
  Aregset: Asm.regset;
}.

Record state_eq (s1 : mach_state) (s2 : asm_state) := mkStateEq {
  (* Maps event ids from s1 to s2 *)
ACTID_MAPPING: actid -> actid;
  (* All events ins1 map to an event in s2 *)
  MAPPING_COMPL: forall e, s1.(Mg).(acts_set) e -> s2.(Ag).(acts_set) (ACTID_MAPPING e);
  (* All pairs of read and write events in s1 with an rf edge between them, 
     have a matching read and write event in s2 with an rf edge between them,
     where both write events write the same value. *)
  EQUAL: forall r1 w1,
    is_true (is_r (s1.(Mg).(lab)) r1) ->
    is_true (is_w (s1.(Mg).(lab)) w1) ->
    s1.(Mg).(rf) w1 r1 ->
    exists r2 w2,
      ACTID_MAPPING r1 = r2 /\
      ACTID_MAPPING w1 = w2 /\
      is_true (is_r (s2.(Ag).(lab)) r2) /\
      is_true (is_w (s2.(Ag).(lab)) w2) /\
      s2.(Ag).(rf) w2 r2 /\
      val (s1.(Mg).(lab)) w1 = val (s2.(Ag).(lab)) w2;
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
     Mthread_pcs := (tid_init, (program_main, 0%nat)) :: nil;
     Mg := init_execution;

     Mnext_ev_id := 1;
     (* ectrl := ∅; *)
     Mregset := Mach.Regmap.init Vundef;
     Msp := 1%positive;
   |}.

Definition asm_init (program : list (ident * globdef Asm.fundef unit)) (program_main : ident) :=
  {| Aprogram := program;
    (** TODO: tid_init is not the right value here. It is the thread ID for all init events, not an initial thread ID. Need to just define this ourselves. **)
     Athread_pcs := (tid_init, (program_main, 0%nat)) :: nil;
     Ag := init_execution;

     Anext_ev_id := 1;
     (* ectrl := ∅; *)
     Aregset := Asm.Pregmap.init Vundef;
   |}.

Definition add_event G tid ev_id ev_lab := 
  let e := ThreadEvent tid ev_id in
  {| acts_set := eq e ∪₁ G.(acts_set);
     threads_set := G.(threads_set);
     lab := upd G.(lab) e ev_lab;
     rmw := G.(rmw);
     data := G.(data);
     addr := G.(addr);
     ctrl := G.(ctrl);
     rmw_dep := G.(rmw_dep);
     rf := G.(rf);
     co := G.(co);
  |}.

(* TODO: Figure out why `(snd p) + 1` doesn't like to work here. *)
Definition inc_code_pointer (p: ident * nat) := (fst p, Nat.add (snd p) 1).

Fixpoint inc_thread_pc (pcs : list (thread_id * (ident * nat))) (tid : thread_id) :=
  match pcs with
  | nil => None
  | (t, pc) :: pcs => if (tid =? t)%positive
      then Some ((tid, (inc_code_pointer pc)) :: pcs)
      else match (inc_thread_pc pcs tid) with
           | None => None
           | Some pcs => Some ((t, pc) :: pcs)
           end
  end.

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
  | Pstrw reg addr l v
      (L : Zpos l = resolve_addressing s1.(Aregset) addr)
      (V : v = s1.(Aregset) (IR reg))
      (II : instr = Pstrw reg addr)
      (PROG : s1.(Aprogram) = s2.(Aprogram))
      (REGSET : s1.(Aregset) = s2.(Aregset))
      (PC : Some s2.(Athread_pcs) = inc_thread_pc s1.(Athread_pcs) tid)
      (NEXT_EV_ID : s2.(Anext_ev_id) = (s1.(Anext_ev_id) + 1)%nat)
      (* (ECTRL : s2.(ectrl) = s1.(ectrl)) *)
      (* prog[thread_pc[tid]] = instr *)
      (* TODO: Figure out the correct x_mode and mode for these. Might just be this. *)
      (* TODO: Update dependencies, rf, and co. *)
      (UG : s2.(Ag) = add_event s1.(Ag) tid s1.(Anext_ev_id) (Astore Xpln Opln l v))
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
  | Msetstack src ofs type l v
      (L : l = offset_loc s1.(Msp) ofs)
      (V : v = s1.(Mregset) src)
      (II : instr = Msetstack src ofs type)
      (PROG : s1.(Mprogram) = s2.(Mprogram))
      (SPEQ : s1.(Msp) = s2.(Msp))
      (REGSET : s1.(Mregset) = s2.(Mregset))
      (PC : Some s2.(Mthread_pcs) = inc_thread_pc s1.(Mthread_pcs) tid)
      (NEXT_EV_ID : s2.(Mnext_ev_id) = (s1.(Mnext_ev_id) + 1)%nat)
      (* (ECTRL : s2.(ectrl) = s1.(ectrl)) *)
      (* prog[thread_pc[tid]] = instr *)
      (* TODO: Figure out the correct x_mode and mode for these. Might just be this. *)
      (* TODO: Update dependencies, rf, and co. *)
      (UG : s2.(Mg) = add_event s1.(Mg) tid s1.(Mnext_ev_id) (Astore Xpln Opln l v))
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
  (* TODO: This is clearly true, just need to tell coq about that. *)
Admitted.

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
Theorem transl_instr_correct:
  forall tid s1 s1' instrs, ArmConsistent s1.(Ag) /\ ArmConsistent s1'.(Ag) /\ asm_star tid s1 instrs s1' ->
  forall s2, imm_consistent s2.(Mg) /\ StateEq s2 s1 ->
  forall mach_instr f r15_is_parent k, transl_instr f mach_instr r15_is_parent k = OK (instrs ++ k) ->
  exists s2', imm_consistent s2'.(Mg) /\ mach_step tid s2 mach_instr s2' /\ StateEq s2' s1'.
Proof.
intros.
destruct H; destruct H2.
destruct mach_instr; unfold transl_instr in H1.
- (* Mgetstack *)
  shelve.
- (* Msetstack *)
  unfold storeind in H1; destruct t; destruct (preg_of m) eqn:srcEq; try discriminate H1.
  + unfold indexed_memory_access in H1.
    destruct (offset_representable 4 _) in H1.
    * inversion H1.
      change ((Asm.Pstrw i0 (ADimm XSP (Integers.Ptrofs.to_int64 i)) :: nil) ++ k = instrs ++ k) in H5.
      apply app_inv_tail in H5.
      symmetry in H5.
      destruct H3.
      -- discriminate H5.
      -- inversion H5.
         rewrite H7 in *.
         rewrite H8 in *.
         destruct H4.
         ++ destruct H3.
            destruct (inc_thread_pc s2.(Mthread_pcs) tid) as [new_pcs |] eqn:new_pcsEq.
            ** set (l2 := offset_loc s2.(Msp) i).
               set (v2 := s2.(Mregset) m).
               set (s2' := {|
                Mprogram := s2.(Mprogram);
                Mthread_pcs := new_pcs;
                Mg := add_event s2.(Mg) tid s2.(Mnext_ev_id) (Astore Xpln Opln l2 v2);
                Mnext_ev_id := s2.(Mnext_ev_id) + 1;
                Mregset := s2.(Mregset);
                Msp := s2.(Msp);
              |}).
              exists s2'.
              destruct H0.
              split; [|split].
              --- (* imm_consistent s2' *)
                  destruct H0; destruct H4; destruct H6; destruct H9.
                  simpl in *.
                  split; [|split; [|split; [|split]]].
                  +++ (* complete s2' *)
                      unfold complete.
                      (* TODO: Adding a non-read event to the graph doesn't change the
                         set of read events, so this is proven trivially by using
                         the completeness proof of the previous state. Just need
                         to make coq agree with that. *)
                      shelve.
                  +++ (* imm_hb.coherence s2' *)
                      (* TODO: Needs rf edges in graph, which we don't add yet. *)
                      shelve.
                  +++ (* acyc_ext s2' *)
                      unfold acyc_ext.
                      unfold ar.
                      shelve.
                  +++ (* acyclic s2' *)
                      shelve.
                  +++ (* rmw_atomicity s2' *)
                      shelve.
              --- (* mach_step *)
                  apply Msetstack with (src := m) (ofs := i) (type := Tint) (l := l2) (v := v2); auto.
              --- (* StateEq s2' s1' *)
                  destruct H3.
                  destruct x.
                  set (ACTID_MAPPING := upd ACTID_MAPPING0 (ThreadEvent tid (Mnext_ev_id s2)) (ThreadEvent tid (Anext_ev_id s1))).
                  exists. apply mkStateEq with (ACTID_MAPPING := ACTID_MAPPING); try trivial.
                  +++ rewrite UG; simpl.
                      apply upd_is_still_valid; auto.
                  +++ rewrite UG; simpl.
                      subst ACTID_MAPPING.
                      set (ne1 := (ThreadEvent tid (Anext_ev_id s1))).
                      set (ne2 := (ThreadEvent tid (Mnext_ev_id s2))).
                      shelve. (* TODO: Should be easy to prove, just need to think of how. *)
                  +++ trivial.
            ** (* TODO: tid not in threads, needs to be impossible *)
               shelve. 
         ++ (* No coq. Nil does not contain any items. *)
            inversion H1.
            apply (f_equal (@length instruction)) in H10.
            simpl in H10.
            rewrite app_length in H10.
            lia.
    * unfold loadimm64 in H1.
      destruct (is_logical_imm64 _) in H1.
      -- shelve.
      -- unfold loadimm in H1.
         shelve.
  + shelve.
  + shelve.
  + shelve.
  + shelve.
  + shelve.
  + shelve.
- (* Mgetparam *)
  shelve.
- (* Mop *)
  shelve.
- (* Mload *)
  shelve.
  (* unfold transl_load in H1. *)
  (* destruct m. *)
  (* + discriminate H1. *)
  (* + (* Pldrsb *) *)
  (*   shelve. *)
  (* + (* Pldrb *) *)
  (*   shelve. *)
  (* + (* Pldrsh *) *)
  (*   shelve. *)
  (* + (* Pldrh *) *)
  (*   shelve. *)
  (* + (* Pldrw *) *)
  (*   destruct (ireg_of m0) as [rd | ] eqn:H1eq; simpl in H1; try discriminate H1. *)
  (*   unfold transl_addressing in H1. *)
  (*   destruct a; destruct l; try discriminate H1; try destruct l; try discriminate H1; try destruct l; try discriminate H1. *)
  (*   * destruct (ireg_of m) as [r1 | ] eqn:r1eq; simpl in H1; try discriminate H1. *)
  (*     destruct (offset_representable 4 ofs) in H1. *)
  (*     -- inversion H1. *)
  (*        change ((Asm.Pldrw rd (ADimm r1 ofs) :: nil) ++ k = instrs ++ k) in H5. *)
  (*        apply app_inv_tail in H5. *)
  (*        symmetry in H5. *)
  (*        rewrite H5 in *. *)
  (*         *)
  (*        shelve. *)
  (*     -- shelve. *)
  (*   * shelve. *)
  (*   * shelve. *)
  (*   * shelve. *)
  (*   * shelve. *)
  (*   * shelve. *)
  (* + (* Pldrx *) *)
  (*   shelve. *)
  (* + (* Pldrs *) *)
  (*   shelve. *)
  (* + (* Pldrd *) *)
  (*   shelve. *)
  (* + (* Pldrw_a *) *)
  (*   shelve. *)
  (* + (* Pldrx_a *) *)
  (*   shelve. *)
- (* Mstore *)
  shelve.
- (* Mcall *)
  shelve.
- (* Mtailcall *)
  shelve.
- (* Mbuiltin *)
  shelve.
- (* Mlabel *)
  shelve.
- (* Mgoto *)
  shelve.
- (* Mcond *)
  shelve.
- (* Mjumptable *)
  shelve.
- (* Mreturn *)
  shelve.
- (* Mcreatethread *)
  shelve.
- (* Mfence *)
  shelve.
Admitted.

(* rewrite II in *. *)
(* unfold simplified_compile in H1. *)
(* simpl in H1. *)
(* destruct instr' eqn:Hinstr'; try discriminate. *)
(* set (s2' := {| *)
(*   program := s2.(program); *)
(*   code_pointer := s2.(code_pointer); *)
(*   G := s2.(G); *)
(*   eindex := s2.(eindex); *)
(* |}). *)
(* exists s2'. *)
(* split. *)
(* - auto. *)
(* - econstructor; auto. *)

(* Theorem transf_program_correct:  *)

(* Theorem transf_program_correct: forall prog tprog texec,  *)
(*   ArmConsistent texec -> *)
(*   asm_program_exec tprog.(prog_defs) tprog.(prog_main) texec -> *)
(*   transf_program prog = OK tprog -> *)
(*   exists exec, *)
(*   mach_program_exec prog.(prog_defs) prog.(prog_main) exec /\ *)
(*   ArmConsistent exec. *)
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

End PRESERVATION.
