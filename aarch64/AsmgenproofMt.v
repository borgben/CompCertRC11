Require Import Coqlib Errors Maps.
Require Import Globalenvs.
Require Import Mach Asm AST.
Require Import Asmgen.
Require Import Datatypes.
From imm Require Import Execution.
From imm Require Import Arm.
From imm Require Import Events.
From hahn Require Import Hahn.

(** Correctness proof using weak memory model **)

Record state {F V : Type} := {
  program: list (ident * globdef F V);
  code_pointer: ident * nat;
  G: execution;
eindex: nat;
  (* regf: RegFile.t; *)
  (* depf: DepsFile.t; *)
  (* ectrl: actid -> Prop; *)
}.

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

Definition init {F V : Type} (program: AST.program F V) :=
  {| program := program.(prog_defs);
     code_pointer := (AST.prog_main program, 0%nat);
     G := init_execution;
     eindex := 0;
     (* regf := RegFile.init; *)
     (* depf := DepsFile.init; *)
     (* ectrl := ∅; *)
   |}.

(* TODO: Figure out why `(snd p) + 1` doesn't like to work here. *)
Definition inc_code_pointer (p: ident * nat) := (fst p, Nat.add (snd p) 1).

Definition prog_def_by_name {F V : Type} (prog : list (ident * globdef F V)) (ident : ident) :=
  find (fun i => AST.ident_eq (fst i) ident) prog.

(* NOTE: There is a standard lib version of this, but the import doesn't work? *)
Definition flatten_opt {A} (x : option (option A)) :=
  match x with
  | Some y => y
  | None => None
  end.

Definition asm_instr_from_s (s : state (F := Asm.fundef) (V := unit)) :=
  flatten_opt (option_map (fun it => match snd it with
                        | Gfun f => match f with
                                    | Internal f => nth_error (Asm.fn_code f) (snd (code_pointer s))
                                    | External _ => None
                                    end
                        | Gvar _ => None
                        end) (prog_def_by_name (program s) (fst (code_pointer s)))).

(* TODO: Proof that all (compilable?) programs can be executed using these semantics? *)
Inductive asm_step (s1 : state (F := Asm.fundef) (V := unit)) (s2 : state (F := Asm.fundef) (V := unit)) : Prop :=
  | ldrw reg addr
      (II : (asm_instr_from_s s1) = Some (Pldrw reg addr))
      (UPC : (code_pointer s2) = (inc_code_pointer (code_pointer s1)))
.

(* TODO: Proof that all (compilable?) programs can be executed using these semantics? *)
Inductive mach_step (s1: state (F := Mach.fundef) (V := unit)) (s2: state (F := Mach.fundef) (V := unit)) : Prop :=

.

Definition asm_program_exec (program: Asm.program) (exec: execution) :=
  exists s,
    asm_step (init program) s /\
    (** TODO: Need some marker that the program has finished executing at this point **)
    (G s) = exec.

Definition mach_program_exec (program: Mach.program) (exec: execution) :=
  exists s,
    mach_step (init program) s /\
    (G s) = exec.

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

Theorem transf_program_correct: forall prog tprog texec, 
  ArmConsistent texec ->
  asm_program_exec tprog texec ->
  transf_program prog = OK tprog ->
  exists exec,
  mach_program_exec prog exec /\
  ArmConsistent exec.
Proof.
  intros.
  unfold Mach.program in prog.
  destruct prog as [prog_defs prog_pubilc prog_main].
  unfold Asm.program in tprog.
  destruct tprog as [tprog_defs tprog_pubilc tprog_main].
  unfold transf_program in H1.
  unfold transform_partial_program in H1.
  unfold transform_partial_program2 in H1.
  simpl in H1.
  (* NOTE: There has to be a way to not repeat the definition here *)
  set (res := transf_globdefs
               (fun (_ : ident) (f : Mach.fundef) => transf_fundef f)
               (fun (_ : ident) (v : unit) => OK v) prog_defs) in *.
  destruct res as [gl' | e] eqn:Hf; simpl in H1; try (discriminate H1).
  inversion H1; subst.
  subst res.
  destruct H1. (* clean up H1 *)


Qed.

End PRESERVATION.
