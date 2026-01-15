Require Import Coqlib Errors Maps.
Require Import Globalenvs.
Require Import Mach Asm AST.
Require Import Asmgen.
From imm Require Import Execution.
From imm Require Import Arm.
From imm Require Import Events.
From hahn Require Import Hahn.

(** Correctness proof using weak memory model **)

Record state {F V : Type} := {
  program: AST.program F V;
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
  {| program := program;
     code_pointer := (AST.prog_main program, 0%nat);
     G := init_execution;
     eindex := 0;
     (* regf := RegFile.init; *)
     (* depf := DepsFile.init; *)
     (* ectrl := ∅; *)
   |}.

(* TODO: Figure out why `(snd p) + 1` doesn't like to work here. *)
Definition inc_code_pointer (p: ident * nat) := (fst p, Nat.add (snd p) 1).


(* TODO: Proof that all (compilable?) programs can be executed using these semantics? *)
Inductive asm_step (s1 : state (F := Asm.fundef) (V := unit)) (s2 : state (F := Asm.fundef) (V := unit)) (instr : Asm.instruction) : Prop :=

.

(* TODO: Proof that all (compilable?) programs can be executed using these semantics? *)
Inductive mach_step (s1: state (F := Mach.fundef) (V := unit)) (s2: state (F := Mach.fundef) (V := unit)) (instr: Mach.instruction) : Prop :=

.

Definition asm_program_exec (program: Asm.program) (exec: execution) :=
  exists s instr,
    asm_step (init program) s instr /\
    (G s) = exec.

Definition mach_program_exec (program: Mach.program) (exec: execution) :=
  exists s instr,
    mach_step (init program) s instr /\
    (G s) = exec.

Section PRESERVATION.

Variable prog: Mach.program.
Variable tprog: Asm.program.
Variable exec: execution.
Variable texec: execution.
Hypothesis TRANSF: transf_program prog = Errors.OK tprog.
Hypothesis exec_for_prog: mach_program_exec prog exec.
Hypothesis texec_for_tprog: asm_program_exec tprog texec.
(* Let ge := Genv.globalenv prog. *)
(* Let tge := Genv.globalenv tprog. *)

Theorem transf_program_correct: ArmConsistent exec -> ArmConsistent texec.
Proof.
  intros.
  destruct texec_for_tprog; destruct H0; destruct H0.
  induction H0.
Qed.

End PRESERVATION.
