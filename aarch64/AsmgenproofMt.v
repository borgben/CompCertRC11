Require Import Coqlib Errors Maps.
Require Import Globalenvs.
Require Import Mach Asm AST.
Require Import Asmgen.
Require Import Datatypes.
Require Import Values.
Require Import Integers.
Require Import ZArith.
Require Import Memory.
Require Import Events.
From imm Require Import Execution.
From imm Require Import Arm.
From imm Require Import imm.
From imm Require imm_s.
From imm Require Import Events.
From imm Require imm_sToARM.
From hahn Require Import Hahn.

(** Correctness proof using weak memory model **)

(* Definition per_thread A := list (thread_id * A). *)
(* (* TODO: tid_init is WRONG here, not the correct tid for the initial program thread, *)
(*          should be a different value. *) *)
(* Definition per_thread_init {A} (init : A) := (tid_init, init) :: nil. *)
(* Fixpoint for_thread {A : Type} (tid : thread_id) (data : per_thread A) := *)
(*   match data with *)
(*   | nil => None *)
(*   | (dtid, dd) :: data => if (tid =? dtid)%positive *)
(*       then Some dd *)
(*       else for_thread tid data *)
(*   end. *)
(* Fixpoint map_thread {A : Type} (tid : thread_id) (threads : per_thread A) (f : A -> A) := *)
(*   match threads with *)
(*   | nil => nil *)
(*   | (t, v) :: threads => if (tid =? t)%positive *)
(*       then (t, f v) :: threads *)
(*       else map_thread tid threads f *)
(*   end. *)

(* Definition mdepset := Mach.Regmap.t (actid -> Prop). *)
(**)
(* Inductive mach_thread_state: Type := *)
(*   | MTState: forall *)
(*       (stack: list Mach.stackframe) *)
(*       (f: block) *)
(*       (sp: Values.val) *)
(*       (c: Mach.code) *)
(*       (rs: Mach.regset) *)
(*       (m: mem) *)
(*       (ectrl: actid -> Prop) *)
(*       (depset: mdepset), *)
(*       mach_thread_state *)
(* . *)
(**)
(* (* Definition mach_state := state (F := Mach.fundef) (V := unit) (REG := Mach.regset). *) *)
(* Record mach_state := { *)
(*   Mprogram: list (ident * globdef Mach.fundef unit); *)
(*   Mthread_states: per_thread mach_thread_state; *)
(**)
(*   Mg: execution; *)
(*   Mnext_ev_id: nat; *)
(* }. *)

(* Definition adepset := Asm.Pregmap.t (actid -> Prop). *)
(**)
(* Record asm_thread_state : Type := mkATState{ *)
(*       Ars: Asm.regset; *)
(*       Amem: mem; *)
(*       Aectrl: actid -> Prop; *)
(*       Adepset: adepset; *)
(* }. *)

(* Definition init_asm_thread_state (prog: Asm.program) :=  *)
(*   let ge := Genv.globalenv prog in *)
(*   let rs0 := *)
(*     (Pregmap.init Vundef) *)
(*     # Asm.PC <- (Genv.symbol_address ge prog.(prog_main) Ptrofs.zero) *)
(*     # Asm.X30 (* return address register*) <- Vnullptr *)
(*     # Asm.SP <- Vnullptr in *)
(*   ATState rs0. *)

(* Definition asm_state := state (F := Asm.fundef) (V := unit) (REG := Asm.regset). *)
(* Record asm_state := { *)
(*   Athread_states: per_thread asm_thread_state; *)
(**)
(*   Ag: execution; *)
(*   Anext_ev_id: nat; *)
(* }. *)
(**)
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

(* Definition mach_init (program : list (ident * globdef Mach.fundef unit)) (program_main : ident) := *)
(*   {| Mprogram := program; *)
(*      Mthread_pcs := per_thread_init (program_main, 0%nat); *)
(*      Mg := init_execution; *)
(**)
(*      Mnext_ev_id := 1; *)
(*      Mectrl := per_thread_init ∅; *)
(*      Mregset := per_thread_init (Mach.Regmap.init Vundef); *)
(*      Msp := per_thread_init 1%positive; *)
(*      Mdepset := per_thread_init (Mach.Regmap.init ∅); *)
(*    |}. *)

(* Definition asm_init (prog : Asm.program) := *)
(*   {|  *)
(*     Athread_states := per_thread_init  *)
(*      Ag := init_execution; *)
(*      Anext_ev_id := 1; *)
(*    |}. *)

(* TODO: Figure out why `(snd p) + 1` doesn't like to work here. *)
(* Definition inc_pc (p: ident * nat) := (fst p, Nat.add (snd p) 1). *)
(**)
(* Definition prog_def_by_name {F V : Type} (prog : list (ident * globdef F V)) (ident : ident) := *)
(*   find (fun i => AST.ident_eq (fst i) ident) prog. *)
(**)
(* (* NOTE: There is a standard lib version of this, but the import doesn't work? *) *)
(* Definition flatten_opt {A} (x : option (option A)) := *)
(*   match x with *)
(*   | Some y => y *)
(*   | None => None *)
(*   end. *)
(**)
(* (* TODO: Is this correct, or do we need to deal with negative ofs *) *)
(* Definition offset_loc (loc : location) (ofs : Ptrofs.int) :=  *)
(*   match Zpos loc + (Ptrofs.unsigned ofs) with *)
(*   | Zpos res => res *)
(*   | _ => 1%positive *)
(*   end. *)
(**)
(* Definition val_to_addr (val : Values.val) := *)
(*   match val with *)
(*   | Vundef => 1 (* NOTE: Since its undef, this should just be undefined behaviour aka anything goes right? *) *)
(*   | Vint i => Int.unsigned i *)
(*   | Vlong i => Int64.unsigned i *)
(*   | Vfloat f => 1 (* TODO: Floats? *) *)
(*   | Vsingle f => 1 (* TODO: Floats? *) *)
(*   | Vptr b ofs => 1 (* TODO: This is probably important. How is this resolved in compcert proper?*) *)
(*   end. *)
(**)
(* Definition resolve_addressing (regset : Asm.regset) (addr : Asm.addressing) := *)
(*   match addr with  *)
(*   | ADimm base ofs => val_to_addr (regset base) + (Int64.unsigned ofs) *)
(*   (* TODO: Other addressing modes *) *)
(*   | _ => 1 *)
(*   end. *)

(* Section SEMENTICS_ASM. *)
(* Variable ge: genv. *)

(* Inductive asm_outcome: Type := *)
(*   | ANext  *)
(*       (thread_state : asm_thread_state) *)
(*       (exec : execution) *)
(*       (next_ev_id : nat): asm_outcome *)
(*   | AStuck: asm_outcome. *)

(* Definition exec_load (chunk: memory_chunk) (transf: Values.val -> Values.val) *)
(*                      (a: addressing) (r: preg) (thread_state: asm_thread_state) *)
(*                      (exec: execution) (next_ev_id: nat) (tid: thread_id) := *)
(*   let loc := (eval_addressing ge a thread_state.(Ars)) *)
(*   in *)
(*   match loc with *)
(*   | Vptr b ofs => match Mem.load chunk thread_state.(Amem) b (Ptrofs.unsigned ofs) with *)
(*                   | None => AStuck *)
(*                   | Some v => let v := transf v *)
(*                               in ANext (mkATState *)
(*                                 (nextinstr (thread_state.(Ars)#r <- v)) *)
(*                                 thread_state.(Amem) *)
(*                                 thread_state.(Aectrl) *)
(*                                 thread_state.(Adepset) *)
(*                               ) (add_event exec tid next_ev_id *)
(*                                 (* TODO: Address is hardcoded to 1 right now, need to *)
(*                                    use block b with offset ofs for this to be correct. *) *)
(*                                 (Aload false Opln 1%positive v) *)
(*                                 ∅ (* data *) *)
(*                                 ∅ (* addr *) *)
(*                                 thread_state.(Aectrl) (* ctrl*) *)
(*                                 ∅ (* rmw_dep *) *)
(*                                 (* TODO: Insert rf and co edges to other events here? *)
(*                                          Or do this later globally? *) *)
(*                                 ∅ (* rf *) *)
(*                                 ∅ (* co *) *)
(*                               ) *)
(*                               (* We have added one event, so increment the next event index by one. *) *)
(*                               (next_ev_id + 1)%nat *)
(*                   end *)
(*   | _ => AStuck *)
      (* (UG : s2.(Ag) = add_event s1.(Ag) tid s1.(Anext_ev_id) *)
      (*   (* TODO: Figure out the correct x_mode and mode for these. Might just be this. *) *)
      (*   (Astore Xpln Opln l v) *)
      (*   (depset (IR reg)) *)
      (*   ∅ (* TODO: addr dependencies (s1.(Adepset) addr)*) *)
      (*   ectrl *)
      (*   ∅ (* rmw_dep *) *)
      (*   (* TODO: Update rf and co. *) *)
      (*   ∅ (* rf *) *)
      (*   ∅ (* co *) *)
      (* ) *)
  (* end. *)

(* Definition exec_instr  *)
(*   (f: function) *)
(*   (i: instruction) *)
(*   (thread_state: asm_thread_state) *)
(*   (exec: execution) (next_ev_id : nat) (tid: thread_id) : asm_outcome := *)
(*   match i with *)
(*   | Plabel lbl => ANext (mkATState  *)
(*                           (Asm.nextinstr thread_state.(Ars)) *)
(*                           thread_state.(Amem) *)
(*                           thread_state.(Aectrl) *)
(*                           thread_state.(Adepset) *)
(*                         ) exec next_ev_id *)
(*   | _ => AStuck *)
(*   end. *)

(* Inductive asm_step (tid : thread_id) (s1 : asm_state) (s2 : asm_state) : Prop := *)
(*   (* *)
(*   | exec_step_internal: *)
(*       forall b ofs f i rs m rs' m', *)
(*       rs PC = Vptr b ofs -> *)
(*       Genv.find_funct_ptr ge b = Some (Internal f) -> *)
(*       find_instr (Ptrofs.unsigned ofs) f.(fn_code) = Some i -> *)
(*       exec_instr f i rs m = Next rs' m' -> *)
(*       step (State rs m) E0 (State rs' m') *)
(*   *) *)
(*   | asm_step_internal s1ts s2ts b ofs f i *)
(*       (S1TS : Some s1ts = for_thread tid s1.(Athread_states)) *)
(*       (S2TS : Some s2ts = for_thread tid s2.(Athread_states)) *)
(*       (PC : s1ts.(Ars) PC = Vptr b ofs) *)
(*       (FUNCT :  Genv.find_funct_ptr ge b = Some (Internal f)) *)
(*       (II : Asm.find_instr (Ptrofs.unsigned ofs) f.(fn_code) = Some i) *)
(*       (EXEC_II : exec_instr f i s1ts s1.(Ag) s1.(Anext_ev_id) tid = ANext s2ts s2.(Ag) s2.(Anext_ev_id)) *)
(*       (**) *)
(*       (*  *) *)
(*       (* (NEXT_EV_ID : s2.(Anext_ev_id) = (s1.(Anext_ev_id) + 1)%nat) *) *)
(*       (* (UECTRL : s2.(Aectrl) = s1.(Aectrl)) *) *)
(*       (* (* prog[thread_pc[tid]] = instr *) *) *)
(*       (* (UG : s2.(Ag) = add_event s1.(Ag) tid s1.(Anext_ev_id) *) *)
(*       (*   (* TODO: Figure out the correct x_mode and mode for these. Might just be this. *) *) *)
(*       (*   (Astore Xpln Opln l v) *) *)
(*       (*   (depset (IR reg)) *) *)
(*       (*   ∅ (* TODO: addr dependencies (s1.(Adepset) addr)*) *) *)
(*       (*   ectrl *) *)
(*       (*   ∅ (* rmw_dep *) *) *)
(*       (*   (* TODO: Update rf and co. *) *) *)
(*       (*   ∅ (* rf *) *) *)
(*       (*   ∅ (* co *) *) *)
(*       (* ) *) *)
(* . *)
(**)
(*   Inductive asm_star: asm_state -> asm_state -> Prop := *)
(*   | asm_star_refl : forall s, *)
(*       asm_star s s *)
(*   | asm_star_step : forall tid s1 s2 s3, *)
(*       (* Require tid to be in s1's thread set. Might not be required, since asm_step *)
(*          doesn't have a constructor if it isn't in there. *) *)
(*       asm_step tid s1 s2 -> *)
(*       asm_star s2 s3 -> *)
(*       asm_star s1 s3 *)
(* . *)

(* Inductive asm_star: asm_state -> Events.trace -> asm_state -> Prop := *)
(*   | asm_star_refl : forall s, *)
(*       asm_star s Events.E0 s *)
(*   | asm_star_step : forall  *)
(*   . *)

(* End SEMENTICS_ASM. *)

(* Inductive mach_step (tid : thread_id) (s1: mach_state) (instr : Mach.instruction) (s2: mach_state) : Prop := *)
(*   | Msetstack src ofs type l v regset depset ectrl sp *)
(*       (REGSET : Some regset = (for_thread tid s1.(Mregset))) *)
(*       (DEPSET : Some depset = (for_thread tid s1.(Mdepset))) *)
(*       (ECTRL : Some ectrl = (for_thread tid s1.(Mectrl))) *)
(*       (SP : Some sp = for_thread tid s1.(Msp)) *)
(*       (L : l = offset_loc sp ofs) *)
(*       (V : v = regset src) *)
(*       (II : instr = Msetstack src ofs type) *)
(*       (PROG : s1.(Mprogram) = s2.(Mprogram)) *)
(*       (SPEQ : s1.(Msp) = s2.(Msp)) *)
(*       (REGSET : s1.(Mregset) = s2.(Mregset)) *)
(*       (PC : for_thread tid s2.(Mthread_pcs) = option_map inc_pc (for_thread tid s1.(Mthread_pcs))) *)
(*       (NEXT_EV_ID : s2.(Mnext_ev_id) = (s1.(Mnext_ev_id) + 1)%nat) *)
(*       (* (ECTRL : s2.(ectrl) = s1.(ectrl)) *) *)
(*       (* prog[thread_pc[tid]] = instr *) *)
(*       (* TODO: Figure out the correct x_mode and mode for these. Might just be this. *) *)
(*       (UG : s2.(Mg) = add_event s1.(Mg) tid s1.(Mnext_ev_id) *)
(*         (Astore Xpln Opln l v) *)
(*         (depset src) *)
(*         ∅ (* TODO: addr dependencies (s1.(Mdepset) addr)*) *)
(*         ectrl *)
(*         ∅ (* rmw_dep *) *)
(*         (* TODO: Update rf and co. *) *)
(*         ∅ (* rf *) *)
(*         ∅ (* co *) *)
(*       ) *)
(* . *)


(* Fixpoint mach_find_fun (prog_defs : list (ident * globdef Mach.fundef unit)) (ident : ident) := *)
(*   match prog_defs with *)
(*   | nil => None *)
(*   | (globdef_ident, globdef) :: prog_defs => if ident_eq globdef_ident ident *)
(*       then match globdef with *)
(*            | Gfun f => Some f *)
(*            | _ => None *)
(*            end *)
(*            else mach_find_fun prog_defs ident *)
(*   end. *)

(* Definition mach_instr_at (prog : Mach.program) (pc : (ident * nat)) := . *)

(* Inductive mach_star: mach_state -> Mach.program -> mach_state -> Prop := *)
(*   | mach_star_refl : forall s prog, *)
(*       mach_star s prog s *)
(*   | mach_star_step : forall tid s1 s2 s3 instr prog, *)
(*       mach_instr_at prog (for_thread tid s1.(Mthread_pcs)) = Some instr -> *)
(*       mach_step tid s1 instr s2 -> *)
(*       mach_star s2 prog s3 -> *)
(*       mach_star s1 prog s3 *)
(* . *)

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


  (**
     In smallstep.v the trace binds the source and target executions together. They share
     a trace in their step functions, which constrains both the source and target execution.
  **)

   (*
      NOTE:
      - in aarch64/Asmgenproof.v:53 functions_transl, there is a proof that a function in prog
        corresponds to the compilation of that function in tprog.
      - Using this, we can run the simulated execution and build any proofs we need over the
        transf_function function, which has a linear set of instructions to execute.
      - Combining this with a way to step threads one by one (already done by varying tid in
        *_step), we can fully simulate multi threaded execution without issues.
   *)

(* NOTE: Stolen from backend/Asmgenproof0.v, since I don't want to fix compilation of that
         right now. *)
Inductive code_tail: Z -> code -> code -> Prop :=
  | code_tail_0: forall c,
      code_tail 0 c c
  | code_tail_S: forall pos i c1 c2,
      code_tail pos c1 c2 ->
      code_tail (pos + 1) (i :: c1) c2.
Definition return_address_offset (f: Mach.function) (c: Mach.code) (ofs: ptrofs) : Prop :=
  forall tf tc,
  transf_function f = OK tf ->
  transl_code f c false = OK tc ->
  code_tail (Ptrofs.unsigned ofs) (fn_code tf) tc.


Definition add_event G ee := 
  {| acts_set := eq ee.(EE_id) ∪₁ G.(acts_set);
     threads_set := G.(threads_set);
     lab := upd G.(lab) ee.(EE_id) ee.(EE_label);
     data := G.(data) ∪ ee.(EE_data) × (eq ee.(EE_id));
     addr := G.(addr) ∪ ee.(EE_addr) × (eq ee.(EE_id));
     ctrl := G.(ctrl) ∪ ee.(EE_ctrl) × (eq ee.(EE_id));
     rmw := G.(rmw);
     rmw_dep := G.(rmw_dep) (* TODO: ∪ drmw_dep × (eq e) *);
     rf := G.(rf);
     co := G.(co);
  |}.

Inductive execution_from_trace: exec_trace -> execution -> Prop :=
  | eft_nil: execution_from_trace nil init_execution
  | eft_cons: forall ee et g g',
      execution_from_trace et g ->
      g' = add_event g ee ->
      execution_from_trace (ee :: et) g'
  .

(* Record thread_restricted_execution (G : execution) t (G' : execution) := *)
(*   { tr_acts_set : (acts_set G') ≡₁ (acts_set G) ∩₁ Tid_ t; *)
(*     tr_threads_set : (threads_set G') ⊆₁ eq t; *)
(*     tr_lab  : forall x (EE : (acts_set G') x), (lab G') x = (lab G) x; *)
(*     tr_rmw  : (rmw G')  ≡ ⦗ Tid_ t ⦘ ⨾ (rmw G) ⨾ ⦗ Tid_ t ⦘; *)
(*     tr_data : (data G') ≡ ⦗ Tid_ t ⦘ ⨾ (data G) ⨾ ⦗ Tid_ t ⦘; *)
(*     tr_addr : (addr G') ≡ ⦗ Tid_ t ⦘ ⨾ (addr G) ⨾ ⦗ Tid_ t ⦘; *)
(*     tr_ctrl : (ctrl G') ≡ ⦗ Tid_ t ⦘ ⨾ (ctrl G) ⨾ ⦗ Tid_ t ⦘; *)
(*     tr_rmw_dep : *)
(*       (rmw_dep G') ≡ *)
(*       ⦗ Tid_ t ⦘ ⨾ (rmw_dep G) ⨾ ⦗ Tid_ t ⦘; *)
(*   }. *)

(* Definition of a sub execution. 
 * G' is a sub execution of G iff
 * - G only contains the events from G' and optionally, some extra init events
 * - All shared events also share labels
 * - All data relations are shared by G' and G
 * - All addr relations are shared by G' and G
 * - All ctrl relations are shared by G' and G
 * TODO: rmw relations
 *)
Record sub_execution (G' : execution) (G : execution) :=
{
  se_acts_set : (acts_set G') ≡₁ (acts_set G) ∩₁ (fun x => is_init x);
  (* se_threads_set : All threads are equal except for init being allowed to be added, but
                      this is implied by se_acts_set, so it is left out for now. *)
  se_lab : forall x (EE : (acts_set G') x), (lab G') x = (lab G) x;
  se_data : (data G') = (data G);
  se_addr : (addr G') = (addr G);
  se_ctrl : (ctrl G') = (ctrl G);
}.

(* TODO: Actually use semantics here. *)
Definition exec_trace_for_mach_prog (prog: Mach.program) := EE0.
Definition exec_trace_for_asm_prog (prog: Asm.program) := EE0.

(* Source and target programs *)
Variable prog: Mach.program.
Variable tprog: Asm.program.
(* Full execution for both source and target program *)
Variable exec: execution.
(* Partial executions constrained by the source and target programs *)
Variable prog_exec: execution.
Variable tprog_exec: execution.
(* Global environments for both source and target programs *)
(* NOTE: Do we need these? *)
Let ge := Genv.globalenv prog.
Let tge := Genv.globalenv tprog.
(* Execution traces for source and target programs *)
Let prog_trace := exec_trace_for_mach_prog prog.
Let tprog_trace := exec_trace_for_asm_prog tprog.
(* Partial executions belong to their respective programs *)
Hypothesis PROG_EXEC: execution_from_trace prog_trace prog_exec.
Hypothesis TPROG_EXEC: execution_from_trace tprog_trace tprog_exec.
(* Full execution contains all events from target partial execution *)
Hypothesis EXEC_FOR_TPROG: sub_execution tprog_exec exec.
(* Source program compiles into target program *)
Hypothesis TRANSF: transf_program prog = OK tprog.
(* The full execution is consistent under the ARMv8 memory model *)
Hypothesis ARM_CONSISTENT: ArmConsistent exec.

Theorem prog_tprog_share_execution: sub_execution prog_exec exec.
Proof.
  (* Using forward_simulation like proof, we can show that, since this holds for tprog_exec
     and prog and tprog are related by compilation, this also holds for prog_exec at each
     execution step. *)
  (* If we need a no extra events constraint (which we might need), we can provide a proof
     that both output the same events and edges instead. *)
Admitted.

(* NOTE: Having this be imm instead of imm_s consistent would make other things easier I think,
         but imm doesn't have a proof for that, so for now we use this and maybe we can upgrade
         it separately. *)
Theorem transf_program_correct: 
  imm_s.imm_consistent exec ∅₂ /\ sub_execution prog_exec exec.
Proof.
  split.
  - apply imm_sToARM.IMM_s_consistent.
    + (* Hypothesis RMW_DEPS : rmw ⊆ ctrl ∪ data. *)
      (* All RMW deps also introduce matching ctrl or data dependency edges. *)
      (* TODO: Should be provable from the semantics of our program execution. *)
      shelve.
    + (* Hypothesis W_EX_ACQ_SB : ⦗W_ex_acq⦘ ⨾ sb ⊆ sb ⨾ ⦗F^ld⦘ ⨾  sb^?. *)
      (* Strong exclusive writes need to be followed by an ld fence directly *)
      (* TODO: Should be provable from the semantics of our program execution. We can show that, 
               the compile function will never output a exclusive write without also outputting an
               ld fence right after *)
      shelve.
    + (* Hypothesis DEPS_RMW_SB : rmw_dep ⨾ sb ⊆ ctrl. *)
      (* Any read that is a data dependency for an exclusive read for a CAS, 
         also has a ctrl edge to all following events. *)
      (* TODO: Not sure how to prove this. Might just be as simple as adding
               it into the ctrlset when evaluating the CAS in the semantics?
               Can't really do that maybe as that would be changing the semantics,
               but maybe its just correct in the semantics, need to check with
               ARM manual. *)
      shelve.
    + (* Hypothesis REX_IN_RMW_CTRL : ⦗R_ex⦘ ⨾ sb ⊆ ctrl. *)
      (* Any exclusive read has a ctrl edge to all following events. *)
      (* TODO: Same as above. Can we just add it into the ctrlset in the semantics? *)
      shelve.
    + apply ARM_CONSISTENT.
    + (* (NOSC : E ∩₁ F ∩₁ Sc ⊆₁ ∅) *)
      (* There are no SC Fences ? I think? *)
      (* TODO: Prove from the language semantics + compiler never outputting instructions matching
             those. *)
    shelve.
  - apply prog_tprog_share_execution.
Admitted.

End PRESERVATION.
