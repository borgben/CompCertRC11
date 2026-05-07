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
Require Import Machregs.
Require Import Linking.
From imm Require Import Execution.
From imm Require Import Arm.
From imm Require Import imm.
From imm Require imm_s.
From imm Require Import Events.
From imm Require imm_sToARM.
From hahn Require Import Hahn.

Definition match_prog (p: Mach.program) (tp: Asm.program) :=
  match_program (fun _ f tf => transf_fundef f = OK tf) eq p tp.

Lemma transf_program_match:
  forall p tp, transf_program p = OK tp -> match_prog p tp.
Proof.
  intros. eapply match_transform_partial_program; eauto.
Qed.

(** Correctness proof using weak memory model **)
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
 * - G only contains the events from G'
 * - All shared events also share labels
 * - All data relations are shared by G' and G
 * - All addr relations are shared by G' and G
 * - All ctrl relations are shared by G' and G
 * TODO: rmw relations
 *)
Record sub_execution (G' : execution) (G : execution) :=
{
  se_acts_set : (acts_set G') = (acts_set G);
  (* se_threads_set : All threads are equal except for init being allowed to be added, but
                      this is implied by se_acts_set, so it is left out for now. *)
  se_lab : (lab G') = (lab G);
  se_data : (data G') = (data G);
  se_addr : (addr G') = (addr G);
  se_ctrl : (ctrl G') = (ctrl G);
}.

Inductive mach_star (ge: Mach.genv): Mach.State -> Events.trace -> Mach.State -> Prop :=
  | mach_star_refl: forall s,
      mach_star ge s E0 s
  | mach_star_step: forall rao s1 t1 s2 t2 s3 t,
      Mach.step rao ge s1 t1 s2 ->
      mach_star ge s2 t2 s3 ->
      t = t1 ** t2 ->
      mach_star ge s1 t s3.

Inductive asm_star (ge: genv): Asm.State -> Events.trace -> Asm.State -> Prop :=
  | asm_star_refl: forall s,
      asm_star ge s E0 s
  | asm_star_step: forall s1 t1 s2 t2 s3 t,
      Asm.step ge s1 t1 s2 ->
      asm_star ge s2 t2 s3 ->
      t = t1 ** t2 ->
      asm_star ge s1 t s3.

Inductive asm_plus (ge: genv): Asm.State -> Events.trace -> Asm.State -> Prop :=
  | plus_left: forall s1 t1 s2 t2 s3 t,
      Asm.step ge s1 t1 s2 -> asm_star ge s2 t2 s3 -> t = t1 ** t2 ->
      asm_plus ge s1 t s3.

Inductive transl_code_at_pc (ge: Mach.genv):
    Values.val -> block -> Mach.function -> Mach.code -> bool -> Asm.function -> Asm.code -> Prop :=
  transl_code_at_pc_intro:
    forall b ofs f c ep tf tc,
    Genv.find_funct_ptr ge b = Some(Internal f) ->
    transf_function f = Errors.OK tf ->
    transl_code f c ep = OK tc ->
    code_tail (Ptrofs.unsigned ofs) (fn_code tf) tc ->
    transl_code_at_pc ge (Vptr b ofs) b f c ep tf tc.

Inductive match_stack (ge : Mach.genv) : list Mach.stackframe -> Prop :=
  | match_stack_nil:
      match_stack ge nil
  | match_stack_cons: forall fb sp ra c s f tf tc,
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      transl_code_at_pc ge ra fb f c false tf tc ->
      sp <> Vundef ->
      match_stack ge s ->
      match_stack ge (Stackframe fb sp ra c :: s).

Record agree (ms: Mach.regset) (sp: Values.val) (rs: Asm.regset) : Prop := mkagree {
  agree_sp: rs#SP = sp;
  agree_sp_def: sp <> Vundef;
  agree_mregs: forall r: mreg, Val.lessdef (ms r) (rs#(preg_of r))
}.

(* regset -> depset -> ctrlset -> nat -> mem -> thread_state *)
Inductive match_thread_states (ge : Mach.genv): Mach.thread_state -> Asm.thread_state -> Prop :=
  | match_states_intro:
      (* TODO: Constrain ds cs ne *)
      forall s fb sp c ep ms mds rs ds cs ne f tf tc
        (STACKS: match_stack ge s)
        (FIND: Genv.find_funct_ptr ge fb = Some (Internal f))
        (AT: transl_code_at_pc ge (rs PC) fb f c ep tf tc)
        (AG: agree ms sp rs)
        (DXP: ep = true -> rs#X15 = parent_sp s),
      match_thread_states ge (Mach.ThreadState s fb sp c ms mds cs ne)
                   (Asm.ThreadState rs ds cs ne)
  | match_states_call:
      (* TODO: Constrain ds cs ne *)
      forall s fb ms mds rs ds cs ne
        (STACKS: match_stack ge s)
        (AG: agree ms (parent_sp s) rs)
        (ATPC: rs PC = Vptr fb Ptrofs.zero)
        (ATLR: rs RA = parent_ra s),
      match_thread_states ge (Mach.Callstate s fb ms mds cs ne)
                   (Asm.ThreadState rs ds cs ne)
  | match_states_return:
      (* TODO: Constrain ds cs ne *)
      forall s ms mds rs ds cs ne
        (STACKS: match_stack ge s)
        (AG: agree ms (parent_sp s) rs)
        (ATPC: rs PC = parent_ra s),
      match_thread_states ge (Mach.Returnstate s ms mds cs ne)
                   (Asm.ThreadState rs ds cs ne).

Record execution_mapping (G' : execution) (G : execution) := {
  f : actid -> actid;
  mapping_complete : forall e1, G'.(acts_set) e1 -> exists e2, f e1 = e2 /\ G.(acts_set) e2;
  mapping_injective : forall e1 e2 (E1 : G'.(acts_set) e1) (E2 : G'.(acts_set) e2), f e1 = f e2 -> e1 = e2;
  mapping_surjective_rw : forall e2, G.(acts_set) e2 -> is_r (lab G) e2 \/ is_w (lab G) e2 -> exists e1, G'.(acts_set) e1 /\ f e1 = e2;
  mapping_preserves_read : forall e1 e2, f e1 = e2 -> is_r G'.(lab) e1 = is_r G.(lab) e2;
  mapping_preserves_write : forall e1 e2, f e1 = e2 -> is_w G'.(lab) e1 = is_w G.(lab) e2;
  mapping_preserves_value : forall e1 e2, f e1 = e2 -> val G'.(lab) e1 = val G.(lab) e2;
  mapping_preserves_loc : forall e1 e2, f e1 = e2 -> loc G'.(lab) e1 = loc G.(lab) e2;
}.

Definition Execution_mapping G' G := exists (EXECUTION_MAPPING : execution_mapping G' G), true.

Theorem execution_mapping_preserves_ext_sb: forall G' G e1 e2 (MAPPING : execution_mapping G' G),
  ext_sb e1 e2 ->
  ext_sb (f _ _ MAPPING e1) (f _ _ MAPPING e2).
Proof.
Admitted.

Theorem sub_execution_preserves_mapping: forall G' G1 G2 (MAPPING : execution_mapping G' G1),
  sub_execution G1 G2 ->
  execution_mapping G' G2.
Proof.
  intros.
  destruct MAPPING.
  destruct H.
  econstructor; eauto; try (
    symmetry in se_lab0;
    rewrite se_lab0;
    auto
  ); try (
    symmetry in se_acts_set0;
    rewrite se_acts_set0;
    auto
  ).
Qed.

Theorem execution_mapping_surjective_rw : forall G' G e2 (MAPPING : execution_mapping G' G),
  G.(acts_set) e2 ->
  is_r (lab G) e2 \/ is_w (lab G) e2 ->
  exists e1, 
    G'.(acts_set) e1 /\
    (f _ _ MAPPING e1) = e2.
Proof.
  intros; destruct MAPPING; auto.
Qed.

Theorem execution_mapping_complete : forall G' G e1 (MAPPING : execution_mapping G' G),
  G'.(acts_set) e1 ->
  exists e2,
    (f _ _ MAPPING e1) = e2 /\
    G.(acts_set) e2.
Proof.
  intros; destruct MAPPING; auto.
Qed.

Theorem execution_mapping_injective_neq : forall G' G e1 e2 (MAPPING : execution_mapping G' G),
  G'.(acts_set) e1 ->
  G'.(acts_set) e2 ->
  e1 <> e2 ->
  (f _ _ MAPPING e1) <> (f _ _ MAPPING e2).
Proof.
  intros G' G e1 e2 MAPPING He1_in_G' He2_in_G' NEQ EQ.
  apply NEQ.
  eapply mapping_injective; eauto.
Qed.

Theorem execution_mapping_preserves_read : forall G' G x (MAPPING : execution_mapping G' G),
  is_r (Execution.lab G) (f _ _ MAPPING x) ->
  is_r (Execution.lab G') x.
Proof.
  intros.
  destruct (is_r (lab G') x) eqn:Heq; auto.
  destruct MAPPING; simpl in *.
  pose proof (mapping_preserves_read0 x (f0 x) eq_refl) as Hmap.
  rewrite Hmap in Heq.
  rewrite H in Heq.
  discriminate Heq.
Qed.

Theorem execution_mapping_preserves_read' : forall G' G x (MAPPING : execution_mapping G' G),
  is_r (Execution.lab G') x ->
  is_r (Execution.lab G) (f _ _ MAPPING x).
Proof.
  intros.
  destruct (is_r (lab G) (f _ _ MAPPING x)) eqn:Heq; auto.
  destruct MAPPING; simpl in *.
  pose proof (mapping_preserves_read0 x (f0 x) eq_refl) as Hmap.
  symmetry in Hmap.
  rewrite Hmap in Heq.
  rewrite H in Heq.
  discriminate Heq.
Qed.

Theorem execution_mapping_preserves_write : forall G' G x (MAPPING : execution_mapping G' G),
  is_w (Execution.lab G) (f _ _ MAPPING x) ->
  is_w (Execution.lab G') x.
Proof.
  intros.
  destruct (is_w (lab G') x) eqn:Heq; auto.
  destruct MAPPING; simpl in *.
  pose proof (mapping_preserves_write0 x (f0 x) eq_refl) as Hmap.
  rewrite Hmap in Heq.
  rewrite H in Heq.
  discriminate Heq.
Qed.

Theorem execution_mapping_preserves_write' : forall G' G x (MAPPING : execution_mapping G' G),
  is_w (Execution.lab G') x ->
  is_w (Execution.lab G) (f _ _ MAPPING x).
Proof.
  intros.
  destruct (is_w (lab G) (f _ _ MAPPING x)) eqn:Heq; auto.
  destruct MAPPING; simpl in *.
  pose proof (mapping_preserves_write0 x (f0 x) eq_refl) as Hmap.
  symmetry in Hmap.
  rewrite Hmap in Heq.
  rewrite H in Heq.
  discriminate Heq.
Qed.


Theorem execution_mapping_preserves_value : forall G' G x (MAPPING : execution_mapping G' G),
  val (Execution.lab G) (f _ _ MAPPING x) = val (Execution.lab G') x.
Proof.
  intros.
  destruct MAPPING; simpl in *.
  pose proof (mapping_preserves_value0 x (f0 x) eq_refl).
  symmetry.
  exact H.
Qed.

Theorem execution_mapping_preserves_location' : forall G' G x (MAPPING : execution_mapping G' G),
  loc (Execution.lab G') x = loc (Execution.lab G) (f _ _ MAPPING x).
Proof.
  intros.
  destruct MAPPING; simpl in *.
  pose proof (mapping_preserves_loc0 x (f0 x) eq_refl).
  exact H.
Qed.

Theorem execution_mapping_preserves_location : forall G' G x (MAPPING : execution_mapping G' G),
  loc (Execution.lab G) (f _ _ MAPPING x) = loc (Execution.lab G') x.
Proof.
  symmetry.
  apply execution_mapping_preserves_location'.
Qed.

Inductive match_states (ge : Mach.genv): Mach.State -> Asm.State -> Prop := 
  | match_states_all:
      forall s1 s2,
      Mem.extends s1.(Mach.Smem) s2.(Asm.Smem) ->
      (forall tid ts2,
        Some ts2 = s2.(Asm.Sthreads) ! tid ->
        exists ts1, Some ts1 = s1.(Mach.Sthreads) ! tid
      ) ->
      (forall tid ts1 ts2,
        Some ts1 = s1.(Mach.Sthreads) ! tid ->
        Some ts2 = s2.(Asm.Sthreads) ! tid ->
        match_thread_states ge ts1 ts2
      ) ->
      match_states ge s1 s2.

Theorem main_result_in_R0: Conventions1.loc_result signature_main = One R0.
Proof.
  auto.
Qed.

(* TODO:
- Define two executions having the same behaviour
  - All read and write events have matching events in the other execution
  - All reads, read from matching events with the same value
 *)
Record equiv_behaviour (G' : execution) (G : execution) := {
  MAPPING : execution_mapping G' G;
  SAME_RF : forall r1 w1,
    G'.(rf) r1 w1 ->
    exists r2 w2,
      MAPPING.(f _ _) r1 = r2 /\
      MAPPING.(f _ _) w1 = w2 /\
      G.(rf) r2 w2;
}.

Definition Equiv_behaviour G' G := exists (EQUIV_BEHAVIOUR : equiv_behaviour G' G), true.

(* Constructs a new execution with the following properties:
   - All events from base
   - All data, ctrl, addr from base
   - rf, co from target
   -  TODO: rmw, rmw_dep 
 *)
(*
  base: Execution providing events & data, ctrl, addr edges.
  target: Execution providing rf & co edges.
  mapping e1 -> e2: Mapping from events in base into events in target.
    An event e1 in base corresponds to an event e2 in target.
*)
Definition make_prog_exec (base : execution) (target : execution) (mapping : actid -> actid) : execution := {|
    acts_set := base.(acts_set);
    threads_set := base.(threads_set);
    lab := base.(lab);
    data := base.(data);
    ctrl := base.(ctrl);
    addr := base.(addr);
    (* Wrap rf & co such that they function on the events from base instead *)
    rf := fun e1 e2 => ifP (acts_set base e1 /\ acts_set base e2) then target.(rf) (mapping e1) (mapping e2) else False;
    co := fun e1 e2 => ifP (acts_set base e1 /\ acts_set base e2) then target.(co) (mapping e1) (mapping e2) else False;
    rmw := base.(rmw);
    rmw_dep := base.(rmw_dep);
|}.

Theorem make_prog_exec_is_sub_execution : forall base target mapping result,
  make_prog_exec base target mapping = result ->
  sub_execution base result.
Proof.
  intros.
  destruct result.
  unfold make_prog_exec in H.
  destruct H.
  constructor; simpl; auto.
Qed.

Theorem make_prog_exec_equiv_behaviour : forall base target mapping result,
  make_prog_exec base target mapping = result ->
  Equiv_behaviour result target.
Proof.
Admitted.

Theorem endpoint_constraints_hold_when_relation_holds (A: Type) : forall r sr1 sr2 (e1 : A) (e2 : A),
r ≡ ⦗sr1⦘ ⨾ r ⨾ ⦗sr2⦘ -> r e1 e2 -> sr1 e1 /\ sr2 e2.
Proof.
  intros.
  unfold same_relation, inclusion in H.
  destruct H.
  apply H in H0.
  unfold seq, eqv_rel in H0.
  destruct H0 as [x [[Heqx Hsr1] [z [_ [Heqz Hsr2]]]]].
  rewrite Heqz in Hsr2.
  auto.
Qed.

Theorem make_prog_exec_wf : forall base target result (MAPPING : execution_mapping base target),
  make_prog_exec base target MAPPING.(f _ _) = result ->
  Wf base ->
  Wf target ->
  Wf result.
Proof.
  intros base target result MAPPING Hmake_prog Hwf_base Hwf_target.
  unfold make_prog_exec in Hmake_prog.
  destruct result.
  inversion Hmake_prog.
  split; try (destruct Hwf_base; destruct Hwf_target; auto; basic_solver); simpl.
  - (* All rf edges are in the graph *)
    unfold same_relation, inclusion; split; intros x y Hxy.
    + destruct (excluded_middle_informative (Execution.acts_set base x /\ Execution.acts_set base y)) as [[Hx_in_base Hy_in_base] | Hnxy]; try contradiction.
      unfold seq.
      exists x. split.
      * unfold eqv_rel. auto.
      * exists y. split.
        -- destruct excluded_middle_informative; auto.
        -- unfold eqv_rel. auto.
    + unfold eqv_rel in Hxy.
      unfold seq in Hxy.
      destruct Hxy as [x0 [[Heqx Hx_in_base] [y0 [Hxy [Heqy Hy_in_base]]]]].
      rewrite Heqx.
      rewrite Heqy in Hxy.
      exact Hxy.
  - (* All rf edges go from write to read *)
    unfold same_relation, inclusion; split; intros x y Hxy.
    assert (is_w (Execution.lab target) (f base target MAPPING x) /\ is_r (Execution.lab target) (f base target MAPPING y)) as [Hx_is_w Hy_is_r].
    {
      destruct excluded_middle_informative in Hxy; try contradiction.
      destruct Hwf_target. 
      apply endpoint_constraints_hold_when_relation_holds with 
        (sr1 := is_w (Execution.lab target))
        (sr2 := is_r (Execution.lab target))
        (r := Execution.rf target); auto.
    }
    + unfold seq.
      exists x. split.
      * unfold eqv_rel. split; auto.
        rewrite execution_mapping_preserves_write with (G' := base) (G := target) (MAPPING := MAPPING); auto.
      * exists y. split.
        -- destruct excluded_middle_informative; auto.
        -- unfold eqv_rel. split; auto.
           rewrite execution_mapping_preserves_read with (G' := base) (G := target) (MAPPING := MAPPING); auto.
    + unfold eqv_rel in Hxy.
      unfold seq in Hxy.
      destruct Hxy as [x0 [[Heqx Hx_in_base] [y0 [Hxy [Heqy Hy_in_base]]]]].
      rewrite Heqx.
      rewrite Heqy in Hxy.
      exact Hxy.
  - (* All rf edges are on the same location *)
    unfold inclusion.
    intros x y Hrf.
    destruct Hwf_target.
    destruct excluded_middle_informative in Hrf; try contradiction.
    pose proof (wf_rfl (f base target MAPPING x) (f base target MAPPING y) Hrf).
    unfold same_loc in *.
    rewrite execution_mapping_preserves_location in H.
    rewrite execution_mapping_preserves_location in H.
    exact H.
  - (* All rf edges are about the same values *)
    unfold funeq.
    intros x y Hrf.
    destruct Hwf_target.
    destruct excluded_middle_informative in Hrf; try contradiction.
    pose proof (wf_rfv (f base target MAPPING x) (f base target MAPPING y) Hrf).
    rewrite execution_mapping_preserves_value in H.
    rewrite execution_mapping_preserves_value in H.
    exact H.
  - (* rf is functional *)
    intros x y z Hxy Hxz.
    unfold transp in *.
    destruct excluded_middle_informative as [[Hy_in_base _]|] in Hxy; try contradiction.
    destruct excluded_middle_informative as [[Hz_in_base Hx_in_base]|] in Hxz; try contradiction.
    destruct Hwf_target.
    pose proof (wf_rff (f base target MAPPING x) (f base target MAPPING y) (f base target MAPPING z) Hxy Hxz).
    apply mapping_injective in H; auto.
  - (* All co edges are in the graph *)
    unfold same_relation, inclusion; split; intros x y Hxy.
    + destruct (excluded_middle_informative (Execution.acts_set base x /\ Execution.acts_set base y)) as [[Hx_in_base Hy_in_base] | Hnxy]; try contradiction.
      unfold seq.
      exists x. split.
      * unfold eqv_rel. auto.
      * exists y. split.
        -- destruct excluded_middle_informative; auto.
        -- unfold eqv_rel. auto.
    + unfold eqv_rel in Hxy.
      unfold seq in Hxy.
      destruct Hxy as [x0 [[Heqx Hx_in_base] [y0 [Hxy [Heqy Hy_in_base]]]]].
      rewrite Heqx.
      rewrite Heqy in Hxy.
      exact Hxy.
  - (* All co edges go from write to write *)
    unfold same_relation, inclusion; split; intros x y Hxy.
    assert (is_w (Execution.lab target) (f base target MAPPING x) /\ is_w (Execution.lab target) (f base target MAPPING y)) as [Hx_is_w Hy_is_r].
    {
      destruct excluded_middle_informative in Hxy; try contradiction.
      destruct Hwf_target. 
      apply endpoint_constraints_hold_when_relation_holds with 
        (sr1 := is_w (Execution.lab target))
        (sr2 := is_w (Execution.lab target))
        (r := Execution.co target); auto.
    }
    + unfold seq.
      exists x. split.
      * unfold eqv_rel. split; auto.
        rewrite execution_mapping_preserves_write with (G' := base) (G := target) (MAPPING := MAPPING); auto.
      * exists y. split.
        -- destruct excluded_middle_informative; auto.
        -- unfold eqv_rel. split; auto.
           rewrite execution_mapping_preserves_write with (G' := base) (G := target) (MAPPING := MAPPING); auto.
    + unfold eqv_rel in Hxy.
      unfold seq in Hxy.
      destruct Hxy as [x0 [[Heqx Hx_in_base] [y0 [Hxy [Heqy Hy_in_base]]]]].
      rewrite Heqx.
      rewrite Heqy in Hxy.
      exact Hxy.
  - (* All co edges are on the same location *)
    unfold inclusion.
    intros x y Hco.
    destruct Hwf_target.
    destruct excluded_middle_informative in Hco; try contradiction.
    pose proof (wf_col (f base target MAPPING x) (f base target MAPPING y) Hco).
    unfold same_loc in *.
    rewrite execution_mapping_preserves_location in H.
    rewrite execution_mapping_preserves_location in H.
    exact H.
  - (* co is transitive *)
    intros x y z Hco_xy Hco_yz.
    destruct excluded_middle_informative as [[Hx_in_base _]|] in Hco_xy; try contradiction.
    destruct excluded_middle_informative as [[_ Hz_in_base]|] in Hco_yz; try contradiction.
    destruct Hwf_target.
    basic_solver.
  - (* co totally orders all locations *)
    intro loc.
    unfold is_total.
    intros a [[Ha_in_base Ha_is_w] Hloc_a] b [[Hb_in_base Hb_is_w] Hloc_b] Ha_neq_b.
    destruct Hwf_target.
    unfold set_inter in wf_co_total.
    pose proof (execution_mapping_complete base target a MAPPING Ha_in_base) as [a2 [Ha2eq Ha2_in_target]].
    pose proof (execution_mapping_complete base target b MAPPING Hb_in_base) as [b2 [Hb2eq Hb2_in_target]].
    assert ((Execution.acts_set target a2 /\ is_w (Execution.lab target) a2) /\
      Events.loc (Execution.lab target) a2 = loc) as Ha2.
    {
      split; [split |]; auto.
      - pose proof (execution_mapping_preserves_write' base target a MAPPING Ha_is_w) as Ha2_is_w.
        rewrite Ha2eq in Ha2_is_w.
        exact Ha2_is_w.
      - pose proof (execution_mapping_preserves_location base target a MAPPING).
        rewrite Ha2eq in H.
        rewrite H.
        auto.
    }
    assert ((Execution.acts_set target b2 /\ is_w (Execution.lab target) b2) /\
      Events.loc (Execution.lab target) b2 = loc) as Hb2.
    {
      split; [split |]; auto.
      - pose proof (execution_mapping_preserves_write' base target b MAPPING Hb_is_w) as Hb2_is_w.
        rewrite Hb2eq in Hb2_is_w.
        exact Hb2_is_w.
      - pose proof (execution_mapping_preserves_location base target b MAPPING).
        rewrite Hb2eq in H.
        rewrite H.
        auto.
    }
    pose proof (execution_mapping_injective_neq base target a b MAPPING Ha_in_base Hb_in_base Ha_neq_b) as Ha2_neq_b2.
    rewrite Ha2eq in Ha2_neq_b2.
    rewrite Hb2eq in Ha2_neq_b2.
    pose proof (wf_co_total loc a2 Ha2 b2 Hb2 Ha2_neq_b2).
    rewrite Ha2eq.
    rewrite Hb2eq.
    destruct excluded_middle_informative; auto.
    destruct excluded_middle_informative; auto.
Qed.

Theorem make_prog_exec_complete : forall base target result (MAPPING : execution_mapping base target),
  make_prog_exec base target MAPPING.(f _ _) = result ->
  complete target ->
  Wf target ->
  complete result.
Proof.
  intros base target result MAPPING Hmake_prog Hcomplete_target Hwf_target.
  unfold make_prog_exec in Hmake_prog.
  destruct result.
  inversion Hmake_prog.
  unfold complete, codom_rel, set_subset, set_inter; simpl.
  unfold complete, codom_rel, set_subset, set_inter in Hcomplete_target; simpl.
  intros x [Hx_in_base Hx_is_r].
  pose proof (execution_mapping_complete base target x MAPPING Hx_in_base) as [x2 [Hx2eq Hx2_in_target]].
  assert (Execution.acts_set target x2 /\ is_r (Execution.lab target) x2) as Hx2.
  {
    split; auto.
    symmetry in Hx2eq.
    rewrite Hx2eq.
    eapply execution_mapping_preserves_read'; eauto.
  }
  pose proof (Hcomplete_target x2 Hx2) as [y2 Hrf].
  destruct Hwf_target.
  pose proof (endpoint_constraints_hold_when_relation_holds actid (Execution.rf target) (Execution.acts_set target) (Execution.acts_set target) y2 x2 wf_rfE Hrf) as [Hy2_in_target _].
  pose proof (endpoint_constraints_hold_when_relation_holds actid (Execution.rf target) (is_w (Execution.lab target)) (is_r (Execution.lab target)) y2 x2 wf_rfD Hrf) as [Hy2_is_w Hx2_is_r].
  assert (is_r (Execution.lab target) y2 \/ is_w (Execution.lab target) y2) as Hy2; auto.
  pose proof (execution_mapping_surjective_rw base target y2 MAPPING Hy2_in_target Hy2) as [y [Hy_in_base Hy2eq]].
  exists y.
  destruct excluded_middle_informative; auto.
  rewrite Hx2eq, Hy2eq; auto.
Qed.

Theorem make_prog_exec_sc_per_loc : forall base target result (MAPPING : execution_mapping base target),
  make_prog_exec base target MAPPING.(f _ _) = result ->
  Execution_eco.sc_per_loc target ->
  Execution_eco.sc_per_loc result.
Proof.
  intros base target result MAPPING Hmake_prog Htarget_sc_per_loc.
  unfold make_prog_exec in Hmake_prog.
  destruct result.
  inversion Hmake_prog.
  unfold Execution_eco.sc_per_loc, irreflexive, seq in *.
  simpl in *.
  intros x [z [Hsb Heco]].
  apply Htarget_sc_per_loc with (x := (f base target MAPPING x)).
  exists (f base target MAPPING z).
  split.
  - unfold sb, seq, eqv_rel in *.
    simpl in *.
    destruct Hsb as [x1 [[Hx_eq_x1 Hx_in_base] [z1 [Hsb [Hz_eq_z1 Hz_in_base]]]]].
    symmetry in Hx_eq_x1.
    rewrite Hx_eq_x1, Hz_eq_z1 in *.
    exists (f base target MAPPING x).
    pose proof (execution_mapping_complete base target x MAPPING Hx_in_base) as [x2 [Hx2eq Hx2_in_target]].
    rewrite Hx2eq.
    split; [split|]; auto.
    exists (f base target MAPPING z).
    pose proof (execution_mapping_complete base target z MAPPING Hz_in_base) as [z2 [Hz2eq Hz2_in_target]].
    rewrite Hz2eq.
    split; [|split]; auto.
    symmetry in Hx2eq.
    symmetry in Hz2eq.
    rewrite Hx2eq, Hz2eq.
    apply execution_mapping_preserves_ext_sb; auto.
  - unfold Execution_eco.eco, fr, seq, union, clos_refl, transp in *.
    simpl in *.
    destruct Heco.
    + left.
      destruct H.
      * left. destruct excluded_middle_informative in H; auto. contradiction.
      * right.
        destruct H as [y [Hco H]].
        exists (f base target MAPPING y).
        split.
        -- destruct excluded_middle_informative in Hco; auto. contradiction.
        -- destruct H as [Heq | Hrf].
           ++ left. rewrite Heq. auto.
           ++ destruct excluded_middle_informative in Hrf; auto. contradiction.
    + right.
      destruct H as [y [[w [Hrf_wz Hrf_wy]] H]].
      exists (f base target MAPPING y).
      split.
      * exists (f base target MAPPING w).
        split.
        -- destruct excluded_middle_informative in Hrf_wz; auto. contradiction.
        -- destruct excluded_middle_informative in Hrf_wy; auto. contradiction.
      * destruct H as [Heq | Hrf].
        -- left. rewrite Heq. auto.
        -- destruct excluded_middle_informative in Hrf; auto. contradiction.
Qed.

Theorem make_prog_exec_rmw_atomicity : forall base target result (MAPPING : execution_mapping base target),
  make_prog_exec base target MAPPING.(f _ _) = result ->
  rmw_atomicity target ->
  rmw_atomicity result.
Proof.
  intros base target result MAPPING Hmake_prog Hrmw_atomicity_target.
  unfold make_prog_exec in Hmake_prog.
  destruct result.
  inversion Hmake_prog.
  unfold rmw_atomicity in *.
  simpl in *.
Admitted.

Theorem make_prog_exec_acylic : forall base target result (MAPPING : execution_mapping base target),
  make_prog_exec base target MAPPING.(f _ _) = result ->
  acyclic (obs target ∪ dob target ∪ aob target ∪ bob target) ->
  acyclic (obs result ∪ dob result ∪ aob result ∪ bob result).
Proof.
  intros base target result MAPPING Hmake_prog Hacyclic_target.
  unfold make_prog_exec in Hmake_prog.
  destruct result.
  inversion Hmake_prog.
  unfold acyclic, irreflexive in *.
  simpl in *.
  intros x H.
  apply Hacyclic_target with (x := (f _ _ MAPPING x)).
Admitted.

(* Source and target programs *)
Variable prog: Mach.program.
Variable tprog: Asm.program.
(* Global environments for both source and target programs *)
Let ge := Genv.globalenv prog.
Let tge := Genv.globalenv tprog.
(* Source program compiles into target program *)
Hypothesis TRANSF: match_prog prog tprog.

Theorem make_prog_exec_arm_consistent: forall prog_exec tprog_exec s_prog_final s_tprog_final (MAPPING : execution_mapping (Mach.Sexec s_prog_final) tprog_exec),
  ArmConsistent tprog_exec ->
  sub_execution (Asm.Sexec s_tprog_final) tprog_exec ->
  match_states ge s_prog_final s_tprog_final ->
  make_prog_exec (Mach.Sexec s_prog_final) tprog_exec (f _ _ MAPPING) = prog_exec ->
  ArmConsistent prog_exec.
Proof.
  intros prog_exec tprog_exec s_prog_final s_tprog_final MAPPING Htprog_arm_consistent Htprog_sub_exec Hmatch_states Hmake_prog_exec.
  destruct Htprog_arm_consistent as [Htprog_wf [Htprog_complete [Htprog_sc_per_loc [Htprog_rmw_atomicity Htprog_acyclic]]]].
  split; [| split; [| split; [| split]]].
  - eapply make_prog_exec_wf; eauto.
    (* NOTE: Might need a reduced well founded set, since rf and co are empty in s_prog_final *)
    (* Wf (Mach.Sexec s_prog_final) *)
    admit.
  - (* complete *)
    eapply make_prog_exec_complete; eauto.
  - (* sc_per_loc *)
    eapply make_prog_exec_sc_per_loc; eauto.
  - (* rmw_atomicity *)
    eapply make_prog_exec_rmw_atomicity; eauto.
  - (* acyclic *)
    eapply make_prog_exec_acylic; eauto.
Admitted.

(* TODO: Take mapping from match_states *)
Theorem make_prog_exec_imm_consistent: forall prog_exec tprog_exec s_prog_final s_tprog_final (MAPPING : execution_mapping (Mach.Sexec s_prog_final) tprog_exec),
  ArmConsistent tprog_exec ->
  sub_execution (Asm.Sexec s_tprog_final) tprog_exec ->
  match_states ge s_prog_final s_tprog_final ->
  make_prog_exec (Mach.Sexec s_prog_final) tprog_exec (f _ _ MAPPING) = prog_exec ->
  imm_s.imm_consistent prog_exec ∅₂.
Proof.
  intros prog_exec tprog_exec s_prog_final s_tprog_final MAPPING Htprog_arm_consistent Htprog_sub_exec Hmatch_states Hmake_prog_exec.
  assert (ArmConsistent prog_exec) as Hprog_arm_consistent.
  {
    eapply make_prog_exec_arm_consistent; eauto.
  }
  apply imm_sToARM.IMM_s_consistent.
  - (* rmw ⊆ ctrl ∪ data *)
    admit.
  - (* ⦗W_ex_acq⦘ ⨾ sb ⊆ sb ⨾ ⦗F^ld⦘ ⨾  sb^? *)
    admit.
  - (* rmw_dep ⨾ sb ⊆ ctrl *)
    admit.
  - (* ⦗R_ex⦘ ⨾ sb ⊆ ctrl *)
    admit.
  - exact Hprog_arm_consistent.
  - (* E ∩₁ F ∩₁ Sc ⊆₁ ∅ *)
    admit.
Admitted.

Theorem tprog_exec_implies_prog_exec: forall tprog_exec s_prog_final s_tprog_final,
  ArmConsistent tprog_exec ->
  sub_execution (Asm.Sexec s_tprog_final) tprog_exec ->
  match_states ge s_prog_final s_tprog_final ->
  exists prog_exec,
    sub_execution (Mach.Sexec s_prog_final) prog_exec /\
    imm_s.imm_consistent prog_exec ∅₂ /\
    Equiv_behaviour prog_exec tprog_exec.
Proof.
  intros.
  (* TODO: Take mapping from match_states *)
  set (event_mapping := fun x : actid => x).
  set (prog_exec := make_prog_exec (Mach.Sexec s_prog_final) tprog_exec event_mapping).
  exists prog_exec. split; [| split].
  - apply make_prog_exec_is_sub_execution with
      (target := tprog_exec)
      (mapping := event_mapping).
    auto.
  - apply make_prog_exec_imm_consistent with
      (tprog_exec := tprog_exec)
      (s_prog_final := s_prog_final)
      (s_tprog_final := s_tprog_final)
      (MAPPING := event_mapping); auto.
  - apply make_prog_exec_equiv_behaviour with 
      (base := (Mach.Sexec s_prog_final)) 
      (mapping := event_mapping).
      auto.
Qed.

Theorem simulation:
  forall s2 t s2', Asm.step tge s2 t s2' ->
  forall s1, match_states ge s1 s2 ->
  (match_states ge s1 s2' /\ t = E0) \/ (exists s1', Mach.step return_address_offset ge s1 t s1' /\ match_states ge s1' s2').
Proof.
intros.
(* First, we destruct asm step to obtain the id of the thread we will be stepping. *)
destruct H.
(* Next, we destruct the matching of the base states in order to obtain the individual
   thread_state matches. *)
destruct H0.
assert (exists s1ts1, Some s1ts1 = (Mach.Sthreads s1) ! tid) as [s1ts1 Hs1ts1].
{
  eapply H6.
  exact H.
}
pose proof (H7 tid s1ts1 ts1 Hs1ts1 H).
(* We can now destruct the specific threads match state to obtain hypotheses about the threads
   state. *)
destruct H8.
- destruct H4.
Admitted.


Lemma transf_initial_states:
  forall st2, Asm.initial_state tprog st2 ->
  exists st1, Mach.initial_state prog st1 /\ match_states ge st1 st2.
Proof.
  intros st2 Hst2_is_initial.
  inversion Hst2_is_initial.
  unfold ge0 in *.
  econstructor; split.
  - econstructor.
    + eapply (Genv.init_mem_transf_partial' TRANSF); eauto.
    + rewrite (Genv.find_symbol_match TRANSF) in H0.
      rewrite (match_program_main TRANSF) in H0.
      exact H0.
  - unfold ts_tree in *.
    econstructor.
    + apply Mem.extends_refl.
    + simpl.
      intros.
      rewrite PTree.gsspec in H2.
      destruct (peq tid 1) as [Htid|Htid].
      * exists (Callstate nil fb (Regmap.init Vundef) (Regmap.init ∅) ∅ 0).
        rewrite Htid in *.
        auto.
      * rewrite PTree.gempty in H2.
        inversion H2.
    + simpl.
      intros.
      rewrite PTree.gsspec in *.
      destruct (peq tid 1) as [Htid|Htid].
      * inversion H2. inversion H3. subst ts0.
        constructor; auto.
        -- constructor.
        -- constructor; auto.
           unfold parent_sp.
           discriminate.
      * rewrite PTree.gempty in H2.
        inversion H2.
Qed.

Theorem asm_final_implies_mach_final:
  forall s2 r, Asm.final_state s2 r ->
  forall s1, match_states ge s1 s2 ->
  Mach.wf_state ge s1 ->
  Mach.final_state s1 r.
Proof.
  intros s2 r Hs2Final [s1threads s1exec s1mem] Hs1MatchesS2 s1wf.
  destruct Hs2Final as [s2rs s2ds s2cs s2ne s2mem s2r s2threads s2exec Hs2PCeqNull Hs2X0eqS2r Hs2mt].
  inversion Hs1MatchesS2 as [s1 s2 Hmext HthreadsExist HthreadsMatch Hs1eq Hs2eq].
  simpl in *.
  assert (exists s1mt, Some s1mt = s1threads ! 1) as [s1mt Hs1mt].
  {
    eapply HthreadsExist.
    exact Hs2mt.
  }
  remember (ThreadState s2rs s2ds s2cs s2ne) as s2mt eqn:Heqs2mt.
  pose proof (HthreadsMatch 1 s1mt s2mt Hs1mt Hs2mt) as HmainThreadsMatch.
  rewrite Heqs2mt in *.
  inversion HmainThreadsMatch.
  - (* s1mt = ThreadState. *)
    (* Matching thread states require that the code pointed to by the current mach stack frame
       compiles to the code at the current asm program counter. *)
    (* PC is a null pointer *)
    rewrite Hs2PCeqNull in *.
    (* Therefore, there is no code located at the current program counter. *)
    inversion AT.
    (* Which means the states can't match. *)
  - (* s1mt = CallState. *)
    (* Matching call states require that the asm program counter is pointing to the start of
       the function being called. *)
    (* PC is a null pointer *)
    rewrite Hs2PCeqNull in *.
    (* Therefore, there is no function located at the current program counter. *)
    inversion ATPC.
    (* Which means the states can't match. *)
  - (* s1mt = ReturnState *)
    (* Either we have a stackframe to return to or we don't. *)
    destruct s.
    + (* If we don't *)
      eexists.
      * exact main_result_in_R0.
      * admit. (* TODO: return values match *)
      * symmetry in H.
        rewrite H in Hs1mt.
        exact Hs1mt.
    + (* If we do. *)
      inversion s1wf.
      assert (Mach.wf_thread_state ge s1mt) as Hs1mt_wf.
      {
        apply THREADS with (tid := 1).
        symmetry in Hs1mt.
        apply Hs1mt.
      }
      symmetry in H.
      rewrite H in Hs1mt_wf.
      inversion Hs1mt_wf.
      rewrite Hs2PCeqNull in *.
      unfold parent_ra in ATPC.
      inversion STACK.
      destruct s.
      inversion H14.
      rewrite RA_DEFINED in ATPC.
      inversion ATPC.
Admitted.

Theorem asm_steps_implies_mach_steps: forall r t,
  forall s2 s2', Asm.final_state s2' r ->
  asm_star tge s2 t s2' ->
  forall s1, match_states ge s1 s2 ->
  Mach.wf_state ge s1 ->
  exists s1', Mach.final_state s1' r /\ mach_star ge s1 t s1' /\ match_states ge s1' s2'.
Proof.
  intros r t s2 s2' Hs2'final Hasm_star.
  induction Hasm_star as [s2'| s2 t1 s t2 s2' t Hstep Hasm_star Hih Ht].
  - intros s1 Hs1MatchesS2 Hwf_s1.
    exists s1.
    split; [| split].
    + apply asm_final_implies_mach_final with (s2 := s2'); auto.
    + constructor.
    + auto.
  - intros s1 Hs1MatchesS2 Hwf_s1.
    destruct (simulation s2 t1 s Hstep s1).
    + exact Hs1MatchesS2.
    + destruct H as [Hs1MatchesS Ht1EqE0].
      specialize (Hih Hs2'final s1 Hs1MatchesS Hwf_s1).
      rewrite Ht1EqE0 in Ht.
      simpl in Ht.
      rewrite Ht.
      exact Hih.
    + destruct H as [s' [HMachStep HMachMatch]].
      assert (Hwf': Mach.wf_state ge s').
      {
        admit. (* TODO: Proof step is well founded. *)
      }
      specialize (Hih Hs2'final s' HMachMatch Hwf').
      destruct Hih as [s1' [Hs1'Final [Hs'ToS1' Hs1'MatchesS2']]].
      exists s1'.
      split; [| split].
      * exact Hs1'Final.
      * econstructor.
        -- exact HMachStep.
        -- exact Hs'ToS1'.
        -- exact Ht.
      * exact Hs1'MatchesS2'.
Admitted.

(* The value returned by the programs *)
Variable retval : int.
(* The traces generated by the programs *)
Variable trace : Events.trace.
(* The initial execution state of the target program *)
Variable s_tprog_init : Asm.State.
Hypothesis TPROG_INIT_IS_INIT : Asm.initial_state tprog s_tprog_init.
(* The final execution state of the target program *)
Variable s_tprog_final : Asm.State.
Hypothesis TPROG_FINAL_IS_FINAL : Asm.final_state s_tprog_final retval.
(* The execution steps of the target program *)
Hypothesis ASM_STEPS : asm_star tge s_tprog_init trace s_tprog_final.
(* There exists an execution for the target program *)
Variable tprog_exec : execution.
Hypothesis TPROG_EXEC : sub_execution s_tprog_final.(Asm.Sexec) tprog_exec.
(* The execution for the target program is consistent under the ARMv8 memory model *)
Hypothesis ARM_CONSISTENT: ArmConsistent tprog_exec.

(* TODO::
  - Finish mach semantics
    - Still missing for most instructions
    - Create thread
    - Fence
    - Atomics
  - Finish ASM semantics
    - Create thread
    - Fence
    - Atomics
  - Finish `simulation` theorem proof
    - Need to prove that states match after every possible instruction.
  - Match states needs info about the execution in both states
    - Event mapping
    - No extra events
    - Same values in events
    - Matching relations?
*)

Theorem transf_program_correct:
  exists s_prog_init s_prog_final prog_exec, 
    sub_execution s_prog_final.(Mach.Sexec) prog_exec /\
    mach_star ge s_prog_init trace s_prog_final /\ 
    imm_s.imm_consistent prog_exec ∅₂ /\
    Equiv_behaviour prog_exec tprog_exec.
Proof.
  (* Construct the initial mach state and its equivalence to the initial asm state. *)
  assert (exists s_prog_init, Mach.initial_state prog s_prog_init /\ match_states ge s_prog_init s_tprog_init)
      as [s_prog_init [PROG_INIT_IS_INIT INIT_MATCHES]].
      {
        apply transf_initial_states. auto.
      }
  exists s_prog_init.

  (* Construct the final mach state, its equivalence to the final asm state, and the steps
     to get from initial to final. *)
  assert (exists s_prog_final, Mach.final_state s_prog_final retval /\ mach_star ge s_prog_init trace s_prog_final /\ match_states ge s_prog_final s_tprog_final)
      as [s_prog_final [PROG_FINAL_IS_FINAL [MACH_STEPS FINAL_MATCHES]]].
      {
        apply asm_steps_implies_mach_steps with (s2 := s_tprog_init); auto.
        apply Mach.wf_initial; auto.
      }
  exists s_prog_final.

  (* Construct the prog_exec, its consistency proof, and the behavioural equality proof
     between it and tprog_exec. *)
  assert (exists prog_exec, sub_execution (Mach.Sexec s_prog_final) prog_exec /\ imm_s.imm_consistent prog_exec ∅₂ /\ Equiv_behaviour prog_exec tprog_exec)
      as [prog_exec [PROG_EXEC [IMM_CONSISTENT EXEC_EQUIV]]].
      {
        apply tprog_exec_implies_prog_exec with (s_tprog_final := s_tprog_final); auto.
      }
  exists prog_exec.

  (* Everything is already in scope. *)
  auto.
Qed.

(* NOTE: Having this be imm instead of imm_s consistent would make other things easier I think,
         but imm doesn't have a proof for that, so for now we use this and maybe we can upgrade
         it separately. *)
(* Theorem transf_program_correct:  *)
(*   imm_s.imm_consistent exec ∅₂ /\ sub_execution prog_exec exec. *)
(* Proof. *)
(*   split. *)
(*   - apply imm_sToARM.IMM_s_consistent. *)
(*     + (* Hypothesis RMW_DEPS : rmw ⊆ ctrl ∪ data. *) *)
(*       (* All RMW deps also introduce matching ctrl or data dependency edges. *) *)
(*       (* TODO: Should be provable from the semantics of our program execution. *) *)
(*       shelve. *)
(*     + (* Hypothesis W_EX_ACQ_SB : ⦗W_ex_acq⦘ ⨾ sb ⊆ sb ⨾ ⦗F^ld⦘ ⨾  sb^?. *) *)
(*       (* Strong exclusive writes need to be followed by an ld fence directly *) *)
(*       (* TODO: Should be provable from the semantics of our program execution. We can show that,  *)
(*                the compile function will never output a exclusive write without also outputting an *)
(*                ld fence right after *) *)
(*       shelve. *)
(*     + (* Hypothesis DEPS_RMW_SB : rmw_dep ⨾ sb ⊆ ctrl. *) *)
(*       (* Any read that is a data dependency for an exclusive read for a CAS,  *)
(*          also has a ctrl edge to all following events. *) *)
(*       (* TODO: Not sure how to prove this. Might just be as simple as adding *)
(*                it into the ctrlset when evaluating the CAS in the semantics? *)
(*                Can't really do that maybe as that would be changing the semantics, *)
(*                but maybe its just correct in the semantics, need to check with *)
(*                ARM manual. *) *)
(*       shelve. *)
(*     + (* Hypothesis REX_IN_RMW_CTRL : ⦗R_ex⦘ ⨾ sb ⊆ ctrl. *) *)
(*       (* Any exclusive read has a ctrl edge to all following events. *) *)
(*       (* TODO: Same as above. Can we just add it into the ctrlset in the semantics? *) *)
(*       shelve. *)
(*     + apply ARM_CONSISTENT. *)
(*     + (* (NOSC : E ∩₁ F ∩₁ Sc ⊆₁ ∅) *) *)
(*       (* There are no SC Fences ? I think? *) *)
(*       (* TODO: Prove from the language semantics + compiler never outputting instructions matching *)
(*              those. *) *)
(*     shelve. *)
(*   - apply prog_tprog_share_execution. *)
(* Admitted. *)

End PRESERVATION.
