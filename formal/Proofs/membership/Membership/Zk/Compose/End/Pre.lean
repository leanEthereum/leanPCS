-- New here: membership's zero knowledge with a pre-proof phase, from the same steps.
module

public import Membership.Zk.Compose.End.Steps

/-!
# Zero knowledge with a pre-proof phase

A distinguisher that first calls `π`, `π⁻¹`, then chooses the statement and the witness (`Security.Membership.
ZeroKnowledgePre`) is a first phase of the hybrids (`startPre`: a pair outside the relation, or a statement not
well-formed, decides `false`, as the real and ideal worlds do). The steps after the first are the one-proof chain's
(`EndClose`, `boundaryEq`, `layout_close`, `EnvCost`), stated after any first phase; the first is `RealClosePre`.

* `idealPre_Pr`: the ideal world with a first phase is `idealWith (startPre …)`.
* **`zeroKnowledgePre_of_steps`**: `ZeroKnowledgePre simulator`, within `zkPreBound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open Security.Membership (PreDistinguisher ZkChoice)
open scoped ENNReal

open Classical in
/-- **A choice as a first phase's result**: a pair in the relation, of a well-formed statement, decides by the
distinguisher; another is replaced by the default pair, deciding `false`. -/
noncomputable def goodOf (c : ZkChoice) : GoodStart :=
  if h : Relation c.statement c.witness ∧ Security.Membership.WellFormed c.statement then
    ⟨(c.statement, c.witness, fun proof ↦ liftE (c.distinguish proof)), Or.inl h⟩
  else ⟨(default, default, fun _ ↦ pure false), Or.inr ⟨false, fun _ ↦ rfl⟩⟩

/-- A choice's statement as a first phase's is of bounded size. -/
theorem goodOf_bounded (c : ZkChoice) : (goodOf c).1.1.resolvedClaim.bytes.length ≤ 2 ^ 80 := by
  classical
  unfold goodOf
  split
  · rename_i h
    exact claimBounded _ _ h.1 h.2
  · decide

/-- **A pre-proof phase as a first phase**: the distinguisher's calls and choice. -/
noncomputable def startPre (pre : PreDistinguisher) : OracleComp ESpec GoodStart := goodOf <$> liftE pre

theorem support_startPre_bounded (pre : PreDistinguisher) :
    ∀ s ∈ support (Subtype.val <$> startPre pre), s.1.resolvedClaim.bytes.length ≤ 2 ^ 80 := by
  intro s hs
  simp only [startPre, Functor.map_map, support_map, Set.mem_image] at hs
  obtain ⟨c, -, rfl⟩ := hs
  exact goodOf_bounded c

/-- **The real world with a first phase is close to `hybW1`** after it, within `realError N`, for `N` calls in all. -/
def RealClosePre : Prop :=
  ∀ (pre : PreDistinguisher) (N : Nat), pre.CallsAtMost N →
    ENNReal.ofReal (Rpm.Pr (Rpm.run (Security.Membership.realWorldPre pre)) (· = true)) ≤
        Pr{let b ← hybW1With (Subtype.val <$> startPre pre)}[b = true] + ENNReal.ofReal (realError N) ∧
      Pr{let b ← hybW1With (Subtype.val <$> startPre pre)}[b = true] ≤
        ENNReal.ofReal (Rpm.Pr (Rpm.run (Security.Membership.realWorldPre pre)) (· = true)) +
          ENNReal.ofReal (realError N)

/-- A choice's decision costs at most what is left of the budget. -/
theorem goodOf_cost {c : ZkChoice} {r : Nat}
    (h : ∀ proof, (c.distinguish proof).QueryCostAtMost Rpm.permutationCallCost r) (proof : Option Proof) :
    Common.QueryCostAtMost ((goodOf c).1.2.2 proof) envCost r := by
  have _ : ZkLayout := wZkLayout
  unfold goodOf
  split
  · exact liftE_cost _ r (h proof)
  · exact Common.isWeightBound_pure _ _ _

/-- **A pre-proof phase's budget** is its first phase's. -/
theorem startBudget_pre {pre : PreDistinguisher} {N : Nat} (h : pre.CallsAtMost N) :
    StartBudget (startPre pre) (fun s ↦ s.1.2.2) N := fun proof ↦ by
  have _ : ZkLayout := wZkLayout
  unfold startPre
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]
  exact liftE_bind_cost pre N _ h _ fun c r hc ↦ goodOf_cost hc proof

theorem startBudget_pre_val {pre : PreDistinguisher} {N : Nat} (h : pre.CallsAtMost N) :
    StartBudget (Subtype.val <$> startPre pre) (fun s ↦ s.2.2) N := fun proof ↦ by
  have := startBudget_pre h proof
  simpa [map_eq_bind_pure_comp, bind_assoc] using this

/-! ## The ideal world -/

open Classical in
/-- **The ideal world with a first phase, as a game**: the distinguisher's calls and choice; if its pair is in the
relation and its statement well-formed, the simulator's proof and its bit; `false` otherwise. -/
noncomputable def idealPreGame (pre : PreDistinguisher) : OracleComp LSpec Bool :=
  lazyOps.lift pre >>= fun c ↦
    if Relation c.statement c.witness ∧ Security.Membership.WellFormed c.statement then
      fakeProof c.statement >>= fun proof ↦ lazyOps.lift (c.distinguish proof)
    else pure false

/-- The ideal world with a first phase, read in VCVio, is `idealPreGame` in the random-oracle model. -/
theorem idealWorldPre_toProbComp (pre : PreDistinguisher) :
    (Security.Membership.idealWorldPre simulator pre).toProbComp =
      runRom (simulateQ (lazyImpl plainBase) (idealPreGame pre)) := by
  classical
  have hrun : ∀ x : StateT MemWorld Rpm.Coins Bool,
      (x.run' MemWorld.start).toProbComp = Prod.fst <$> (Rpm.liftState x).run MemWorld.start :=
    fun x ↦ by rw [StateT.run'_eq, Rpm.Coins.toProbComp_map]; rfl
  have hsim : ∀ statement, Rpm.liftState (simulator.simulate statement) = memRun (fakeProof statement) :=
    fun statement ↦ by
      funext world
      exact Rpm.Coins.toProbComp_ofProbComp _
  have hall : Rpm.liftState (pre.interp simulator.handle >>= fun c ↦
      if Relation c.statement c.witness ∧ Security.Membership.WellFormed c.statement then
        simulator.simulate c.statement >>= fun proof ↦ (c.distinguish proof).interp simulator.handle
      else pure false) = memRun (idealPreGame pre) := by
    rw [Rpm.liftState_bind, liftState_interp_handle, idealPreGame, memRun_bind]
    refine bind_congr fun c ↦ ?_
    by_cases h : Relation c.statement c.witness ∧ Security.Membership.WellFormed c.statement
    · rw [ite_eq_left h, ite_eq_left h, Rpm.liftState_bind, memRun_bind, hsim]
      exact bind_congr fun proof ↦ liftState_interp_handle fakeProof _
    · rw [ite_eq_right h, ite_eq_right h]
      exact (memRun_pure false).symm
  unfold Security.Membership.idealWorldPre
  rw [hrun, hall]
  show Prod.fst <$> MemWorld.start.run _ = _
  simp only [MemWorld.run, MemWorld.start, runRom, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **The ideal world with a first phase is `idealWith` after it.** -/
theorem idealPre_Pr (pre : PreDistinguisher) :
    ENNReal.ofReal (Rpm.Pr (Security.Membership.idealWorldPre simulator pre) (· = true)) =
      Pr{let b ← idealWith (startPre pre)}[b = true] := by
  classical
  have _ : ZkLayout := wZkLayout
  rw [← Rpm.prEvent_toProbComp, idealWorldPre_toProbComp]
  have hO : OEq (idealPreGame pre)
      (embedE (startPre pre) >>= fun s ↦ fakeProof s.1.1 >>= fun proof ↦ embedE (s.1.2.2 proof)) := by
    unfold idealPreGame startPre
    rw [embedE_map, embedE_liftE, bind_map_left]
    refine OEq.bind (REq.refl _) fun c ↦ ?_
    by_cases h : Relation c.statement c.witness ∧ Security.Membership.WellFormed c.statement
    · simp only [goodOf, dite_eq_left h, ite_eq_left h, embedE_liftE]
      exact OEq.refl _
    · simp only [goodOf, dite_eq_right h, ite_eq_right h, embedE_pure]
      exact (OEq.then_false _).symm
  rw [idealWith, runRom_eq_runR, runRom_eq_runR]
  exact prEvent_eq_of_relTriple_eqRel (relTriple_map (hO _ _)) fun b ↦ b = true

/-! ## Zero knowledge with a pre-proof phase -/

/-- `zkBound` is at most `zkPreBound`. -/
theorem zkBound_le_pre (N : Nat) : Security.Membership.zkBound N ≤ Security.Membership.zkPreBound N := by
  unfold Security.Membership.zkBound Security.Membership.zkPreBound
  have : (1 : Rat) / 2 ^ 123 ≤ 1 / 2 ^ 109 := by norm_num
  linarith

/-- **Membership's zero knowledge with a pre-proof phase, from its steps**: given the first step with a first phase
(`RealClosePre`) and the last step (`EndClose`), the simulator `simulator` is zero knowledge with a pre-proof phase
within `zkPreBound`. -/
theorem zeroKnowledgePre_of_steps (hreal : RealClosePre) (hend : EndClose) :
    Security.Membership.ZeroKnowledgePre simulator := by
  intro pre N hN
  have hC : envCalls ≤ 2 ^ 84 := le_rfl
  obtain ⟨hWc, hTc⟩ := envCost_holds _ N (startBudget_pre_val hN) (support_startPre_bounded pre)
  have h0 := hreal pre N hN
  have hW := @layout_close wZkLayout Membership.Zk.W.w_facts Membership.Zk.W.w_m2 Membership.Zk.W.w_rare
    Membership.Zk.W.w_layoutReq.2.2.2.2 _ _ hWc
  have hT := @layout_close tZkLayout Membership.Zk.T.t_facts Membership.Zk.T.t_m2 Membership.Zk.T.t_rare
    Membership.Zk.T.t_layoutReq.2.2.2.2 _ _ hTc
  have hB := boundaryEq (Subtype.val <$> startPre pre)
  have hE := hend _ N (startBudget_pre hN)
  rw [← idealPre_Pr] at hE
  have hr := realError_nonneg N
  have hl := layoutError_nonneg (N + envCalls)
  have he := endError_nonneg N
  have hsum : ∀ e1 e2 e3 e4 : Rat, 0 ≤ e1 → 0 ≤ e2 → 0 ≤ e3 → 0 ≤ e4 →
      ENNReal.ofReal (e1 : ℝ) + ENNReal.ofReal (e2 : ℝ) + ENNReal.ofReal (e3 : ℝ) + ENNReal.ofReal (e4 : ℝ) =
        ENNReal.ofReal ((e1 + e2 + e3 + e4 : Rat) : ℝ) := fun e1 e2 e3 e4 h1 h2 h3 h4 ↦ by
    rw [ofReal_add_rat h1 h2, ofReal_add_rat (add_nonneg h1 h2) h3,
      ofReal_add_rat (add_nonneg (add_nonneg h1 h2) h3) h4]
  have hri := chain5 h0.1 hW.1 hB hT.1 hE.1
  have hir := chain5 hE.2 hT.2 hB.symm hW.2 h0.2
  rw [hsum _ _ _ _ hr hl hl he] at hri
  rw [hsum _ _ _ _ he hl hl hr] at hir
  have hri' := rat_le_of_ofReal (Rpm.Pr_nonneg _ _) (by positivity) hri
  have hir' := rat_le_of_ofReal (Rpm.Pr_nonneg _ _) (by positivity) hir
  have hbnd := (errors_le hC N).trans (zkBound_le_pre N)
  constructor <;> linarith

/-! ## One proof from the pre-proof steps -/

/-- **The first step for one proof is the pre-proof one** with no call before the choice. -/
theorem realClose_of_pre (h : RealClosePre) : RealClose := by
  classical
  intro statement witness hrel hwf distinguisher Q hD
  have hpre := h (pure ⟨statement, witness, distinguisher⟩) Q hD
  have hreal : Security.Membership.realWorldPre (pure ⟨statement, witness, distinguisher⟩) =
      Security.Membership.realWorld statement witness distinguisher := by
    simp only [Security.Membership.realWorldPre, pure_bind]
    rw [ite_eq_left ⟨hrel, hwf⟩]
    rfl
  have hstart : Subtype.val <$> startPre (pure ⟨statement, witness, distinguisher⟩) =
      pure (statement, witness, fun proof ↦ liftE (distinguisher proof)) := by
    have _ : ZkLayout := wZkLayout
    simp [startPre, goodOf, hrel, hwf, liftE]
  rw [hreal, hstart] at hpre
  exact hpre

/-- **Membership's zero knowledge, one proof and with a pre-proof phase**, from the first step with a first phase and
the last step. -/
theorem zeroKnowledge_both_of_steps (hreal : RealClosePre) (hend : EndClose) :
    Security.Membership.ZeroKnowledge simulator ∧ Security.Membership.ZeroKnowledgePre simulator :=
  ⟨zeroKnowledge_of_steps (realClose_of_pre hreal) hend, zeroKnowledgePre_of_steps hreal hend⟩

/--
info: 'Membership.Zk.Compose.zeroKnowledge_both_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zeroKnowledge_both_of_steps

/-- info: 'Membership.Zk.Compose.realClose_of_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realClose_of_pre

/--
info: 'Membership.Zk.Compose.zeroKnowledgePre_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zeroKnowledgePre_of_steps

/-- info: 'Membership.Zk.Compose.idealPre_Pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idealPre_Pr

end Membership.Zk.Compose

end
