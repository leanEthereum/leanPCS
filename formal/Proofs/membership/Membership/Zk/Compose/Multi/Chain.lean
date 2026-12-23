-- New here: membership's zero knowledge for several proofs from one step a request, by a hybrid over the requests.
module

public import Membership.Zk.Compose.Multi.Hyb

/-!
# Several proofs: the hybrid argument

With an honest prover `honestE` as an environment's computation (any: the hybrid argument does not look inside it):

* `idealMulti_Pr`: the ideal world of several proofs is `D` with the simulator's answers in the game (`idealL`).
* **`StepClose honestE e`**: after any first phase in scope of at most `N` calls, the honest proof then the decision
  (`honestWithG`) and the simulator's proof then the decision (`idealWith`) are within `e N`: the one-proof chain
  after a first phase.
* **`MultiTransfer honestE eT`**: the real world of several proofs, against the lazily sampled permutation, is within
  `eT k Q` of `D` with every request answered by `honestE` in the game (`restE`).
* `ProofCost honestE C`: the simulator's proof (as an environment's, `toE fakeProof`) and the honest one make at
  most `C` calls each, for a request in scope.
* **`zeroKnowledgeMulti_of`**: from the three, `Security.Membership.ZeroKnowledgeMulti simulator` within
  `eT k Q + k · e (Q + k · C)`, if that is at most `zkMultiBound k Q`. Hybrid `j` (`hyb`) simulates the first `j`
  requests in scope; hybrids `j` and `j + 1` are the two sides of `StepClose` after the cut at request `j`
  (`cut_honest`, `cut_fake`), whose calls are at most `Q + k · C` (`cut_cost`); hybrid `0` answers every request
  honestly, hybrid `k` is the ideal world.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose.Multi

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Security.Membership (MultiQuery MultiDistinguisher)
open Membership.Zk.W (wZkLayout)
open scoped ENNReal

attribute [local instance] wZkLayout

/-! ## The ideal world -/

/-- **The ideal world of several proofs, read in VCVio**, is `D` with the simulator's answers in the game. -/
theorem idealMulti_toProbComp (D : MultiDistinguisher) :
    ((D.interp (Security.Membership.idealAnswer simulator)).run' simulator.start).toProbComp =
      runRom (simulateQ (lazyImpl plainBase) (D.interp idealL)) := by
  classical
  have hrun : ∀ x : StateT MemWorld Rpm.Coins Bool,
      (x.run' MemWorld.start).toProbComp = Prod.fst <$> (Rpm.liftState x).run MemWorld.start :=
    fun x ↦ by rw [StateT.run'_eq, Rpm.Coins.toProbComp_map]; rfl
  have hq : ∀ q : MultiQuery,
      Rpm.liftState (Security.Membership.idealAnswer simulator q) = memRun (idealL q) := by
    intro q
    rcases q with q | ⟨statement, witness⟩
    · exact liftState_handle fakeProof q
    · by_cases h : InScope statement witness
      · have h' : Relation statement witness ∧ Security.Membership.WellFormed statement := h
        simp only [Security.Membership.idealAnswer, idealL]
        rw [ite_eq_left h', ite_eq_left h]
        funext world
        exact Rpm.Coins.toProbComp_ofProbComp _
      · have h' : ¬ (Relation statement witness ∧ Security.Membership.WellFormed statement) := h
        simp only [Security.Membership.idealAnswer, idealL]
        rw [ite_eq_right h', ite_eq_right h]
        exact (memRun_pure none).symm
  have hall : Rpm.liftState (D.interp (Security.Membership.idealAnswer simulator)) = memRun (D.interp idealL) := by
    rw [Rpm.Free.map_interp _ (fun x ↦ Rpm.liftState x) Rpm.liftState_pure Rpm.liftState_bind,
      Rpm.Free.map_interp (m := OracleComp LSpec) idealL (fun x ↦ memRun x) memRun_pure memRun_bind]
    exact congrArg (fun h ↦ D.interp h) (funext hq)
  rw [hrun, hall]
  show Prod.fst <$> MemWorld.start.run _ = _
  simp only [MemWorld.run, MemWorld.start, runRom, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **The ideal world's probability of `true`** is the game's. -/
theorem idealMulti_Pr (D : MultiDistinguisher) :
    ENNReal.ofReal (Rpm.Pr ((D.interp (Security.Membership.idealAnswer simulator)).run' simulator.start)
        (· = true)) = Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (D.interp idealL))}[b = true] := by
  rw [← idealMulti_toProbComp, Rpm.prEvent_toProbComp]

/-- Two games that output alike from every state output `true` with the same probability from the first state. -/
theorem pr_eq_of_oeq {X Y : OracleComp LSpec Bool} (h : OEq X Y) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) X)}[b = true] =
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) Y)}[b = true] := by
  rw [runRom_eq_runR, runRom_eq_runR]
  exact prEvent_eq_of_relTriple_eqRel (relTriple_map (h _ _)) fun b ↦ b = true

section Honest

variable (honestE : Statement → Witness → OracleComp ESpec (Option Proof))

/-! ## The steps -/

/-- **The honest world after a first phase in scope**: the phase, the honest proof of its statement, its decision. -/
noncomputable def honestWithG (start : OracleComp ESpec GoodStart) : ProbComp Bool :=
  runRom (simulateQ (lazyImpl plainBase)
    (embedE start >>= fun s ↦ embedE (honestE s.1.1 s.1.2.1) >>= fun p ↦ embedE (s.1.2.2 p)))

/-- **One step**: after any first phase in scope of at most `N` calls whose statements have at most `2^80` bytes, the
honest proof and the simulator's are within `e N`, both ways. -/
def StepClose (e : Nat → Rat) : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (N : Nat), StartBudget start (fun s ↦ s.1.2.2) N →
    (∀ s ∈ support start, s.1.1.resolvedClaim.bytes.length ≤ 2 ^ 80) →
    Pr{let b ← honestWithG honestE start}[b = true] ≤
        Pr{let b ← idealWith start}[b = true] + ENNReal.ofReal (e N) ∧
      Pr{let b ← idealWith start}[b = true] ≤
        Pr{let b ← honestWithG honestE start}[b = true] + ENNReal.ofReal (e N)

/-- **The transfer for several proofs**: the real world and `D` with every request answered by `honestE` in the game
are within `eT k Q`, both ways, for `D` of at most `Q` calls and `k` requests. -/
def MultiTransfer (eT : Nat → Nat → Rat) : Prop :=
  ∀ (D : MultiDistinguisher) (k Q : Nat), D.QueryCostAtMost MultiQuery.callCost Q →
    D.QueryCostAtMost MultiQuery.proofCost k →
    ENNReal.ofReal (Rpm.Pr (Rpm.run (D.interp Security.Membership.realAnswer)) (· = true)) ≤
        Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedE (restE honestE D)))}[b = true] +
          ENNReal.ofReal (eT k Q) ∧
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedE (restE honestE D)))}[b = true] ≤
        ENNReal.ofReal (Rpm.Pr (Rpm.run (D.interp Security.Membership.realAnswer)) (· = true)) +
          ENNReal.ofReal (eT k Q)

/-- **A proof's calls**: the simulator's proof, as an environment's, and the honest one make at most `C` calls, for
a request in scope. -/
structure ProofCost (C : Nat) : Prop where
  fake : ∀ statement witness, InScope statement witness →
    Common.QueryCostAtMost (toE (fakeProof statement)) envCost C
  honest : ∀ statement witness, InScope statement witness →
    Common.QueryCostAtMost (honestE statement witness) envCost C

/-! ## The calls -/

/-- A query of the model as an environment's costs what it costs the distinguisher. -/
theorem askEnv_bind_cost {β : Type} (q : Rpm.Query) (f : q.Answer → OracleComp ESpec β) (B : Nat)
    (hq : Rpm.permutationCallCost q ≤ B)
    (hf : ∀ u, Common.QueryCostAtMost (f u) envCost (B - Rpm.permutationCallCost q)) :
    Common.QueryCostAtMost (askEnv q >>= f) envCost B := by
  rcases q with n | x | y <;>
  · simp only [askEnv]
    rw [Common.isWeightBound_query_bind_iff]
    exact ⟨hq, hf⟩

variable {honestE} {C : Nat}

/-- **`D` with every request honest** makes at most `Q + r · C` calls. -/
theorem restE_cost (hC : ProofCost honestE C) : ∀ (D : MultiDistinguisher) (Q r : Nat),
    D.QueryCostAtMost MultiQuery.callCost Q → D.QueryCostAtMost MultiQuery.proofCost r →
    Common.QueryCostAtMost (restE honestE D) envCost (Q + r * C)
  | .pure _, _, _, _, _ => trivial
  | .query (.model q) k, Q, r, hc, hp => by
    simp only [restE, interp_query, answerE]
    refine askEnv_bind_cost q _ _ (le_trans hc.1 (Nat.le_add_right _ _)) fun u ↦ ?_
    have hq : Rpm.permutationCallCost q ≤ Q := hc.1
    refine (restE_cost hC (k u) _ _ (hc.2 u) (hp.2 u)).mono ?_
    simp only [MultiQuery.callCost, MultiQuery.proofCost, Nat.sub_zero]
    omega
  | .query (.prove statement witness) k, Q, r, hc, hp => by
    classical
    have h1 : 1 ≤ r := hp.1
    simp only [restE, interp_query, answerE]
    have hk : ∀ p, Common.QueryCostAtMost (restE honestE (k p)) envCost (Q + (r - 1) * C) := fun p ↦ by
      simpa [MultiQuery.callCost, MultiQuery.proofCost] using restE_cost hC (k p) _ _ (hc.2 p) (hp.2 p)
    have hsplit : C + (Q + (r - 1) * C) = Q + r * C := by
      have : (r - 1) * C + C = r * C := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      omega
    have hle : (r - 1) * C ≤ r * C := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    by_cases h : InScope statement witness
    · rw [ite_eq_left h]
      exact ((hC.honest statement witness h).bind hk).mono (le_of_eq hsplit)
    · rw [ite_eq_right h, pure_bind]
      exact (hk none).mono (by omega)

/-- **The cut and its decision** make at most `Q + r · C` calls. -/
theorem cut_cost (hC : ProofCost honestE C) (j : Nat) (proof : Option Proof) :
    ∀ (D : MultiDistinguisher) (n Q r : Nat),
    D.QueryCostAtMost MultiQuery.callCost Q → D.QueryCostAtMost MultiQuery.proofCost r →
    Common.QueryCostAtMost (cut honestE j D n >>= fun s ↦ s.1.2.2 proof) envCost (Q + r * C)
  | .pure _, _, _, _, _, _ => by simp only [cut, pure_bind]; trivial
  | .query (.model q) k, n, Q, r, hc, hp => by
    simp only [cut, bind_assoc]
    refine askEnv_bind_cost q _ _ (le_trans hc.1 (Nat.le_add_right _ _)) fun u ↦ ?_
    have hq : Rpm.permutationCallCost q ≤ Q := hc.1
    refine (cut_cost hC j proof (k u) n _ _ (hc.2 u) (hp.2 u)).mono ?_
    simp only [MultiQuery.callCost, MultiQuery.proofCost, Nat.sub_zero]
    omega
  | .query (.prove statement witness) k, n, Q, r, hc, hp => by
    classical
    have h1 : 1 ≤ r := hp.1
    have hsplit : C + (Q + (r - 1) * C) = Q + r * C := by
      have : (r - 1) * C + C = r * C := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      omega
    have hle : (r - 1) * C ≤ r * C := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    by_cases h : InScope statement witness
    · by_cases hj : n < j
      · simp only [cut, h, hj, ↓reduceIte, ↓reduceDIte, bind_assoc]
        have hk : ∀ p, Common.QueryCostAtMost (cut honestE j (k p) (n + 1) >>= fun s ↦ s.1.2.2 proof) envCost
            (Q + (r - 1) * C) := fun p ↦ by
          simpa [MultiQuery.callCost, MultiQuery.proofCost] using
            cut_cost hC j proof (k p) (n + 1) _ _ (hc.2 p) (hp.2 p)
        exact ((hC.fake statement witness h).bind hk).mono (le_of_eq hsplit)
      · simp only [cut, h, hj, ↓reduceIte, ↓reduceDIte, pure_bind]
        refine (restE_cost hC (k proof) _ _ (hc.2 proof) (hp.2 proof)).mono ?_
        simp only [MultiQuery.callCost, MultiQuery.proofCost]
        omega
    · simp only [cut, h, ↓reduceDIte]
      refine (cut_cost hC j proof (k none) n _ _ (hc.2 none) (hp.2 none)).mono ?_
      simp only [MultiQuery.callCost, MultiQuery.proofCost]
      omega

/-! ## The hybrid argument -/

/-- A chain of `k` steps of `ε` each. -/
theorem telescope (P : Nat → ℝ≥0∞) (ε : ℝ≥0∞) :
    ∀ k : Nat, (∀ j < k, P j ≤ P (j + 1) + ε) → P 0 ≤ P k + k * ε
  | 0, _ => by simp
  | k + 1, h => by
    have ih := telescope P ε k fun j hj ↦ h j (by omega)
    calc P 0 ≤ P k + k * ε := ih
      _ ≤ P (k + 1) + ε + k * ε := by gcongr; exact h k (by omega)
      _ = P (k + 1) + ((k + 1 : Nat) : ℝ≥0∞) * ε := by push_cast; ring

/-- `ofReal a + k · ofReal b = ofReal (a + k · b)` for nonnegative rationals. -/
theorem ofReal_add_mul_rat {a b : Rat} (k : Nat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (a : ℝ) + (k : ℝ≥0∞) * ENNReal.ofReal (b : ℝ) =
      ENNReal.ofReal ((a + k * b : Rat) : ℝ) := by
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, ENNReal.ofReal_add (by exact_mod_cast ha)
    (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

variable (honestE)

/-- **Membership's zero knowledge for several proofs, from its steps**: one step a request (`StepClose`), the
transfer for the whole game (`MultiTransfer`) and a proof's calls (`ProofCost`) give
`Security.Membership.ZeroKnowledgeMulti simulator`, if `eT k Q + k · e (Q + k · C)` is at most `zkMultiBound k Q`. -/
theorem zeroKnowledgeMulti_of {e : Nat → Rat} {eT : Nat → Nat → Rat} (he : ∀ N, 0 ≤ e N)
    (heT : ∀ k Q, 0 ≤ eT k Q) (hstep : StepClose honestE e) (htr : MultiTransfer honestE eT)
    (hC : ProofCost honestE C)
    (harith : ∀ k Q, eT k Q + k * e (Q + k * C) ≤ Security.Membership.zkMultiBound k Q) :
    Security.Membership.ZeroKnowledgeMulti simulator := by
  intro D k Q hc hp
  let N := Q + k * C
  let P : Nat → ℝ≥0∞ := fun j ↦
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (hyb honestE j D 0))}[b = true]
  have hstepj : ∀ j < k, P j ≤ P (j + 1) + ENNReal.ofReal (e N) ∧ P (j + 1) ≤ P j + ENNReal.ofReal (e N) := by
    intro j _
    have hb : StartBudget (cut honestE j D 0) (fun s ↦ s.1.2.2) N := fun proof ↦
      cut_cost hC j proof D 0 Q k hc hp
    have h := hstep (cut honestE j D 0) N hb (cut_bounded honestE j D 0)
    have e1 : P j = Pr{let b ← honestWithG honestE (cut honestE j D 0)}[b = true] :=
      pr_eq_of_oeq (cut_honest honestE j D 0 (Nat.zero_le _))
    have e2 : P (j + 1) = Pr{let b ← idealWith (cut honestE j D 0)}[b = true] :=
      pr_eq_of_oeq (cut_fake honestE j D 0 (Nat.zero_le _))
    rw [e1, e2]
    exact h
  have h0 : P 0 = Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedE (restE honestE D)))}[b = true] := by
    simp only [P]
    rw [hyb_rest honestE 0 D 0 le_rfl]
  have hk : P k = ENNReal.ofReal (Rpm.Pr ((D.interp (Security.Membership.idealAnswer simulator)).run'
      simulator.start) (· = true)) := by
    rw [idealMulti_Pr]
    simp only [P]
    rw [hyb_ideal honestE k D 0 k hp (by omega)]
  have hfwd := telescope P (ENNReal.ofReal (e N)) k fun j hj ↦ (hstepj j hj).1
  have hbwd := telescope (fun j ↦ P (k - j)) (ENNReal.ofReal (e N)) k fun j hj ↦ by
    have := (hstepj (k - (j + 1)) (by omega)).2
    rwa [show k - (j + 1) + 1 = k - j by omega] at this
  simp only [Nat.sub_zero, Nat.sub_self] at hbwd
  obtain ⟨t1, t2⟩ := htr D k Q hc hp
  rw [← h0] at t1 t2
  rw [hk] at hfwd hbwd
  have hsum := ofReal_add_mul_rat k (heT k Q) (he N)
  have hri : ENNReal.ofReal (Rpm.Pr (Rpm.run (D.interp Security.Membership.realAnswer)) (· = true) : ℝ) ≤
      ENNReal.ofReal (Rpm.Pr ((D.interp (Security.Membership.idealAnswer simulator)).run' simulator.start)
        (· = true) : ℝ) + ENNReal.ofReal ((eT k Q + k * e N : Rat) : ℝ) := by
    rw [← hsum]
    calc _ ≤ P 0 + ENNReal.ofReal (eT k Q : ℝ) := t1
      _ ≤ _ + (k : ℝ≥0∞) * ENNReal.ofReal (e N : ℝ) + ENNReal.ofReal (eT k Q : ℝ) := by gcongr
      _ = _ := by ring
  have hir : ENNReal.ofReal (Rpm.Pr ((D.interp (Security.Membership.idealAnswer simulator)).run' simulator.start)
        (· = true) : ℝ) ≤
      ENNReal.ofReal (Rpm.Pr (Rpm.run (D.interp Security.Membership.realAnswer)) (· = true) : ℝ) +
        ENNReal.ofReal ((eT k Q + k * e N : Rat) : ℝ) := by
    rw [← hsum]
    calc _ ≤ P 0 + (k : ℝ≥0∞) * ENNReal.ofReal (e N : ℝ) := hbwd
      _ ≤ _ + ENNReal.ofReal (eT k Q : ℝ) + (k : ℝ≥0∞) * ENNReal.ofReal (e N : ℝ) := by gcongr
      _ = _ := by ring
  have hpos : 0 ≤ eT k Q + k * e N := add_nonneg (heT k Q) (mul_nonneg (Nat.cast_nonneg _) (he N))
  have hri' := rat_le_of_ofReal (Rpm.Pr_nonneg _ _) hpos hri
  have hir' := rat_le_of_ofReal (Rpm.Pr_nonneg _ _) hpos hir
  have hb := harith k Q
  constructor <;> linarith

end Honest

/--
info: 'Membership.Zk.Compose.Multi.zeroKnowledgeMulti_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zeroKnowledgeMulti_of

/-- info: 'Membership.Zk.Compose.Multi.idealMulti_Pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idealMulti_Pr

end Membership.Zk.Compose.Multi

end
