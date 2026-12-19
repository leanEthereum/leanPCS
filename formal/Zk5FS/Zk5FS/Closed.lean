-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O), after `formal/EndToEnd/ZK/PcsFSClosed.lean`.
import Zk5FS.Bad

/-!
# v5z's Fiat–Shamir phase, closed

* **`fiatShamirUniform5_closed`**: `FiatShamirUniform5 c εfs5` at the membership circuit's size (`m = 24`),
  `εfs5 = 60 · δq L ≤ 2^-163` (`εfs5_le`): the challenge phase run for real (uniform roots, uniform revealed
  scalars, the lazily sampled permutation) has its challenges and revealed scalars within `εfs5` of independent
  uniform ones (`sampleJoint5`), on every observation with values in `[0, 1]`.
* **The programmed hybrid** (`phase5_programmed`), the form the end theorem (WP-P) composes: the real phase followed
  by **any** continuation `k` on the model's state (the three openings run honestly with the lazily sampled
  permutation, then the distinguisher) is within `εfs5` of the **programmed** phase followed by the same `k`: the
  challenges and revealed scalars chosen first, uniform (the stream `es`), each tracked query answered by a state
  whose challenge part is the chosen element (`mk (es i) w`, `w` fresh) and recorded as an edge, so that `k`'s
  permutation calls see the programmed edges (`programmedPhase5`; its challenges and scalars are `Φ5 es`, `Aof5 es`
  on every run, `programmedPhase5_outputs`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient.EndToEnd PcsQuotient5
open scoped ENNReal

namespace Zk5FS

open FProg

/-- The Fiat–Shamir term: `60` tracked queries, each at most `δq L`. -/
noncomputable def εfs5 : ℝ≥0∞ := 60 * δq phaseL

theorem εfs5_le : εfs5 ≤ ((2 : ℝ≥0∞) ^ 163)⁻¹ := by
  have hL : (phaseL : ℝ≥0∞) ≤ 2 ^ 22 := by unfold phaseL; norm_num
  calc εfs5 = 60 * (phaseL * pmax + phaseL * nInv) := rfl
    _ ≤ 60 * (2 ^ 22 * pmax + 2 ^ 22 * pmax) := by gcongr; exact nInv_le_pmax
    _ ≤ 2 ^ 29 * pmax := by
        rw [← two_mul, ← mul_assoc, ← mul_assoc]
        gcongr
        norm_num
    _ = ((2 : ℝ≥0∞) ^ 163)⁻¹ := by
        rw [pmax_eq, show (2 : ℝ≥0∞) ^ 192 = 2 ^ 29 * 2 ^ 163 by rw [← pow_add],
          ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- **v5z's challenges and revealed scalars are near-uniform** (the random-permutation model's freshness bound on
the transcript `membership-v5z`): from no edge, on every observation `h` with values in `[0, 1]`, the challenge
phase's challenges and revealed scalars (`answersOf5`) have at most the expectation of independent uniform ones
(`sampleJoint5`), plus `εfs`. The extra state component `A` is never read by the phase. -/
def FiatShamirUniform5 (c : HalfCircuit) (εfs : ℝ≥0∞) : Prop :=
  ∀ (A : Type) (a₀ : A) (stmt : Statement) (h : Challenges5 → List E → ℝ≥0∞), (∀ c a, h c a ≤ 1) →
    ∑' x, Pr{let y ← (challengePhase5 (A := A) c stmt uniformReveal5).run' ([], a₀)}[y = x] *
        h x.1 (answersOf5 x.2) ≤
      ∑' z, Pr{let y ← sampleJoint5 c.cellVars}[y = z] * h z.1 z.2 + εfs

/-- **The Fiat–Shamir bound, proved** at the membership circuit's size. -/
theorem fiatShamirUniform5_closed (c : HalfCircuit) (hc : c.cellVars = 24) : FiatShamirUniform5 c εfs5 := by
  intro A a₀ stmt h hh
  have hrun : ∀ X : StateT (Edges × A) ProbComp (Challenges5 × PhaseOut5),
      ∑' x, Pr{let y ← X.run' ([], a₀)}[y = x] * h x.1 (answersOf5 x.2) =
        ∑' o, Pr{let y ← X.run ([], a₀)}[y = o] * h o.1.1 (answersOf5 o.1.2) := fun X ↦ by
    rw [show X.run' ([], a₀) = Prod.fst <$> X.run ([], a₀) from rfl, tsum_map]
  rw [hrun, ← interpR_phaseF5]
  refine ((close (phaseF5 (A := A) c stmt) ([], a₀)) (fun o ↦ h o.1.1 (answersOf5 o.1.2))
    fun o ↦ hh _ _).trans ?_
  rw [ideal_joint5]
  exact add_le_add le_rfl (phase_bound5 c hc stmt ([], a₀) rfl)

/-! ### The programmed phase -/

/-- **The programmed phase** at the chosen stream `es`: the challenges and revealed scalars are `es`'s elements
(`Φ5 es`, `Aof5 es`); each tracked query is answered by `mk` of its element and fresh words, recorded as an edge. -/
noncomputable def programmedPhase5 {A : Type} (c : HalfCircuit) (stmt : Statement) (es : List E) :
    StateT (Edges × A) ProbComp (Challenges5 × PhaseOut5) :=
  interpS (phaseF5 c stmt) es

/-- **The programmed phase's challenges and revealed scalars are the chosen ones**, on every run. -/
theorem programmedPhase5_outputs {A : Type} (c : HalfCircuit) (stmt : Statement) (es : List E) (s : Edges × A)
    (o : (Challenges5 × PhaseOut5) × (Edges × A)) (ho : o ∈ support ((programmedPhase5 c stmt es).run s)) :
    o.1.1 = Φ5 c.cellVars es ∧ answersOf5 o.1.2 = Aof5 c.cellVars es :=
  phaseF5_outputs c stmt es s o ho

/-- The chosen challenges and revealed scalars are independent and uniform: `es` uniform, `(Φ5 es, Aof5 es)` has
the law of `sampleJoint5`. -/
theorem programmed_choice5 (mv : ℕ) :
    (fun es ↦ (Φ5 mv es, Aof5 mv es)) <$> iidE (2 * mv + 16) =ᵈ sampleJoint5 mv :=
  joint_iidE5 mv

theorem closeF_congr_right {γ : Type} {X Y Y' : ProbComp γ} {ε : ℝ≥0∞} (h : CloseF X Y ε) (hY : Y =ᵈ Y') :
    CloseF X Y' ε := fun g hg ↦ by
  rw [← tsum_evalDistEq hY]
  exact h g hg

/-- **The programmed hybrid**: the real phase followed by any continuation `k` is within `εfs5` of the programmed
phase, at uniformly chosen challenges and scalars, followed by `k`, from no edge, on every observation with values in
`[0, 1]`. -/
theorem phase5_programmed {A β : Type} (c : HalfCircuit) (hc : c.cellVars = 24) (stmt : Statement)
    (s : Edges × A) (hs : s.1.length = 0) (k : Challenges5 × PhaseOut5 → StateT (Edges × A) ProbComp β) :
    CloseF ((challengePhase5 c stmt uniformReveal5 >>= k).run s)
      (do let es ← iidE (2 * c.cellVars + 16); (programmedPhase5 c stmt es >>= k).run s) εfs5 := by
  rw [← interpR_phaseF5, StateT.run_bind]
  have h1 := ((close (phaseF5 (A := A) c stmt) s).bind_right fun p ↦ (k p.1).run p.2).mono
    (phase_bound5 c hc stmt s hs)
  refine closeF_congr_right h1 ?_
  refine (EvalDistEq.bind_left (stream _ _ (countQ_phaseF5 c stmt) s) _).trans ?_
  simp only [LawfulMonad.bind_assoc, programmedPhase5, StateT.run_bind]
  exact EvalDistEq.refl _

end Zk5FS
