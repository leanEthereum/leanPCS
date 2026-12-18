-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: Theorems 1 and 5 for the honest opening without `hflag`).
import PlainZkTable.FlagRun
import PlainZkTable.FlagWhir
import PlainZkTable.FlagReveal

/-!
# Theorems 1 and 5 for the honest opening, `hflag` discharged

`theorem1_hist` and `theorem5_hist` with their hypothesis `hflag` proved from the flagged runs (`flagExp_runFacts`)
and the honest prover's facts (`ProverFacts`, at `q0 n` query positions, the count of WHIR's level-0 queries:
`pathCoins` pads the positions with zeros past the path's, so no other count is right). Left: `ProverFacts` (the
prefix congruence of the honest prover on a stream of answers, and its opened leaves) and `hfresh` (WP-O).
-/

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics
open OracleComp OracleSpec Common MerkleHide
open scoped ENNReal

noncomputable section

/-- `W`'s level-0 query count: `q0 26 = 224`. -/
theorem q0_W_lt : WhirView.q0 wLayout.n + 1 < 2 ^ 8 := by decide

/-- `T`'s level-0 query count: `q0 28 = 225`. -/
theorem q0_T_lt : WhirView.q0 tLayout.n + 1 < 2 ^ 8 := by decide

/-- **Theorem 1 for the honest opening** (`W`, `2^26` words), `hflag` discharged: within
`2 · merkleTerm + 2 (10 / 2^128 + εfs)`, given the prover's facts at the (N2) points and the coins' freshness. -/
theorem theorem1_flag [SampleableType (Fin wLayout.maskDim → K)]
    {εfs : ℝ≥0∞} (hPF : ∀ p, N2W p → ProverFacts wLayout p (WhirView.q0 wLayout.n))
    (hfresh : ∀ D p A, N2W p → (honestG wLayout).CoinsUniform
      (fun q ↦ ((repTGame wLayout (fun _ _ ↦ ∅) (qp wLayout.n)).histView N2W q blockFreeW).bad) D p A
      (coinsOf wLayout (WhirView.q0 wLayout.n) p) εfs) :
    Theorem1 N2W fun Q ↦
      2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock (qp wLayout.n) Q + 2 * (10 / 2 ^ 128 + εfs) :=
  theorem1_hist q0_W_lt (hflag_of_facts wLayout N2W blockFreeW hPF fun D p A z hz hf ↦
    flagExp_runFacts wLayout _ D p A z hz hf) hfresh

/-- **Theorem 5 for the honest opening** (`T`, `2^28` words), `hflag` discharged. -/
theorem theorem5_flag [SampleableType (Fin tLayout.maskDim → K)]
    {εfs : ℝ≥0∞} (hPF : ∀ p, N2T p → ProverFacts tLayout p (WhirView.q0 tLayout.n))
    (hfresh : ∀ D p A, N2T p → (honestG tLayout).CoinsUniform
      (fun q ↦ ((repTGame tLayout (fun _ _ ↦ ∅) (qp tLayout.n)).histView N2T q blockFreeT).bad) D p A
      (coinsOf tLayout (WhirView.q0 tLayout.n) p) εfs) :
    Theorem5 N2T fun Q ↦
      2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock (qp tLayout.n) Q + 2 * (10 / 2 ^ 128 + εfs) :=
  theorem5_hist q0_T_lt (hflag_of_facts tLayout N2T blockFreeT hPF fun D p A z hz hf ↦
    flagExp_runFacts tLayout _ D p A z hz hf) hfresh

/-- `2^26` words are admissible at rate `1/2`. -/
theorem adm_W : Whir.Admissible wLayout.n PcsQuotient.logInvRate := by decide +kernel

/-- `2^28` words are admissible at rate `1/2`. -/
theorem adm_T : Whir.Admissible tLayout.n PcsQuotient.logInvRate := by decide +kernel

/-- **Theorem 1 for the honest opening** (`W`, `2^26` words), `hflag` proved: within
`2 · merkleTerm + 2 (10 / 2^128 + εfs)`, given only the coins' freshness (`hfresh`, WP-O). -/
theorem theorem1_fresh [SampleableType (Fin wLayout.maskDim → K)] {εfs : ℝ≥0∞}
    (hfresh : ∀ D p A, N2W p → (honestG wLayout).CoinsUniform
      (fun q ↦ ((repTGame wLayout (fun _ _ ↦ ∅) (qp wLayout.n)).histView N2W q blockFreeW).bad) D p A
      (coinsOf wLayout (WhirView.q0 wLayout.n) p) εfs) :
    Theorem1 N2W fun Q ↦
      2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock (qp wLayout.n) Q + 2 * (10 / 2 ^ 128 + εfs) :=
  theorem1_flag (fun p _ ↦ proverFacts wLayout adm_W p) hfresh

/-- **Theorem 5 for the honest opening** (`T`, `2^28` words), `hflag` proved, given only `hfresh`. -/
theorem theorem5_fresh [SampleableType (Fin tLayout.maskDim → K)] {εfs : ℝ≥0∞}
    (hfresh : ∀ D p A, N2T p → (honestG tLayout).CoinsUniform
      (fun q ↦ ((repTGame tLayout (fun _ _ ↦ ∅) (qp tLayout.n)).histView N2T q blockFreeT).bad) D p A
      (coinsOf tLayout (WhirView.q0 tLayout.n) p) εfs) :
    Theorem5 N2T fun Q ↦
      2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock (qp tLayout.n) Q + 2 * (10 / 2 ^ 128 + εfs) :=
  theorem5_flag (fun p _ ↦ proverFacts tLayout adm_T p) hfresh

end

/-- info: 'V5zCore.PlainZkTable.theorem1_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem1_fresh

/-- info: 'V5zCore.PlainZkTable.theorem5_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem5_fresh

/-- info: 'V5zCore.PlainZkTable.theorem1_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem1_flag

/-- info: 'V5zCore.PlainZkTable.theorem5_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem5_flag

end V5zCore.PlainZkTable
