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

/-! ## From the permutation's edges `E₀` (the adaptive game's start state)

`hflag` holds for the runs from any partial bijection `E₀` (`flagExp_runFactsE₀`, `hflag_of_factsE₀`), with no
event on `E₀`; so the bad steps' probability from `E₀` is at most `BadStar`'s share plus the coins' error from `E₀`
(`CoinsUniformFrom`, the start-state form of WP-O). -/

open LeanVM.Protocol.KeccakHash in
/-- **`W`'s `hflag` from any start state** (`2^26` words): a flagged run from a partial bijection `E₀` ends with
prefix-bad coins. -/
theorem hflagE₀_W [SampleableType (Fin wLayout.maskDim → K)] :
    ∀ D p A (E₀ : PermutationEdges KeccakState), IsPartialPerm E₀ → N2W p →
      ∀ z ∈ support ((honestG wLayout).flagExpFrom
        (fun q ↦ ((repTGame wLayout (fun _ _ ↦ ∅) (qp wLayout.n)).histView N2W q blockFreeW).bad) D p A E₀),
      TGame.Flagged _ z.2 → BadProb.BadStar wLayout p (coinsOf wLayout (WhirView.q0 wLayout.n) p z) :=
  hflag_of_factsE₀ wLayout N2W blockFreeW (fun p _ ↦ proverFacts wLayout adm_W p) IsPartialPerm
    fun D p A E₀ hE₀ z hz hf ↦ flagExp_runFactsE₀ wLayout _ D p A E₀ hE₀ z hz hf

open LeanVM.Protocol.KeccakHash in
/-- **`T`'s `hflag` from any start state** (`2^28` words). -/
theorem hflagE₀_T [SampleableType (Fin tLayout.maskDim → K)] :
    ∀ D p A (E₀ : PermutationEdges KeccakState), IsPartialPerm E₀ → N2T p →
      ∀ z ∈ support ((honestG tLayout).flagExpFrom
        (fun q ↦ ((repTGame tLayout (fun _ _ ↦ ∅) (qp tLayout.n)).histView N2T q blockFreeT).bad) D p A E₀),
      TGame.Flagged _ z.2 → BadProb.BadStar tLayout p (coinsOf tLayout (WhirView.q0 tLayout.n) p z) :=
  hflag_of_factsE₀ tLayout N2T blockFreeT (fun p _ ↦ proverFacts tLayout adm_T p) IsPartialPerm
    fun D p A E₀ hE₀ z hz hf ↦ flagExp_runFactsE₀ tLayout _ D p A E₀ hE₀ z hz hf

open LeanVM.Protocol.KeccakHash in
/-- **`W`'s bad steps from any start state**: the flagged run from a partial bijection `E₀` takes a bad step with
probability at most `10 / 2^128 + εfs`, `εfs` the coins' error from `E₀`. -/
theorem badProbFrom_W [SampleableType (Fin wLayout.maskDim → K)] {εfs : ℝ≥0∞} (D : Fin wLayout.dataDim → K)
    (p : Fin wLayout.dv → E) (A : Layout.OpeningDistinguisher) (E₀ : PermutationEdges KeccakState)
    (hE₀ : IsPartialPerm E₀) (hN : N2W p)
    (hfresh : (honestG wLayout).CoinsUniformFrom
      (fun q ↦ ((repTGame wLayout (fun _ _ ↦ ∅) (qp wLayout.n)).histView N2W q blockFreeW).bad) D p A E₀
      (coinsOf wLayout (WhirView.q0 wLayout.n) p) εfs) :
    (honestG wLayout).badProbFrom
      (fun q ↦ ((repTGame wLayout (fun _ _ ↦ ∅) (qp wLayout.n)).histView N2W q blockFreeW).bad) D p A E₀ ≤
        10 / 2 ^ 128 + εfs :=
  TGame.badProbFrom_le_badStar _ _ D p A E₀ _ (BadProb.badStar_W q0_W_lt p hN) (hflagE₀_W D p A E₀ hE₀ hN) hfresh

open LeanVM.Protocol.KeccakHash in
/-- **`T`'s bad steps from any start state**: at most `10 / 2^128 + εfs`. -/
theorem badProbFrom_T [SampleableType (Fin tLayout.maskDim → K)] {εfs : ℝ≥0∞} (D : Fin tLayout.dataDim → K)
    (p : Fin tLayout.dv → E) (A : Layout.OpeningDistinguisher) (E₀ : PermutationEdges KeccakState)
    (hE₀ : IsPartialPerm E₀) (hN : N2T p)
    (hfresh : (honestG tLayout).CoinsUniformFrom
      (fun q ↦ ((repTGame tLayout (fun _ _ ↦ ∅) (qp tLayout.n)).histView N2T q blockFreeT).bad) D p A E₀
      (coinsOf tLayout (WhirView.q0 tLayout.n) p) εfs) :
    (honestG tLayout).badProbFrom
      (fun q ↦ ((repTGame tLayout (fun _ _ ↦ ∅) (qp tLayout.n)).histView N2T q blockFreeT).bad) D p A E₀ ≤
        10 / 2 ^ 128 + εfs :=
  TGame.badProbFrom_le_badStar _ _ D p A E₀ _ (BadProb.badStar_T q0_T_lt p hN) (hflagE₀_T D p A E₀ hE₀ hN) hfresh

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

/-- info: 'V5zCore.PlainZkTable.hflagE₀_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hflagE₀_W

/-- info: 'V5zCore.PlainZkTable.hflagE₀_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hflagE₀_T

/-- info: 'V5zCore.PlainZkTable.badProbFrom_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badProbFrom_W

/-- info: 'V5zCore.PlainZkTable.badProbFrom_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badProbFrom_T

end V5zCore.PlainZkTable
