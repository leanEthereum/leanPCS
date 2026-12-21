-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins). The permutation drawn first is
-- `formal/EndToEnd/ZK/ProverBridgeEager.lean`'s (`prEvent_runWithRandomPermutation`, `permImpl`).
import PlainZkTable.CoinsDefs
import ZK.ProverBridgeEager

/-!
# `CoinsUniform` from its parts

`CoinsUniform` for `coinsOf` (the coins read off the final state of the honest opening's run) follows from four
statements:

* **`EagerFlag L`**: the flagged real run is the average, over a permutation `π` drawn first, of the run with `π`
  answering and its edges recorded (`flagRunπ`), for every event of the final state (the lazily sampled permutation
  is a uniform permutation drawn first, `ProverBridgeEager.lean`, with the data oracle and the recorded edges);
* **`CoinsIdent L nq`**: in a run with `π` drawn first, the coins read off the final state are the coins'
  computation `coinsM` over `π` at the run's table (the run's edges are `π`'s where the prover asked, a table of the
  run gives the run's coins);
* **`CoinsPure L nq`**: `coinsM` over the model's `π`, answered by `π` drawn first, is `coinsM` over `π` in `Id`;
* **`CoinsCore L nq ε`**: run in the random-permutation model, `coinsM` gives coins in any set with at most the
  set's share plus `ε` (WP-O's freshness: the coins are Fiat–Shamir outputs on fresh inputs).

**`coinsUniform_of`**: then the run's coins are uniform up to `ε` (`TGame.CoinsUniform`), for every flag.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.Coins

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide PcsQuotient.EndToEnd.Eager
open Finset
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ## The parts -/

/-- **The flagged real run is the average over a permutation drawn first**, for every event of its final state. -/
def EagerFlag (L : Layout) : Prop :=
  ∀ (Γ : TGame L) (bad : (Fin L.dv → E) → Γ.DS → Γ.DQ → Prop) (D : Fin L.dataDim → K) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (ω : Fin L.maskDim → K) (P : Bool × Γ.FState → Prop),
    Pr{let z ← Γ.flagRun bad D p A ω}[P z] =
      (nPerm KeccakState : ℝ≥0∞)⁻¹ * ∑ π, Pr{let z ← flagRunπ Γ bad D p A ω π}[P z]

/-- **The coins read off a run with `π` drawn first are `coinsM` over `π`** at the run's table. -/
def CoinsIdent (L : Layout) (nq : ℕ) : Prop :=
  ∀ (bad : (Fin L.dv → E) → (honestG L).DS → (honestG L).DQ → Prop) (D : Fin L.dataDim → K) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (ω : Fin L.maskDim → K) (π : Equiv.Perm KeccakState),
    ∀ z ∈ support (flagRunπ (honestG L) bad D p A ω π),
      coinsOf L nq p z = coinsM (m := Id) π L nq p (L.table D ω)

/-- **`coinsM` over the model's `π`, answered by a permutation drawn first, is `coinsM` over it in `Id`.** -/
def CoinsPure (L : Layout) (nq : ℕ) : Prop :=
  ∀ (p : Fin L.dv → E) (t : Table L.n) (π : Equiv.Perm KeccakState),
    simulateQ (permImpl π) (coinsM (m := OracleComp RandomPermutationOracles) queryPermutation L nq p t) =
      pure (coinsM (m := Id) π L nq p t)

open scoped Classical in
/-- **The core**: run in the random-permutation model, the coins' computation falls in any set of coins with at
most its share plus `ε`. -/
def CoinsCore (L : Layout) (nq : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ (p : Fin L.dv → E) (t : Table L.n) (B : OpenCoins L.n 1 nq → Prop),
    Pr{let c ← runWithRandomPermutation (coinsM queryPermutation L nq p t)}[B c] ≤
      ((univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins L.n 1 nq) + ε

/-! ## The composition -/

theorem prEvent_le_ite {γ : Type} (X : ProbComp γ) (P : γ → Prop) (Q : Prop) [Decidable Q]
    (h : ∀ z ∈ support X, P z → Q) : Pr{let z ← X}[P z] ≤ if Q then 1 else 0 := by
  split_ifs with hQ
  · exact prEvent_le_one _
  · exact le_of_eq ((prEvent_eq_zero_iff _ _).2 fun z hz hp ↦ hQ (h z hz hp))

open scoped Classical in
/-- **The coins of one mask's run**: within the core's bound. -/
theorem prEvent_flagRun_coins {L : Layout} {nq : ℕ} {ε : ℝ≥0∞} (hE : EagerFlag L) (hI : CoinsIdent L nq)
    (hP : CoinsPure L nq) (hC : CoinsCore L nq ε)
    (bad : (Fin L.dv → E) → (honestG L).DS → (honestG L).DQ → Prop) (D : Fin L.dataDim → K) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (ω : Fin L.maskDim → K) (B : OpenCoins L.n 1 nq → Prop) :
    Pr{let z ← (honestG L).flagRun bad D p A ω}[B (coinsOf L nq p z)] ≤
      ((univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins L.n 1 nq) + ε := by
  refine le_trans ?_ (hC p (L.table D ω) B)
  rw [hE (honestG L) bad D p A ω, prEvent_runWithRandomPermutation]
  refine mul_le_mul_right (Finset.sum_le_sum fun π _ ↦ ?_) _
  rw [hP p (L.table D ω) π, prEvent_pure]
  exact prEvent_le_ite _ _ _ fun z hz hb ↦ by rwa [← hI bad D p A ω π z hz]

open scoped Classical in
/-- **`CoinsUniform` from its parts**: the coins read off the honest opening's run are uniform up to `ε`. -/
theorem coinsUniform_of {L : Layout} {nq : ℕ} {ε : ℝ≥0∞} [SampleableType (Fin L.maskDim → K)]
    (hE : EagerFlag L) (hI : CoinsIdent L nq) (hP : CoinsPure L nq) (hC : CoinsCore L nq ε)
    (bad : (Fin L.dv → E) → (honestG L).DS → (honestG L).DQ → Prop) (D : Fin L.dataDim → K) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) :
    (honestG L).CoinsUniform bad D p A (coinsOf L nq p) ε := by
  intro B
  unfold TGame.flagExp
  rw [prEvent_bind_eq_tsum]
  calc ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
        Pr{let z ← (honestG L).flagRun bad D p A ω}[B (coinsOf L nq p z)]
      ≤ ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
          (((univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins L.n 1 nq) + ε) :=
        ENNReal.tsum_le_tsum fun ω ↦ by gcongr; exact prEvent_flagRun_coins hE hI hP hC bad D p A ω B
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

end

end V5zCore.PlainZkTable.Coins
