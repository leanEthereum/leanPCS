-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the coins of the lazy run from a start state).
import PlainZkTable.CoinsDefs

/-!
# The opening's coins from a start state: the statements

The honest opening's coins (`Coins.coinsM`: level 0's leaf digests, then the opening up to its query positions), run
over the lazily sampled permutation (`edgePerm`) from **any start state `E₀`** (the permutation's edges before the
commitment, at most `Qpre` of them, independent of the mask) and averaged over the mask `ω`, fall in any set `B` of
coins with at most its share plus **`εLazy Qpre = (Qpre + 2^29) · 2^-180`**.

* **`CoinsLazyE₀Statement L nq`**: that statement for a layout and a query count;
* **`coinsLazyE₀_W_Statement`**, **`coinsLazyE₀_T_Statement`**: at `W` (`2^26` words, `q0 26 = 224` positions) and
  `T` (`2^28` words, `q0 28 = 225`); the theorems `coinsLazyE₀_W`, `coinsLazyE₀_T` prove them.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open OracleComp OracleSpec Common
open PcsQuotient PcsQuotient.EndToEnd
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **The error from `Qpre` edges before the commitment**: `(Qpre + 2^29) · 2^-180`. -/
def εLazy (Qpre : ℕ) : ℝ≥0∞ := ((Qpre : ℝ≥0∞) + 2 ^ 29) * ((2 : ℝ≥0∞) ^ 180)⁻¹

open Classical in
/-- **The opening's coins from a start state**: for every start state `E₀` of at most `Qpre` edges, data `D`, point
`p` and set `B` of coins, the coins of `coinsM` run over the lazily sampled permutation from `(E₀, ())`, the mask
uniform, are in `B` with probability at most `B`'s share plus `εLazy Qpre`. -/
def CoinsLazyE₀Statement (L : Layout) (nq : ℕ) : Prop :=
  ∀ [SampleableType (Fin L.maskDim → K)] (Qpre : ℕ) (E₀ : Edges), E₀.length ≤ Qpre →
    ∀ (D : Fin L.dataDim → K) (p : Fin L.dv → E) (B : OpenCoins L.n 1 nq → Prop),
      Pr{let ω ← ($ᵗ (Fin L.maskDim → K) : ProbComp (Fin L.maskDim → K))
         let r ← (Coins.coinsM (m := StateT (Edges × Unit) ProbComp) edgePerm L nq p (L.table D ω)).run (E₀, ())}[
          B r.1] ≤
        ((Finset.univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins L.n 1 nq) + εLazy Qpre

/-- **`W`'s opening coins from a start state** (`2^26` words, `q0 26` positions). -/
def coinsLazyE₀_W_Statement : Prop := CoinsLazyE₀Statement wLayout (WhirView.q0 26)

/-- **`T`'s opening coins from a start state** (`2^28` words, `q0 28` positions). -/
def coinsLazyE₀_T_Statement : Prop := CoinsLazyE₀Statement tLayout (WhirView.q0 28)

end

end V5zCore.PlainZkTable.CoinsAlt
