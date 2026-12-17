-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`).
import PlainZkTable.CoinsAltIdeal
import PlainZkTable.CoinsAltMid
import PlainZkTable.CoinsAltTail
import PlainZkTable.CoinsCompose

/-!
# `CoinsCore` from the cost of `coinsC`

Run in the random-permutation model, `coinsM` is `coinsC` run for real (`coinsM_bridge`, `interpR_coinsC`); that is
within `coinsC`'s cost of its ideal run (`close`), whose coins are uniform but for the proof of work's failure
(`ideal_coinsC`). **`coinsCore_of_badB`**: `CoinsCore L (q0 n) (δfail + ε)` once the cost is at most `ε`.
-/

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open FProg CProg
open scoped ENNReal

set_option autoImplicit false

noncomputable section

open Classical in
/-- **`CoinsCore` from `coinsC`'s cost.** -/
theorem coinsCore_of_badB (L : Layout) (hn : 7 ≤ L.n) (hper : 0 < 192 / (L.n - 5)) (ε : ℝ≥0∞)
    (hb : ∀ p t, badB (coinsC (A := Unit) L (q0 L.n) p t).erase ([], ()) ≤ ε) :
    Coins.CoinsCore L (q0 L.n) (δfail + ε) := by
  intro p t B
  rw [Coins.coinsM_bridge (), ← interpR_coinsC L hn]
  calc Pr{let r ← (interpR (coinsC (A := Unit) L (q0 L.n) p t).erase).run ([], ())}[B r.1]
      ≤ Pr{let r ← (interpI (coinsC (A := Unit) L (q0 L.n) p t).erase).run ([], ())}[B r.1] +
          badB (coinsC (A := Unit) L (q0 L.n) p t).erase ([], ()) :=
        (close _ _).prEvent_le fun r ↦ B r.1
    _ ≤ ((Finset.univ.filter B).card / Fintype.card (OpenCoins L.n 1 (q0 L.n)) + δfail) + ε :=
        add_le_add (ideal_coinsC L hn hper p t _ B) (hb p t)
    _ = _ := by ring

end

end V5zCore.PlainZkTable.CoinsAlt
