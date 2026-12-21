-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsCore`).
import PlainZkTable.CoinsAltIdeal
import PlainZkTable.CoinsAltMid
import PlainZkTable.CoinsAltTail
import PlainZkTable.CoinsCompose
import PlainZkTable.CoinsAltCost
import PlainZkTable.CoinsAltRunEager
import PlainZkTable.CoinsAltRunIdent
import PlainZkTable.CoinsAltRunPure

/-!
# `CoinsCore` from the cost of `coinsC`

Run in the random-permutation model, `coinsM` is `coinsC` run for real (`coinsM_bridge`, `interpR_coinsC`); that is
within `coinsC`'s cost of its ideal run (`close`), whose coins are uniform but for the proof of work's failure
(`ideal_coinsC`). **`coinsCore_of_badB`**: `CoinsCore L (q0 n) (δfail + ε)` once the cost is at most `ε`.
-/

set_option linter.concreteInstances false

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

/-- **`CoinsCore`** at the honest opening's query count, from the two top calls' freshness. -/
theorem coinsCore_alt (L : Layout) (hn : 7 ≤ L.n) (hn28 : L.n ≤ 28) (hq0 : q0 L.n ≤ 256)
    (hper : 0 < 192 / (L.n - 5)) {ε0 ε1 : ℝ≥0∞} (h0 : TopFresh0 L ε0) (h1 : TopFresh1 L ε1) :
    Coins.CoinsCore L (q0 L.n) (δfail + (ε0 + ε1 + (εmid L.n (2 ^ 28) + εtail L.n (2 ^ 28)))) :=
  coinsCore_of_badB L hn hper _ fun p t ↦ badB_coinsC L hn hn28 hq0 h0 h1 p t

/-- **`CoinsUniform` for the honest opening's run** (`coinsOf`, `q0 n` positions): within
`δfail + ε0 + ε1 + εmid + εtail`, given the two top calls' freshness (`TopFresh0`, `TopFresh1`), the prover's
congruence (`CoinsHeads`) and the unfolding of its path (`CoinsUnfold`). -/
theorem coinsUniform_alt (L : Layout) [SampleableType (Fin L.maskDim → K)] (hn : 7 ≤ L.n) (hn28 : L.n ≤ 28)
    (hq0 : q0 L.n ≤ 256) (hper : 0 < 192 / (L.n - 5)) {ε0 ε1 : ℝ≥0∞} (h0 : TopFresh0 L ε0)
    (h1 : TopFresh1 L ε1) (hH : Coins.CoinsHeads L (q0 L.n)) (hU : Coins.CoinsUnfold L (q0 L.n))
    (bad : (Fin L.dv → E) → (honestG L).DS → (honestG L).DQ → Prop) (D : Fin L.dataDim → K) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) :
    (honestG L).CoinsUniform bad D p A (coinsOf L (q0 L.n) p)
      (δfail + (ε0 + ε1 + (εmid L.n (2 ^ 28) + εtail L.n (2 ^ 28)))) :=
  Coins.coinsUniform_of (Coins.eagerFlag L) (Coins.coinsIdent (L := L) (by omega) hn28 _ hH hU)
    (Coins.coinsPure L _) (coinsCore_alt L hn hn28 hq0 hper h0 h1) bad D p A

end

end V5zCore.PlainZkTable.CoinsAlt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsUniform_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsUniform_alt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsCore_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsCore_alt
