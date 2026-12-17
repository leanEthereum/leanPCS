-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins).
import PlainZkTable.CoinsProg

/-!
# The core from its parts

`CoinsCore L nq ε` (the coins' computation, run in the random-permutation model, within `ε` of uniform) from
`CoinsReal` (the lazily run computation is `coinsF` run for real), `CoinsDom` (on the freshness flag the real run is
within a factor `ρ` of the ideal one), `CoinsIdeal` (the ideal run's coins are uniform but for a failed proof of
work, `pPow`), `CoinsFresh` (a run with no bad answer has the flag) and `CoinsDraws` (bad answers have probability
at most `εG`): **`coinsCore_of`**, `ε = (ρ − 1) + ρ · pPow + εG`.
-/

namespace V5zCore.PlainZkTable.Coins

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open OracleComp OracleSpec Common PcsQuotient PcsQuotient.EndToEnd
open Finset
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **The flagged real run projects to the real run.** -/
theorem map_realFlag {A α : Type} (Lmax : ℕ) :
    ∀ (P : FProg A α) (s : Edges × A),
      (fun r ↦ (r.1, r.2.1)) <$> realFlag Lmax P s = (interpR P).run s
  | .ret a, s => by simp [realFlag, FProg.interpWith]
  | .step m k, s => by
    simp only [realFlag, FProg.interpWith, StateT.run_bind, map_bind]
    exact bind_congr fun p ↦ map_realFlag Lmax (k p.1) p.2
  | .q x k, s => by
    simp only [realFlag, FProg.interpWith, StateT.run_bind, map_bind, map_pure]
    refine bind_congr fun p ↦ ?_
    rw [← map_realFlag Lmax (k p.1) p.2, map_eq_bind_pure_comp]
    rfl
  | .r k, s => by
    simp only [realFlag, FProg.interpWith, StateT.run_bind, map_bind]
    exact bind_congr fun p ↦ map_realFlag Lmax (k p.1) p.2

theorem prEvent_realFlag {A α : Type} (Lmax : ℕ) (P : FProg A α) (s : Edges × A) (Q : α × (Edges × A) → Prop) :
    Pr{let r ← realFlag Lmax P s}[Q (r.1, r.2.1)] = Pr{let r ← (interpR P).run s}[Q r] := by
  rw [← map_realFlag Lmax P s, prEvent_map]

open scoped Classical in
/-- **The core from its parts.** -/
theorem coinsCore_of {L : Layout} {nq Lmax : ℕ} {ρ pPow εG : ℝ≥0∞}
    (hR : CoinsReal L nq) (hD : CoinsDom L nq Lmax ρ) (hI : CoinsIdeal L nq pPow) (hF : CoinsFresh L nq Lmax)
    (hG : CoinsDraws L nq εG) : CoinsCore L nq ((ρ - 1) + ρ * pPow + εG) := by
  intro p t B
  set x : ℝ≥0∞ := ((univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins L.n 1 nq)
  have hx : x ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact_mod_cast (card_filter_le _ _).trans_eq (card_univ)
  rw [hR p t B, StateT.run'_eq, prEvent_map]
  rw [← prEvent_realFlag Lmax _ _ (fun r ↦ B r.1)]
  set RF := realFlag Lmax (coinsF (A := Unit) L nq p t) ([], ())
  have hsplit : Pr{let r ← RF}[B r.1] ≤ Pr{let r ← RF}[B r.1 ∧ r.2.2 = true] + Pr{let r ← RF}[r.2.2 = false] :=
    (prEvent_mono _ _ (fun r ↦ (B r.1 ∧ r.2.2 = true) ∨ r.2.2 = false) fun r hr ↦ by
      cases h : r.2.2
      · exact Or.inr rfl
      · exact Or.inl ⟨hr, rfl⟩).trans (prEvent_or_le _ _ _)
  have hbad : Pr{let r ← RF}[r.2.2 = false] ≤ εG := by
    refine (prEvent_mono_of_support RF _ (fun r ↦ ¬ Gall t r.2.1.1) fun r hr hf hg ↦ ?_).trans ?_
    · rw [hF p t r hr hg] at hf
      exact Bool.noConfusion hf
    · rw [prEvent_realFlag Lmax _ _ (fun r ↦ ¬ Gall t r.2.1)]
      exact hG p t
  have hρx : ρ * x ≤ x + (ρ - 1) := by
    calc ρ * x ≤ (1 + (ρ - 1)) * x := by gcongr; exact le_add_tsub
      _ = x + (ρ - 1) * x := by ring
      _ ≤ x + (ρ - 1) := by gcongr; exact mul_le_of_le_one_right' hx
  calc Pr{let r ← RF}[B r.1]
      ≤ ρ * (x + pPow) + εG := hsplit.trans (add_le_add ((hD p t B).trans (by gcongr; exact hI p t B)) hbad)
    _ = ρ * x + ρ * pPow + εG := by ring
    _ ≤ x + (ρ - 1) + ρ * pPow + εG := by gcongr
    _ = x + ((ρ - 1) + ρ * pPow + εG) := by ring

end

end V5zCore.PlainZkTable.Coins
