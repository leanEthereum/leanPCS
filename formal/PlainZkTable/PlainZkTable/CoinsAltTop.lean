-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `TopFresh0`).
import PlainZkTable.CoinsAltTopTree

/-!
# Level 0's top call is fresh (`TopFresh0`)

From no edge, the leaf digests and the lower levels run for real make `K = 5 · 2^(n−5)` calls; their edges stay
collision-free but with probability `K · δN` (`NC`); on collision-free edges the top input was not asked
(`topIn_fresh`). **`topFresh0`**: `TopFresh0 L (ε0 L.n)`, `ε0 n = K δN + K 2^-1600`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover PcsQuotient
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- The calls of level 0's leaves and lower levels. -/
def K0 (n : ℕ) : ℕ := 2 ^ (n - 6 + 1) * 4 + 2 ^ (n - 6 + 1)

/-- **Level 0's top call's cost bound.** -/
def ε0 (n : ℕ) : ℝ≥0∞ :=
  K0 n * (2 * ((K0 n + 2 ^ (n - 6 + 1) : ℕ) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((2 : ℝ≥0∞) ^ 512)⁻¹)) + K0 n * nInv

theorem K0_le (n : ℕ) (hn : n ≤ 28) : K0 n ≤ 2 ^ 26 := by
  unfold K0
  have : 2 ^ (n - 6 + 1) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

set_option exponentiation.threshold 2000 in
open Classical in
/-- **`TopFresh0`**: level 0's top call is fresh up to `ε0 n`. -/
theorem topFresh0 (L : Layout) (hn28 : L.n ≤ 28) : TopFresh0 L (ε0 L.n) := by
  intro t
  set R := rowsR L.n t
  set K := K0 L.n
  have hK := K0_le L.n hn28
  have hN : 2 * K ≤ Fintype.card KeccakState := by
    have h := card_state
    rw [Fintype.card_eq_nat_card] at h ⊢
    rw [h]
    calc 2 * K ≤ 2 ^ 27 := by omega
      _ ≤ 2 ^ 1600 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hNC := ((nc_leafDigs (A := Unit) (R := R) (N := K) hN L.n t).bind fun dg ↦
    nc_lowM (A := Unit) (R := R) (N := K) hN (L.n - 6) dg)
  have hj : L.n - 6 + 1 = (L.n - 6) + 1 := rfl
  -- pointwise
  have key : ∀ p ∈ support ((Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run ([], ())),
      ∀ q ∈ support ((Coins.lowM edgePerm (L.n - 6) p.1).run p.2),
      εq q.2 (topIn q.1.2) ≤ (if NoColl R q.2.1 then 0 else 1) + K * nInv := by
    intro p hp q hq
    obtain ⟨-, sz, hgt, cls⟩ := supp_leafDigs L.n t _ p hp
    obtain ⟨g2, hh, cls2⟩ := supp_lowM (L.n - 6) p.1 0 p.2 sz hgt q hq
    have hlen : q.2.1.length ≤ K := by
      have h1 := hNC.1 ([], ()) q (by
        rw [StateT.run_bind, mem_support_bind_iff]; exact ⟨p, hp, hq⟩)
      show q.2.1.length ≤ K0 L.n
      simpa [K0] using h1
    have hcls : ∀ e ∈ q.2.1, (∃ i < 2 ^ (L.n - 6 + 1),
        e.1 = blockIn zeroSt ((((Coins.rowsOf t i).flatMap kBytes)).take rate)) ∨
        ChainIn q.2.1 e.1 ∨ ∃ a b h, h < L.n - 6 ∧ Hgt q.2.1 a h ∧ Hgt q.2.1 b h ∧ e.1 = parIn a b := by
      intro e he
      rcases cls2 e he with h | ⟨a, b, h, hlt, ha, hb, hin⟩
      · rcases cls e h with h' | ⟨i, hi, h' | h'⟩
        · simp at h'
        · exact Or.inl ⟨i, hi, h'⟩
        · exact Or.inr (Or.inl (chainIn_mono g2 h'))
      · exact Or.inr (Or.inr ⟨a, b, h, by omega, ha, hb, hin⟩)
    refine (εq_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h1 : inDom q.2 (topIn q.1.2)
      · by_cases h2 : NoColl R q.2.1
        · exact absurd h1 (topIn_fresh L.n t q.2.1 q.2.2 q.1.2 (L.n - 6) h2 (fun i hi ↦ by simpa using hh i hi) hcls)
        · simp [h1, h2]
      · simp [h1]
    · gcongr
  calc _ ≤ ∑' p, Pr{let x ← (Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t).run ([], ())}[x = p] *
        ∑' q, Pr{let x ← (Coins.lowM edgePerm (L.n - 6) p.1).run p.2}[x = q] *
          ((if NoColl R q.2.1 then 0 else 1) + K * nInv) :=
        tsum_le_of_support _ _ _ fun p hp ↦ tsum_le_of_support _ _ _ fun q hq ↦ key p hp q hq
    _ = Pr{let q ← ((Coins.leafDigs (m := StateT (Edges × Unit) ProbComp) edgePerm L.n t >>= fun dg ↦
          Coins.lowM edgePerm (L.n - 6) dg)).run ([], ())}[¬ NoColl R q.2.1] + K * nInv := by
        simp_rw [tsum_add_const]
        rw [StateT.run_bind, prEvent_bind_eq_tsum]
        congr 1
        refine tsum_congr fun p ↦ ?_
        congr 1
        rw [prEvent_eq_tsum_ite]
        exact tsum_congr fun q ↦ by split_ifs <;> simp_all
    _ ≤ K * δN R K + K * nInv := by
        refine add_le_add ((hNC.2 ([], ()) (noColl_nil R) (by simp [K, K0])).trans (le_of_eq ?_)) le_rfl
        simp [K, K0]
    _ = ε0 L.n := by
        unfold ε0 δN
        rw [length_rowsR]
        push_cast
        rfl

/-- **`ε0` at the deployed sizes**: at most `2^-200`. -/
theorem ε0_le (n : ℕ) (hn : n ≤ 28) : ε0 n ≤ ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
  have hK : (K0 n : ℝ≥0∞) ≤ 2 ^ 26 := by exact_mod_cast K0_le n hn
  have hM : ((K0 n + 2 ^ (n - 6 + 1) : ℕ) : ℝ≥0∞) ≤ 2 ^ 27 := by
    have h1 := K0_le n hn
    have h2 : 2 ^ (n - 6 + 1) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (by omega : K0 n + 2 ^ (n - 6 + 1) ≤ 2 ^ 27)
  have h512 : ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ 2 ^ 27 * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
    rw [show (256 : ℕ) = 27 + 229 by norm_num, two_pow_mul_inv]
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hn' : nInv ≤ ((2 : ℝ≥0∞) ^ 227)⁻¹ := by
    rw [nInv_eq]; exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
  unfold ε0
  calc _ ≤ (2 : ℝ≥0∞) ^ 26 * (2 * (2 ^ 27 * ((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 ^ 27 * ((2 : ℝ≥0∞) ^ 256)⁻¹)) +
        2 ^ 26 * ((2 : ℝ≥0∞) ^ 227)⁻¹ := by gcongr
    _ = 2 ^ 55 * ((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 ^ 26 * ((2 : ℝ≥0∞) ^ 227)⁻¹ := by ring
    _ = ((2 : ℝ≥0∞) ^ 201)⁻¹ + ((2 : ℝ≥0∞) ^ 201)⁻¹ := by
        rw [show (256 : ℕ) = 55 + 201 by norm_num, two_pow_mul_inv, show (227 : ℕ) = 26 + 201 by norm_num,
          two_pow_mul_inv]
    _ = ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
        have h := two_pow_mul_inv 1 200
        rw [pow_one] at h
        rw [← two_mul, show (201 : ℕ) = 1 + 200 by norm_num, h]

end

end V5zCore.PlainZkTable.CoinsAlt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.ε0_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.ε0_le

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.topFresh0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.topFresh0
