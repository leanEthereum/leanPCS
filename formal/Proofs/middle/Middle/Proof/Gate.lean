module

public import Middle.Proof.Parts.Identities
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The gate table is sound

`W = D_k (W /ₘ D_k)`, so `W` divides `(W /ₘ D_k) M_k` only if `D_k` divides `M_k` (`dvd_of_dvd_divByMonic_mul`).
The remainder of the batch modulo `W` is the batch of the remainders `R_k` (`batch_modByMonic`). A failing relation
gives a nonzero coefficient `e` of some `R_k`, so each bad `γ` is a root of the nonzero polynomial
`Σ_(k<n) (R_k)_e X^k` of degree at most `n − 1` (`card_sum_pow_eq_zero_le`). **`gateSound`** counts the roots.
-/

@[expose] public section

namespace Middle.Proof

open Middle.Statement Finset Polynomial

variable {F : Type} [Field F]

/-- `W` divides `(W /ₘ D) M` only if `D` divides `M`. -/
theorem dvd_of_dvd_divByMonic_mul {W D M : F[X]} (hW : W.Monic) (hD : D.Monic) (hDW : D ∣ W)
    (h : W ∣ W /ₘ D * M) : D ∣ M := by
  have hWD := modByMonic_add_div W D
  rw [(modByMonic_eq_zero_iff_dvd hD).mpr hDW, zero_add] at hWD
  have hQ : W /ₘ D ≠ 0 := fun h0 ↦ hW.ne_zero (by rw [← hWD, h0, mul_zero])
  exact (mul_dvd_mul_iff_left hQ).mp (by rwa [mul_comm _ D, hWD])

/-- The remainder of the batch is the batch of the remainders. -/
theorem batch_modByMonic (W : F[X]) (P : ℕ → F[X]) (n : ℕ) (γ : F) :
    (∑ k ∈ range n, C γ ^ k * P k) %ₘ W = ∑ k ∈ range n, C γ ^ k * (P k %ₘ W) := by
  simp only [← C_pow, ← smul_eq_C_mul, ← smul_modByMonic]
  exact map_sum (modByMonicHom W) _ _

/-- A polynomial `Σ_(k<n) c_k γ^k` with a nonzero coefficient has at most `n − 1` roots `γ`. -/
theorem card_sum_pow_eq_zero_le [Fintype F] [DecidableEq F] (c : ℕ → F) {n k0 : ℕ} (hk0 : k0 < n)
    (hc : c k0 ≠ 0) : (univ.filter fun γ : F ↦ ∑ k ∈ range n, γ ^ k * c k = 0).card ≤ n - 1 := by
  set P : F[X] := ∑ k ∈ range n, C (c k) * X ^ k
  have hP : P ≠ 0 := fun h0 ↦
    hc (by simpa [P, finsetSum_coeff, coeff_C_mul_X_pow, hk0] using congrArg (fun q : F[X] ↦ q.coeff k0) h0)
  have hdeg : P.natDegree ≤ n - 1 := natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (natDegree_C_mul_X_pow_le _ _).trans (by simp only [mem_range] at hk; omega)
  refine (card_le_card fun γ hγ ↦ ?_).trans (((Multiset.toFinset_card_le _).trans (card_roots' P)).trans hdeg)
  simp only [mem_filter, mem_univ, true_and] at hγ
  rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, ← hγ]
  simp only [P, eval_finsetSum, eval_C_mul, eval_X_pow]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **The gate table is sound.** -/
theorem gateSound (F : Type) [Field F] [Fintype F] [DecidableEq F] : GateSound F := by
  intro W D M n hW hD ⟨k0, hk0, hfail⟩
  have hR : W /ₘ D k0 * M k0 %ₘ W ≠ 0 := fun h0 ↦
    hfail (dvd_of_dvd_divByMonic_mul hW (hD k0 hk0).1 (hD k0 hk0).2 ((modByMonic_eq_zero_iff_dvd hW).mp h0))
  obtain ⟨e, he⟩ : ∃ e, (W /ₘ D k0 * M k0 %ₘ W).coeff e ≠ 0 := ⟨_, leadingCoeff_ne_zero.mpr hR⟩
  refine (card_le_card fun γ hγ ↦ ?_).trans
    (card_sum_pow_eq_zero_le (fun k ↦ (W /ₘ D k * M k %ₘ W).coeff e) hk0 he)
  simp only [mem_filter, mem_univ, true_and, mul_assoc] at hγ ⊢
  have h0 := (modByMonic_eq_zero_iff_dvd hW).mpr hγ
  rw [batch_modByMonic] at h0
  simpa only [finsetSum_coeff, ← C_pow, coeff_C_mul, coeff_zero] using congrArg (fun q : F[X] ↦ q.coeff e) h0

end Middle.Proof

end
