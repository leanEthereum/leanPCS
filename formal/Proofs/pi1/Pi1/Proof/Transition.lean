module

public import Pi1.Proof.Packed
public import Pi1.Proof.Rounds
public import Pi1.Proof.Eq
public import Pi1.Proof.Pages
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The weighted sum is sound

As a polynomial in `v` the weighted sum has the coefficient `Σ_p u^p r_(p, j, l, z)` at `v^(l + 25 z + 1600 j)`
(`coeff_polyV`), a polynomial in `u` (`polyU`). A wrong call leaves a nonzero residual (`exists_res_ne`), so at most
`P − 1` values of `u` make the polynomial in `v` zero (`card_u_le`), and at most `39999` values of `v` are its roots
(`card_v_le`). **`transitionSound`** counts the pairs.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Pi1.Statement Finset Polynomial LeanPcs.Field
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

variable (packs : Packs) (c1 : Trace)

/-- The residual of equation `(j, l, z)` of pack `p`. -/
def res (p j l z : ℕ) : K := residualAt packs c1 p j l z

/-- **A wrong call of the tables leaves a nonzero residual** of its pack, which is on its table's words. -/
theorem exists_res_ne (hv : packs.overflow → 3 ≤ packs.log)
    (h : ∃ c < packs.tableCalls, output packs c1 c ≠ keccakF1600 (input packs c1 c)) :
    ∃ p < packs.count, ∃ j < 25, ∃ l < 25, ∃ z < 64, res packs c1 p j l z ≠ 0 := by
  obtain ⟨c, hc, hne⟩ := h
  rw [tableCalls_eq, pack] at hc
  have hp : c / 16 < tablePacks packs := by omega
  by_contra hall
  push Not at hall
  obtain ⟨t, htm, ht⟩ := exists_table packs hp
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun t ↦ decide (t.first ≤ c / 16 ∧ c / 16 < t.first + t.count)) |>.mpr
      ⟨t, htm, decide_eq_true ht⟩)
  have hres : ∀ j < 25, ∀ l < 25, ∀ z < 64, residual (fun i ↦ input packs c1 (16 * (c / 16) + i))
      (fun i ↦ output packs c1 (16 * (c / 16) + i)) (packWord t' c1 (c / 16 - t'.first)) j l z = 0 := by
    intro j hj l hl z hz
    have := hall (c / 16) (hp.trans_le (tablePacks_le_count packs hv)) j hj l hl z hz
    simp only [res, residualAt] at this
    rwa [ht'] at this
  have := packedSound_of_residual _ _ _ hres (c % 16) (Nat.mod_lt _ (by norm_num))
  rw [show 16 * (c / 16) + c % 16 = c by omega] at this
  exact hne this

/-- The weighted sum as a polynomial in `v`. -/
noncomputable def polyV (u : E) : E[X] :=
  ∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64,
    C (∑ p ∈ range packs.count, u ^ p * ofK (res packs c1 p j l z)) * X ^ (l + 25 * z + 1600 * j)

theorem eval_polyV (u v : E) : (polyV packs c1 u).eval v = transition packs c1 u v := by
  simp only [polyV, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, transition, wt, sum_mul, res]
  conv_rhs => rw [sum_comm3]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun z _ ↦ sum_congr rfl fun p _ ↦ by ring

theorem coeff_polyV (u : E) {j l z : ℕ} (hj : j < 25) (hl : l < 25) (hz : z < 64) :
    (polyV packs c1 u).coeff (l + 25 * z + 1600 * j) = ∑ p ∈ range packs.count, u ^ p * ofK (res packs c1 p j l z) := by
  simp only [polyV, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem j (mem_range.mpr hj) fun j' hj' hne ↦ sum_eq_zero fun l' hl' ↦ sum_eq_zero fun z' hz' ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simp only [mem_range] at hj' hl' hz'; omega),
    sum_eq_single_of_mem l (mem_range.mpr hl) fun l' hl' hne ↦ sum_eq_zero fun z' hz' ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simp only [mem_range] at hl' hz'; omega),
    sum_eq_single_of_mem z (mem_range.mpr hz) fun z' hz' hne ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simp only [mem_range] at hz'; omega)]
  simp

theorem natDegree_polyV (u : E) : (polyV packs c1 u).natDegree ≤ 39999 :=
  natDegree_sum_le_of_forall_le _ _ fun j hj ↦ natDegree_sum_le_of_forall_le _ _ fun l hl ↦
    natDegree_sum_le_of_forall_le _ _ fun z hz ↦ (natDegree_C_mul_X_pow_le _ _).trans
      (by simp only [mem_range] at hj hl hz; omega)

/-- The coefficient of `v^(l + 25 z + 1600 j)` as a polynomial in `u`. -/
noncomputable def polyU (j l z : ℕ) : E[X] := ∑ p ∈ range packs.count, C (ofK (res packs c1 p j l z)) * X ^ p

/-- **At most `P − 1` values of `u` make the polynomial in `v` zero.** -/
theorem card_u_le {p j l z : ℕ} (hp : p < packs.count) (hj : j < 25) (hl : l < 25) (hz : z < 64)
    (hres : res packs c1 p j l z ≠ 0) :
    (univ.filter fun u : E ↦ polyV packs c1 u = 0).card ≤ packs.count - 1 := by
  have hU : polyU packs c1 j l z ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : E[X] ↦ q.coeff p) h0
    simp only [polyU, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [sum_eq_single_of_mem p (mem_range.mpr hp) fun p' _ hne ↦ by simp [Ne.symm hne]] at hc
    simp only [↓reduceIte] at hc
    exact hres (ofK_injective (hc.trans ofK_zero.symm))
  have hdeg : (polyU packs c1 j l z).natDegree ≤ packs.count - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun p' hp' ↦ (natDegree_C_mul_X_pow_le _ _).trans
      (by simp only [mem_range] at hp'; omega)
  refine (card_le_card fun u hu ↦ ?_).trans ((Pi1.Rounds.card_roots_le _ hU).trans hdeg)
  simp only [mem_filter, mem_univ, true_and] at hu ⊢
  have hc := coeff_polyV packs c1 u hj hl hz
  rw [hu, coeff_zero] at hc
  simp only [polyU, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [hc]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **At most `39999` values of `v` are roots** of a nonzero polynomial in `v`. -/
theorem card_v_le {u : E} (hu : polyV packs c1 u ≠ 0) :
    (univ.filter fun v : E ↦ transition packs c1 u v = 0).card ≤ 39999 := by
  refine (card_le_card fun v hv ↦ ?_).trans ((Pi1.Rounds.card_roots_le _ hu).trans (natDegree_polyV packs c1 u))
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  rw [eval_polyV, hv]

/-- **The weighted sum is sound.** -/
theorem transitionSound (hv : packs.overflow → 3 ≤ packs.log) : TransitionSound packs := by
  intro c1 hwrong
  obtain ⟨p, hp, j, hj, l, hl, z, hz, hres⟩ := exists_res_ne packs c1 hv hwrong
  have hcard : (univ.filter fun uv : E × E ↦ transition packs c1 uv.1 uv.2 = 0).card =
      ∑ u : E, (univ.filter fun v : E ↦ transition packs c1 u v = 0).card := by
    simp only [card_filter, Fintype.sum_prod_type]
  rw [hcard]
  calc ∑ u : E, (univ.filter fun v : E ↦ transition packs c1 u v = 0).card
      ≤ ∑ u : E, ((if polyV packs c1 u = 0 then Fintype.card E else 0) + 39999) :=
        sum_le_sum fun u _ ↦ by
          split_ifs with hu
          · exact (card_le_univ _).trans (by omega)
          · exact (card_v_le packs c1 hu).trans (by omega)
    _ = (univ.filter fun u : E ↦ polyV packs c1 u = 0).card * Fintype.card E + 39999 * Fintype.card E := by
        rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, sum_const, smul_eq_mul, card_univ, mul_comm 39999]
    _ ≤ (packs.count - 1) * Fintype.card E + 39999 * Fintype.card E :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_u_le packs c1 hp hj hl hz hres)) _
    _ = (packs.count - 1 + 39999) * Fintype.card E := by ring

end Pi1.Proof

end
