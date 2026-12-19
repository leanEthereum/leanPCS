-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the prover's pins' and rows' scalars (`quotientRaw`'s `rho`,
-- `pinInterpolantAt`, `evalLinearized`, `chain`) as the deployed instance's polynomials over `K`; the pins'
-- computations follow `Completeness5/Scalars.lean` (the verifier's side, over `E`).
import Completeness5.HonestQ1
import E2ECompleteness.PcsHValues

/-!
# The prover's pins and rows, as polynomials

On the deployed instance `P5`, for `x ∈ K`:

* `chain_eval`: `w₂₃(x)` (`chain`) is `Z'(x)`;
* `rho_eval`: off `T'`, `Z'(x) / Π_k (x + p_k)` is `(Z'/Z_{P'})(x)`;
* `pinInterp_eval`: `pinInterpolantAt` is the pins' Lagrange interpolant `v` (`Kc5.pinPoly`);
* `rows_eval`: `Z_{R'}(x + 1)` (`evalLinearized` of `rowsVanishing5 23`) is `Z_{R'+1}(x)`, given the verifier's
  form of the same fact over `E` (`rowsNextAt5 s 23 = Z_{R'+1}(s)`, `Completeness5/Scalars.lean`'s
  `rowsNext_vRows1`, the `τ` words evaluated by the kernel), taken here as the hypothesis `RowsNext5`.
-/

open Finset Polynomial
open LeanVM.Parameters LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain QuotientSecurity
open E2ECompleteness.Pcs

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership
  PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5.C5

/-- **The rows' polynomial, the verifier's form**: `rowsNextAt5 s 23 = Z_{R'+1}(s)` (`ScalarIface`'s second part;
`Completeness5/Scalars.lean`, `rowsNext_vRows1`). -/
def RowsNext5 : Prop := ∀ s : E, rowsNextAt5 s 23 = (Kc5.mapE (Kc5.vRows1 P5)).eval s

namespace HonestQ

theorem chain_eval (x : K) : (chain x 24).getD 23 0 = (Kc5.vT' P5).eval x := by
  rw [Bridge.Ntt.chain_getD _ (by norm_num), vT'_eval]

/-! ## The pins -/

theorem pinPoints5_getD {k : ℕ} (hk : k < 11) : pinPoints5.getD k 0 = point (2 * k + 1) := by
  unfold pinPoints5
  rw [PcsBridge.Kc3.getD_map_range _ (by exact hk)]

theorem pinPos_eq (k : Fin 11) : Kc5.pinPos P5 k = point (2 * k.val + 1) := by
  rw [Kc5Circuit.point_two_mul_add_one]
  rfl

theorem pinPos_injective : Function.Injective (Kc5.pinPos P5) := fun a b h => by
  rw [pinPos_eq, pinPos_eq] at h
  have := Kc5Circuit.point_injOn (by have : a.val < 11 := a.isLt; omega) (by have : b.val < 11 := b.isLt; omega) h
  exact Fin.ext (by omega)

theorem fold_pins (x : K) :
    List.foldl (fun acc p => acc * (x + p)) 1 pinPoints5 = ∏ y ∈ Kc5.pinSet P5, (x - y) := by
  unfold pinPoints5
  rw [List.foldl_map, show publicRows = 11 from rfl, PcsBridge.Kc3.foldl_mul_range, one_mul, Kc5.pinSet,
    prod_image fun a _ b _ h => pinPos_injective h, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [pinPos_eq, CharTwo.sub_eq_add]

theorem pinSet_sub : Kc5.pinSet P5 ⊆ P5.T' := by
  intro y hy
  obtain ⟨k, -, rfl⟩ := mem_image.mp hy
  exact Kc5.succ_mem P5 (P5.wiring.pins k)

/-- **`ρ = Z'/Π(x + p_k)` is `Z'/Z_{P'}`** off `T'`. -/
theorem rho_eval (x : K) (hx : x ∉ P5.T') :
    (Kc5.vT' P5).eval x * (List.foldl (fun acc p => acc * (x + p)) 1 pinPoints5)⁻¹ = (Kc5.cofPins P5).eval x := by
  have hev : ∀ S : Finset K, (∏ y ∈ S, (X - C y)).eval x = ∏ y ∈ S, (x - y) := fun S => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun y _ => by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hne : ∏ y ∈ Kc5.pinSet P5, (x - y) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy h0 =>
    hx (by rw [sub_eq_zero.mp h0]; exact pinSet_sub hy)
  unfold Kc5.vT' Kc5.cofPins
  rw [hev, hev, fold_pins, ← Finset.prod_sdiff pinSet_sub, mul_inv_cancel_right₀ hne]

/-! ## The pins' interpolant -/

local notation "pK" k:max => (point (2 * ((k : ℕ)) + 1) : K)

theorem prod_ite_erase {M : Type*} [CommMonoid M] (k : Fin 11) (f : Fin 11 → M) :
    ∏ j : Fin 11, (if (j : ℕ) = (k : ℕ) then 1 else f j) = ∏ j ∈ univ.erase k, f j := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), ite_eq_left rfl, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  exact ite_eq_right fun h => Finset.ne_of_mem_erase hj (Fin.ext h)

theorem pinWeights5_getD (k : Fin 11) :
    pinWeights5.getD k 0 = (∏ j ∈ univ.erase k, (pK k + pK j))⁻¹ := by
  unfold pinWeights5
  rw [PcsBridge.Kc3.getD_map_range _ (show k.val < publicRows from k.isLt)]
  congr 1
  rw [show publicRows = 11 from rfl,
    PcsBridge.Kc3.foldl_congr_mem _
      (fun acc j => acc * (if j = k.val then 1 else pinPoints5.getD k 0 + pinPoints5.getD j 0)) _
      (fun j _ acc => by split_ifs <;> simp), PcsBridge.Kc3.foldl_mul_range, one_mul,
    ← Fin.prod_univ_eq_prod_range (fun j => if j = k.val then 1 else pinPoints5.getD k 0 + pinPoints5.getD j 0),
    prod_ite_erase]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pinPoints5_getD k.isLt, pinPoints5_getD j.isLt]

theorem inner_eq (x : K) (k : Fin 11) :
    List.foldl (fun pr j => if j = (k : ℕ) then pr else pr * (x + pinPoints5.getD j 0)) 1 (List.range 11) =
      ∏ j ∈ univ.erase k, (x + pK j) := by
  rw [PcsBridge.Kc3.foldl_congr_mem _ (fun pr j => pr * (if j = k.val then 1 else x + pinPoints5.getD j 0)) _
      (fun j _ acc => by split_ifs <;> simp), PcsBridge.Kc3.foldl_mul_range, one_mul,
    ← Fin.prod_univ_eq_prod_range (fun j => if j = k.val then 1 else x + pinPoints5.getD j 0), prod_ite_erase]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pinPoints5_getD j.isLt]

/-- **The prover's pins' interpolant is `v`**, at every `x ∈ K`. -/
theorem pinInterp_eval (stmt : Statement) (x : K) :
    pinInterpolantAt (anchorValues stmt.words) x = (Kc5.pinPoly P5 (Kc5Deployed.stmtOf stmt)).eval x := by
  unfold pinInterpolantAt Kc5.pinPoly
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  rw [show publicRows = 11 from rfl, PcsBridge.Kc3.foldl_add_range, zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun k => pinWeights5.getD k 0 * anchorValues stmt.words k *
    List.foldl (fun pr j => if j = k then pr else pr * (x + pinPoints5.getD j 0)) 1 (List.range 11))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_eq x k, pinWeights5_getD k, Polynomial.eval_mul, Polynomial.eval_C]
  unfold Lagrange.basis Lagrange.basisDivisor
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, pinPos_eq, CharTwo.sub_eq_add]
  show _ = anchorValues stmt.words k * _
  ring

/-! ## The rows -/

theorem evalLinearized_eq (tau : List K) (y : K) :
    evalLinearized tau y = ∑ k ∈ range tau.length, tau.getD k 0 * S^[k] y := by
  unfold evalLinearized
  have hl1 : (chain y tau.length).length = tau.length := by
    rw [chain, Bridge.Ntt.chain_foldl]
    simp
  have key : ∀ (ws ts : List K) (n : ℕ), ws.length = n → ts.length = n → ∀ a : K,
      (ws.zip ts).foldl (fun acc (p : K × K) ↦ acc + p.2 * p.1) a =
        a + ∑ k ∈ range n, ts.getD k 0 * ws.getD k 0 := by
    intro ws
    induction ws with
    | nil => intro ts n h1 _ a; subst h1; simp
    | cons w ws ih =>
      intro ts n h1 h2 a
      rcases ts with _ | ⟨t, ts⟩
      · simp at h1 h2; omega
      · rcases n with _ | n
        · simp at h1
        simp only [List.zip_cons_cons, List.foldl_cons]
        rw [ih ts n (by simpa using h1) (by simpa using h2), sum_range_succ', add_assoc]
        simp [add_comm]
  rw [key _ tau tau.length hl1 rfl 0, zero_add]
  exact Finset.sum_congr rfl fun k hk => by rw [Bridge.Ntt.chain_getD _ (Finset.mem_range.mp hk)]

theorem rowsVanishing5_length : (rowsVanishing5 23).length = 23 := by
  simp only [rowsVanishing5, List.length_append, List.length_map, List.length_range, List.length_singleton]

theorem S_iterate_one (k : ℕ) : S^[k] (1 : K) = if k = 0 then 1 else 0 := by
  have h := Bridge.Ntt.iterate_betaAt (H.cantorUpTo (m := 28) le_rfl) (i := 0) (by norm_num) k
  rw [(H.cantorUpTo (m := 28) le_rfl).1] at h
  rw [h]
  by_cases hk : k = 0
  · subst hk; simp [(H.cantorUpTo (m := 28) le_rfl).1]
  · rw [ite_eq_right (by omega), ite_eq_right hk]

theorem wAt5_ofK (x : K) {k : ℕ} (hk : k ≤ 23) : wAt5 (ofK x) 23 k = ofK (S^[k] x) := by
  unfold wAt5
  rw [H.digitsOf_eq', PcsBridge.Kc3.getD_map_range _ (by omega), H.ofK_S_iterate]

/-- **`Z_{R'}(x + 1) = Z_{R'+1}(x)`** as the prover computes it, from the verifier's form. -/
theorem rows_eval (hR : RowsNext5) (x : K) :
    evalLinearized (rowsVanishing5 23) (x + 1) = (Kc5.vRows1 P5).eval x := by
  apply Kc5Deployed.ofK_injective
  show ofK _ = ofK _
  rw [ofK_eq ((Kc5.vRows1 P5).eval x), ← Kc5.mapE_eval, ← ofK_eq, ← hR, evalLinearized_eq, rowsVanishing5_length]
  rw [H.ofK_sum, show rowsNextAt5 (ofK x) 23 = (List.range 23).foldl
      (fun acc k ↦ acc + ofK ((rowsVanishing5 23).getD k 0) * wAt5 (ofK x) 23 k)
      (ofK ((rowsVanishing5 23).getD 0 0)) from rfl, PcsBridge.Kc3.foldl_add_range]
  have e1 : ∀ k ∈ range 23, ofK ((rowsVanishing5 23).getD k 0 * S^[k] (x + 1)) =
      ofK ((rowsVanishing5 23).getD k 0) * ofK (S^[k] x) +
        (if k = 0 then ofK ((rowsVanishing5 23).getD k 0) else 0) := by
    intro k _
    rw [Bridge.Ntt.S_eq_sq, sq_iterate_add, ← Bridge.Ntt.S_eq_sq, S_iterate_one, mul_add, Compose.Reduce.ofK_add,
      Compose.Reduce.ofK_mul, Compose.Reduce.ofK_mul]
    split_ifs <;> simp
  have e2 : ∀ k ∈ range 23, ofK ((rowsVanishing5 23).getD k 0) * wAt5 (ofK x) 23 k =
      ofK ((rowsVanishing5 23).getD k 0) * ofK (S^[k] x) := fun k hk => by
    rw [wAt5_ofK x (by simp at hk; omega)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib, Finset.sum_ite_eq' (range 23) 0,
    ite_eq_left (by simp), add_comm]

/-! ## Axioms -/

/-- info: 'PcsQuotient5.C5.HonestQ.rho_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rho_eval

/-- info: 'PcsQuotient5.C5.HonestQ.pinInterp_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pinInterp_eval

/-- info: 'PcsQuotient5.C5.HonestQ.rows_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rows_eval

end HonestQ

end PcsQuotient5.C5
