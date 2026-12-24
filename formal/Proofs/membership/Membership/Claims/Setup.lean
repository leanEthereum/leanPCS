-- Ported from b928045d:formal/legacy/PcsBridge5/PcsBridge5/{Constants,Pins}.lean: leanVM module style, on `Spec.Membership`'s
-- `pinPoints`, `pinWeights`, `rowsVanishing`, `chain`, generic in the deployed wiring.
module

public import Membership.Claims.Tau
public import Membership.Claims.Mle
public import Base.QuotientSecurity.Concrete
public import Base.QuotientSecurity.Tables
public import LeanVM.Parameters.Field

/-!
# The deployed half domain's fixed polynomials, as the verifier evaluates them

On `P = Params.ofCantor5 cB 22 _ wiring` (`R' = span(β₁ … β₂₂)`, `T' = span(β₀ … β₂₂)`, `γ = β₂₃`), for any wiring
whose pin `k` is row `k`:

* `chain_getD`: the verifier's digits `chain s n` are `w_k(s) = S^k(s)`;
* **`vT'_eval`**: `Z'(s) = w₂₃(s)` (`digitPoly 23`: monic of degree `2^23`, zero on `T'`);
* **`vRows1_eval`**: `Z_{R'+1}(s)` is the verifier's `τ₀ + Σ_k τ_k w_k(s)` (`τ = rowsVanishing 23`, by `Tau`);
* **`kap_eq`**: `(Z'/Z_{P'})(s)(x + v(s)) = Z'(s) · pinned`, the verifier's barycentric `pinned`, the pins' positions
  being the statement's `pinPoints` (`pinPos_eq`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open Finset Polynomial

namespace Membership.Claims

open LeanVM.Parameters Spec.Membership QuotientSecurity
open Membership.F0 (cB R' rowE)
open Membership.F1 (Wiring pinCount)

/-! ## Generic facts -/

/-- The verifier's digits: entry `k < n` of `chain x n` is `S^k(x)`. -/
theorem chain_getD {F : Type} [Field F] (x : F) {n k : ℕ} (hk : k < n) : (Spec.Membership.chain x n).getD k 0 = QuotientSecurity.sq^[k] x := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      show (Spec.Membership.chain (x * x + x) n).getD k 0 = _
      rw [ih _ (by omega), Function.iterate_succ_apply]
      rfl

/-- `S(x + 1) = S(x)` in characteristic `2`, so `w_{k+1}(x + 1) = w_{k+1}(x)`. -/
theorem sq_iterate_succ_add_one {F : Type*} [Field F] [CharP F 2] (k : ℕ) (x : F) :
    QuotientSecurity.sq^[k + 1] (x + 1) = QuotientSecurity.sq^[k + 1] x := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  congr 1
  have two : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [QuotientSecurity.sq]
  linear_combination (x + 1) * two

theorem map_digitPoly (k : ℕ) : (digitPoly k : K[X]).map (algebraMap K E) = digitPoly k := by
  induction k with
  | zero => simp [digitPoly]
  | succ k ih => rw [digitPoly, digitPoly, Polynomial.map_comp, ih]; simp

/-- A table over `K`, read in `E`, holds the image of its polynomial. -/
theorem map_tablePoly {m : ℕ} (cK : (Fin m → Bool) → K) :
    (tablePoly cK).map (algebraMap K E) = tablePoly fun b => algebraMap K E (cK b) := by
  simp only [tablePoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, apply_ite,
    Polynomial.map_one, map_digitPoly]

theorem foldl_mul_eq_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (a : M) :
    ∀ l : List ℕ, l.foldl (fun acc k => acc * f k) a = a * (l.map f).prod
  | [] => by simp
  | k :: l => by rw [List.foldl_cons, foldl_mul_eq_prod f _ l, List.map_cons, List.prod_cons, mul_assoc]

theorem foldl_add_eq_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : M) :
    ∀ l : List ℕ, l.foldl (fun acc k => acc + f k) a = a + (l.map f).sum
  | [] => by simp
  | k :: l => by rw [List.foldl_cons, foldl_add_eq_sum f _ l, List.map_cons, List.sum_cons, add_assoc]

theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

theorem ofK_inv (a : K) : ofK a⁻¹ = (ofK a)⁻¹ := map_inv₀ (algebraMap K E) a

theorem ofK_prod {ι : Type*} (t : Finset ι) (f : ι → K) : ofK (∏ i ∈ t, f i) = ∏ i ∈ t, ofK (f i) :=
  map_prod (algebraMap K E) f t

/-! ## The parameters -/

variable (wiring : Wiring R')

/-- **The deployed half domain** with the wiring `wiring`: F1's `Params.ofCantor5` on the statement's basis. -/
noncomputable abbrev params : Membership.F1.Params K := Membership.F1.Params.ofCantor5 cB 22 (by decide) wiring

theorem params_R' : (params wiring).R' = R' := rfl

theorem params_γ : (params wiring).γ = betaAt 23 := rfl

theorem params_wiring : (params wiring).wiring = wiring := rfl

theorem T'_eq_image : (params wiring).T' = univ.image (cB.point : (Fin 23 → Bool) → K) :=
  Membership.F1.T'_eq cB 22

theorem point_inj23 : Function.Injective (cB.point : (Fin 23 → Bool) → K) := cB.point_injective (by decide)

theorem card_T' : (params wiring).T'.card = 2 ^ 23 := by
  rw [T'_eq_image, card_image_of_injective _ (point_inj23)]
  simp

/-- `S^m` vanishes on the span of the first `m` vectors. -/
theorem sq_iterate_cB {m : ℕ} (hm : m ≤ basisSize) (x : Fin m → Bool) : QuotientSecurity.sq^[m] (cB.point x) = 0 := by
  unfold CantorBasis.point
  rw [sq_iterate_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · rw [cB.iterate _ _ (by omega), ite_eq_right (by omega)]
  · exact sq_iterate_zero _

/-- **`Z' = w₂₃`.** -/
theorem vT'_eq : Membership.F1.vT' (params wiring) = digitPoly 23 := by
  obtain ⟨hmon, hdeg⟩ := digitPoly_monic_natDegree (F := K) 23
  have e := eq_prod_of_monic_of_roots hmon (by rw [hdeg]; simp) point_inj23
    fun x => by rw [digitPoly_eval]; exact sq_iterate_cB (by decide) x
  unfold Membership.F1.vT'
  rw [T'_eq_image, prod_image fun a _ b _ h => point_inj23 h, ← e]

/-- **`Z'(s) = w₂₃(s)`.** -/
theorem vT'_eval (s : E) : (Membership.F1.mapE (E := E) (Membership.F1.vT' (params wiring)) : E[X]).eval s = QuotientSecurity.sq^[23] s := by
  rw [vT'_eq, Membership.F1.mapE, map_digitPoly, digitPoly_eval]

/-! ## The rows' polynomial -/

/-- `τ` in `K`. -/
def tauK (k : Fin (22 + 1)) : K := (rowsVanishing 23).getD k 0

theorem getD_of_words {l : List K} {ws : List UInt64} (h : l.map K.lane = ws) (i : ℕ) :
    l.getD i 0 = K.ofLane (ws.getD i 0) := by
  subst h
  by_cases hi : i < l.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    rfl

theorem tauK_eq (k : ℕ) : (rowsVanishing 23).getD k 0 = K.ofLane (tauWords.getD k 0) :=
  getD_of_words rowsVanishing_23_lanes k

theorem tauK_last : tauK (Fin.last 22) = 1 := by
  unfold tauK; rw [tauK_eq]; decide +kernel

theorem sum_range_eq_list {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, ∑ k ∈ range n, f k = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, sum_range_eq_list f n]
    simp

/-- The rows' polynomial vanishes on `β_j`, `1 ≤ j ≤ 22`. -/
theorem rowsPoly_tauK_basis (j : ℕ) (hj : j < 23) (hj1 : 1 ≤ j) : (rowsPoly tauK).eval (cB.β j) = 0 := by
  rw [rowsPoly_eval]
  have e : ∀ k : Fin (22 + 1), tauK k * QuotientSecurity.sq^[(k : ℕ)] (cB.β j) =
      (if (k : ℕ) ≤ j then betaAt (j - k) else 0) * K.ofLane (tauWords.getD k 0) := by
    intro k
    rw [cB.iterate _ _ (show j < basisSize by unfold basisSize; omega), mul_comm, tauK, tauK_eq]
    rfl
  rw [Finset.sum_congr rfl fun k _ => e k, Fin.sum_univ_eq_sum_range (fun k => (if k ≤ j then betaAt (j - k) else 0) *
    K.ofLane (tauWords.getD k 0)) (22 + 1), sum_range_eq_list, tau_system j hj hj1]

/-- **`Z_{R'}` vanishes on `R' = span(β₁ … β₂₂)`.** -/
theorem rowsPoly_tauK_root (x : Fin 22 → Bool) :
    (rowsPoly tauK).eval (cB.point (Fin.cons false x : Fin 23 → Bool)) = 0 := by
  rw [rowsPoly_eval]
  unfold CantorBasis.point
  simp only [sq_iterate_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : (Fin.cons false x : Fin 23 → Bool) j = true
  · have h1 : 1 ≤ (j : ℕ) := by
      by_contra h
      have : j = 0 := Fin.ext (by simp; omega)
      rw [this, Fin.cons_zero] at hj
      exact Bool.false_ne_true hj
    simp only [hj, ite_true]
    rw [← rowsPoly_eval]
    exact rowsPoly_tauK_basis j j.isLt h1
  · simp [hj, sq_iterate_zero]

theorem cons_inj22 : Function.Injective (fun x : Fin 22 → Bool => cB.point (Fin.cons false x : Fin 23 → Bool)) :=
  fun _ _ h => Fin.cons_right_injective _ (point_inj23 h)

/-- **`Z_{R'} = ∏_{r ∈ R'} (X − r)`.** -/
theorem rowsPoly_eq_prod :
    rowsPoly tauK = ∏ x : Fin 22 → Bool, (X - C (cB.point (Fin.cons false x : Fin 23 → Bool))) := by
  obtain ⟨hmon, hdeg⟩ := rowsPoly_monic tauK tauK_last
  exact eq_prod_of_monic_of_roots hmon (by rw [hdeg]; simp) cons_inj22 rowsPoly_tauK_root

/-- The verifier's `Z_{R'+1}(s)`: `τ₀ + Σ_{k < 23} τ_k w_k(s)`. -/
def rowsNextAt (s : E) : E :=
  let tau := rowsVanishing 23
  let w := chain s 24
  (List.range 23).foldl (fun acc k ↦ acc + ofK (tau.getD k 0) * w.getD k 0) (ofK (tau.getD 0 0))

/-- **`Z_{R'+1}(s) = Z_{R'}(s + 1)`**, as the verifier evaluates it. -/
theorem vRows1_eval (s : E) :
    (Membership.F1.mapE (E := E) (Membership.F1.vRows1 (params wiring)) : E[X]).eval s = rowsNextAt s := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have hprod : (Membership.F1.mapE (E := E) (Membership.F1.vRows1 (params wiring)) : E[X]).eval s =
      ((rowsPoly tauK).map (algebraMap K E)).eval (s + 1) := by
    unfold Membership.F1.vRows1
    rw [params_R']
    unfold Membership.F0.R' Membership.F1.cantorR'
    rw [prod_image fun a _ b _ h => cons_inj22 h, rowsPoly_eq_prod,
      Membership.F1.mapE]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_add, map_one, Polynomial.map_add,
      Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_one]
    refine prod_congr rfl fun x _ => ?_
    linear_combination (-1 : E) * two
  have hmap : ∀ t : E, ((rowsPoly tauK).map (algebraMap K E)).eval t =
      ∑ k ∈ range 23, ofK ((rowsVanishing 23).getD k 0) * QuotientSecurity.sq^[k] t := by
    intro t
    rw [rowsPoly, Polynomial.map_sum, eval_finsetSum]
    rw [← Fin.sum_univ_eq_sum_range (fun k => ofK ((rowsVanishing 23).getD k 0) * QuotientSecurity.sq^[k] t) 23]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, map_digitPoly, Polynomial.eval_mul, Polynomial.eval_C,
      digitPoly_eval]
    rfl
  rw [hprod, hmap]
  unfold rowsNextAt
  simp only
  rw [foldl_add_eq_sum, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range,
    sum_range_succ' (fun k => ofK ((rowsVanishing 23).getD k 0) * QuotientSecurity.sq^[k] (s + 1)) 22,
    sum_range_succ' (fun e => ofK ((rowsVanishing 23).getD e 0) * (chain s 24).getD e 0) 22]
  · have hw : ∀ k ∈ range 22, ofK ((rowsVanishing 23).getD (k + 1) 0) * QuotientSecurity.sq^[k + 1] (s + 1) =
        ofK ((rowsVanishing 23).getD (k + 1) 0) * (chain s 24).getD (k + 1) 0 := fun k hk => by
      rw [sq_iterate_succ_add_one, chain_getD _ (by simp at hk; omega)]
    rw [sum_congr rfl hw, chain_getD _ (by norm_num)]
    simp only [Function.iterate_zero, id_eq]
    ring

/-! ## `γ` and the pins -/

theorem point_zero : point 0 = (0 : K) := by
  rw [Membership.F0.point_eq_sum_of_lt (M := 0) (by decide) (by norm_num)]
  simp

theorem point_two_pow_23 : point (2 ^ 23) = betaAt 23 := by
  have := Membership.F0.point_add_two_pow (k := 23) (m := 0) (by decide) (by norm_num)
  rwa [zero_add, point_zero, zero_add] at this

/-- The verifier's `γ + 1`: `gamma1 (2^23)`, the copy slot's shifted offset. -/
theorem gamma1_eq : gamma1 (2 ^ 23) = (params wiring).γ + 1 := by
  rw [gamma1, point_two_pow_23]; rfl

theorem pinPoints_getD {k : ℕ} (hk : k < 11) : pinPoints.getD k 0 = point (2 * k + 1) := by
  unfold pinPoints
  rw [getD_map_range _ _ (by exact hk)]

variable {wiring}

/-- **The pins' positions** are the statement's `p_k = point (2k + 1)`. -/
theorem pinPos_eq (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (k : Fin pinCount) : Membership.F1.pinPos (params wiring) k = pinPoints.getD k 0 := by
  show ((wiring.pins k : R') : K) + 1 = _
  rw [hpins k, Membership.F0.rowE_val, ← Membership.F0.point_two_mul_add_one,
    pinPoints_getD k.isLt]

theorem pinSet_sub : Membership.F1.pinSet (params wiring) ⊆ (params wiring).T' := by
  intro y hy
  obtain ⟨k, -, rfl⟩ := mem_image.mp hy
  exact mem_union_right _ (mem_image_of_mem _ ((params wiring).wiring.pins k).2)

/-- `∏_k (s + p_k)`. -/
noncomputable def nodE (s : E) : E := ∏ k : Fin pinCount, (s + ofK (pinPoints.getD k 0))

theorem prod_pinSet_eval (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (s : E) : ∏ y ∈ Membership.F1.pinSet (params wiring), (s - algebraMap K E y) = nodE s := by
  unfold Membership.F1.pinSet nodE
  rw [prod_image fun a _ b _ h => Membership.F1.pinPos_injective _ h]
  refine prod_congr rfl fun k _ => ?_
  rw [pinPos_eq hpins, CharTwo.sub_eq_add]
  rfl

/-- **`Z'(s) = (Z'/Z_{P'})(s) · Z_{P'}(s)`.** -/
theorem cofPins_mul_nodE (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (s : E) : (Membership.F1.mapE (E := E) (Membership.F1.cofPins (params wiring)) : E[X]).eval s * nodE s = QuotientSecurity.sq^[23] s := by
  rw [← vT'_eval wiring, ← prod_pinSet_eval hpins]
  have hsplit : Membership.F1.vT' (params wiring) =
      Membership.F1.cofPins (params wiring) * ∏ y ∈ Membership.F1.pinSet (params wiring), (X - C y) := by
    unfold Membership.F1.vT' Membership.F1.cofPins
    exact (prod_sdiff pinSet_sub).symm
  rw [hsplit]
  simp only [Membership.F1.mapE, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_prod, Polynomial.eval_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]

/-- The pins' points in `E`. -/
noncomputable def vE (k : Fin pinCount) : E := ofK (pinPoints.getD k 0)

theorem vE_eq (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (k : Fin pinCount) : vE k = algebraMap K E (Membership.F1.pinPos (params wiring) k) := by
  rw [vE, pinPos_eq hpins]; rfl

theorem vE_injective : Function.Injective vE := fun a b h => by
  have ha := a.isLt
  have hb := b.isLt
  unfold vE at h
  rw [pinPoints_getD ha, pinPoints_getD hb] at h
  have ha' : (a : ℕ) < 11 := ha
  have hb' : (b : ℕ) < 11 := hb
  have := Membership.F0.point_injOn (by omega) (by omega) ((algebraMap K E).injective h)
  exact Fin.ext (by omega)

/-- The statement's pin weights, in `E`. -/
theorem ofK_pinWeights {k : ℕ} (hk : k < 11) :
    ofK (pinWeights.getD k 0) =
      (∏ j ∈ (range 11).erase k, (ofK (pinPoints.getD k 0) + ofK (pinPoints.getD j 0)))⁻¹ := by
  unfold pinWeights
  rw [getD_map_range _ _ (by exact hk), ofK_inv]
  congr 1
  have hstep : ∀ l : List ℕ, ∀ a : K, l.foldl (fun acc j ↦ if j = k then acc else
      acc * (pinPoints.getD k 0 + pinPoints.getD j 0)) a =
      l.foldl (fun acc j ↦ acc * (if j = k then 1 else pinPoints.getD k 0 + pinPoints.getD j 0)) a := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons j l ih => intro a; simp only [List.foldl_cons]; rw [ih]; split_ifs <;> simp
  rw [show publicRows = 11 from rfl, hstep, foldl_mul_eq_prod, one_mul, ← List.prod_toFinset _ (List.nodup_range),
    List.toFinset_range, ofK_prod, ← Finset.prod_erase _ (a := k) (by simp)]
  refine prod_congr rfl fun j hj => ?_
  rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.ne_of_mem_erase hj)), ofK_add]

/-- The verifier's `pinned` at `s` for the pinned words `words` and the revealed `X = x` (`claimsAt`'s). -/
def pinnedAt (words : List K) (s x : E) : E :=
  let pinInverse (k : Nat) : E := (s + ofK (pinPoints.getD k 0))⁻¹
  (List.range publicRows).foldl
    (fun acc k ↦
      if k < publicWords then acc + ofK (words.getD k 0) * ofK (pinWeights.getD k 0) * pinInverse k
      else if anchorValues [] k = 0 then acc
      else acc + ofK (pinWeights.getD k 0 * anchorValues [] k) * pinInverse k)
    (x * (List.range publicRows).foldl (fun acc k ↦ acc * pinInverse k) 1)

/-- **The verifier's `pinned`** is `x / Z_{P'}(s)` plus the barycentric sum. -/
theorem pinnedAt_eq (words : List K) (s x : E) :
    pinnedAt words s x = x * (nodE s)⁻¹ +
      ∑ k : Fin pinCount, ofK (pinWeights.getD k 0 * anchorValues words k) * (s + vE k)⁻¹ := by
  have hstep : ∀ k ∈ List.range 11, ∀ acc : E,
      (if k < publicWords then
          acc + ofK (words.getD k 0) * ofK (pinWeights.getD k 0) * (s + ofK (pinPoints.getD k 0))⁻¹
        else if anchorValues [] k = 0 then acc
        else acc + ofK (pinWeights.getD k 0 * anchorValues [] k) * (s + ofK (pinPoints.getD k 0))⁻¹) =
      acc + ofK (pinWeights.getD k 0 * anchorValues words k) * (s + ofK (pinPoints.getD k 0))⁻¹ := by
    intro k _ acc
    split_ifs with h8 h0
    · simp only [anchorValues, h8, ite_true, ofK_mul]
      ring
    · have e : anchorValues words k = anchorValues [] k := by simp [anchorValues, h8]
      rw [e, h0, mul_zero, ofK_zero, zero_mul, add_zero]
    · have e : anchorValues words k = anchorValues [] k := by simp [anchorValues, h8]
      rw [e]
  have hcongr : ∀ (l : List ℕ) (a : E), (∀ k ∈ l, ∀ acc : E,
      (if k < publicWords then
          acc + ofK (words.getD k 0) * ofK (pinWeights.getD k 0) * (s + ofK (pinPoints.getD k 0))⁻¹
        else if anchorValues [] k = 0 then acc
        else acc + ofK (pinWeights.getD k 0 * anchorValues [] k) * (s + ofK (pinPoints.getD k 0))⁻¹) =
      acc + ofK (pinWeights.getD k 0 * anchorValues words k) * (s + ofK (pinPoints.getD k 0))⁻¹) →
      l.foldl (fun acc k ↦
        if k < publicWords then
          acc + ofK (words.getD k 0) * ofK (pinWeights.getD k 0) * (s + ofK (pinPoints.getD k 0))⁻¹
        else if anchorValues [] k = 0 then acc
        else acc + ofK (pinWeights.getD k 0 * anchorValues [] k) * (s + ofK (pinPoints.getD k 0))⁻¹) a =
      l.foldl (fun acc k ↦ acc + ofK (pinWeights.getD k 0 * anchorValues words k) *
        (s + ofK (pinPoints.getD k 0))⁻¹) a := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons j l ih =>
      intro a h
      simp only [List.foldl_cons]
      rw [h j List.mem_cons_self a]
      exact ih _ fun k hk => h k (List.mem_cons_of_mem _ hk)
  have hprod : (List.range 11).foldl (fun acc k => acc * (s + ofK (pinPoints.getD k 0))⁻¹) 1 = (nodE s)⁻¹ := by
    rw [foldl_mul_eq_prod, one_mul, nodE, ← prod_inv_distrib, ← List.prod_toFinset _ (List.nodup_range),
      List.toFinset_range, ← Fin.prod_univ_eq_prod_range (fun k => (s + ofK (pinPoints.getD k 0))⁻¹) 11]
  unfold pinnedAt
  simp only
  rw [show publicRows = 11 from rfl, hcongr _ _ hstep, hprod, foldl_add_eq_sum,
    ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range, ← Fin.sum_univ_eq_sum_range
      (fun k => ofK (pinWeights.getD k 0 * anchorValues words k) * (s + ofK (pinPoints.getD k 0))⁻¹) 11]
  rfl

theorem nodE_ne_zero {s : E} (hp : ∀ k < 11, s + ofK (pinPoints.getD k 0) ≠ 0) : nodE s ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => hp k k.isLt

/-- **The pins' term**: `(Z'/Z_{P'})(s)(x + v(s)) = Z'(s) · pinned`. -/
theorem kap_eq (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (words : List K) (s x : E) (hp : ∀ k < 11, s + ofK (pinPoints.getD k 0) ≠ 0) :
    (Membership.F1.mapE (E := E) (Membership.F1.cofPins (params wiring)) : E[X]).eval s *
        (x + (Membership.F1.mapE (E := E) (Membership.F1.pinPoly (params wiring) (fun k ↦ anchorValues words k.val)) :
          E[X]).eval s) =
      QuotientSecurity.sq^[23] s * pinnedAt words s x := by
  set f : E[X] := Membership.F1.mapE (Membership.F1.pinPoly (params wiring) (fun k ↦ anchorValues words k.val))
    with hf
  have hN := nodE_ne_zero hp
  have hne : ∀ i ∈ (univ : Finset (Fin pinCount)), s ≠ vE i := fun i _ h => by
    have := hp i i.isLt
    rw [show ofK (pinPoints.getD i 0) = vE i from rfl, ← h, CharTwo.add_self_eq_zero] at this
    exact this rfl
  have hdeg : f.degree < (univ : Finset (Fin pinCount)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    have : f.natDegree ≤ 10 := natDegree_map_le.trans (Membership.F1.natDegree_pinPoly_le (params wiring) _)
    exact_mod_cast (show f.natDegree < 11 by omega)
  have hval : ∀ i, f.eval (vE i) = ofK (anchorValues words i.val) := fun i => by
    rw [hf, vE_eq hpins, Membership.F1.mapE, eval_map, eval₂_at_apply, Membership.F1.pinPoly_eval_pin]; rfl
  have hfs : f.eval s = nodE s * ∑ i, Lagrange.nodalWeight univ vE i * (s - vE i)⁻¹ *
      ofK (anchorValues words i.val) := by
    rw [Lagrange.eq_interpolate (vE_injective.injOn) hdeg, Lagrange.eval_interpolate_not_at_node _ hne,
      Lagrange.eval_nodal]
    simp only [hval]
    rw [show ∏ i ∈ (univ : Finset (Fin pinCount)), (s - vE i) = nodE s from by
      unfold nodE vE; exact prod_congr rfl fun k _ => CharTwo.sub_eq_add _ _]
  have hcof : (Membership.F1.mapE (E := E) (Membership.F1.cofPins (params wiring)) : E[X]).eval s = QuotientSecurity.sq^[23] s * (nodE s)⁻¹ := by
    rw [← cofPins_mul_nodE hpins s, mul_assoc, mul_inv_cancel₀ hN, mul_one]
  have hw : ∀ i : Fin pinCount, Lagrange.nodalWeight univ vE i = ofK (pinWeights.getD i 0) := fun i => by
    rw [ofK_pinWeights i.isLt, Lagrange.nodalWeight, prod_inv_distrib]
    refine congrArg (·⁻¹) ?_
    refine Finset.prod_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h), Finset.mem_range.mpr j.isLt⟩
    · intro a _ b _ h
      exact Fin.ext h
    · intro j hj
      have hj11 : j < 11 := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
      exact ⟨⟨j, hj11⟩, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (congrArg Fin.val h),
        mem_univ _⟩, rfl⟩
    · intro j _
      rw [CharTwo.sub_eq_add]
      rfl
  rw [hcof, hfs, pinnedAt_eq]
  have hsum : ∑ i, Lagrange.nodalWeight univ vE i * (s - vE i)⁻¹ * ofK (anchorValues words i.val) =
      ∑ k : Fin pinCount, ofK (pinWeights.getD k 0 * anchorValues words k) * (s + vE k)⁻¹ :=
    sum_congr rfl fun i _ => by
      rw [hw, CharTwo.sub_eq_add, ofK_mul]
      ring
  rw [hsum]
  field_simp

end Membership.Claims

/-- info: 'Membership.Claims.vRows1_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Claims.vRows1_eval

/-- info: 'Membership.Claims.kap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Claims.kap_eq

end
