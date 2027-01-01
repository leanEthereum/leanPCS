-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Fips.NttZq
public import Mldsa.Ntt.Pointwise
public import LeanPCS.Spec.Mldsa.Fips204.Verify

/-!
# `Mldsa.Ntt`'s NTT is FIPS 204's

`Mldsa.Ntt` (the reference the circuit's lazy NTT is checked against) has its own NTT and inverse, over functions
`Fin 256 → R`, layer by layer; `Spec.Mldsa.Fips204` has Algorithms 41 and 42 as loops on `Vector Int 256`, reduced
mod `q`. Here, in `ZMod q`, coefficient by coefficient (`castP`), each layer of `Mldsa.Ntt` against FIPS's in its
closed form (`Mldsa.Fips.NttZq`), the twiddles equal (`zetas_cast`):

- `castP_ntt`: `NTT(w)` (FIPS) is `Mldsa.Ntt.ntt` of `w` (`toN_nttLayer`);
- `castP_intt`: `NTT⁻¹(ŵ)` (FIPS) is `Mldsa.Ntt.intt` of `ŵ`, Algorithm 42's layer `l` being FIPS's layer `7 − l`
  (`toN_inttLayer`);
- `castP_wApprox`: FIPS's `w'_approx` (`Spec.Mldsa.Fips204.wApprox`, Algorithm 8 step 9) is `Mldsa.Ntt.wApprox`, row
  by row, so `Mldsa.Ntt.w_eq_wApprox` (the pointwise check) gives FIPS's `w'_approx`; `wApprox_eq_of_castP`: an integer
  vector congruent to it mod `q` is it mod `q`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Fips

open Spec.Mldsa.Fips204

/-- A polynomial's coefficients in `ℤ_q`, as `Mldsa.Ntt`'s functions of `Fin 256` (`ZMod Mldsa.Ntt.q` is `ℤ_q`:
`Mldsa.Ntt.q` is FIPS's `q`, by definition). -/
def castP (w : Poly) : Fin 256 → Zq := fun s ↦ ((w[s] : Int) : Zq)

/-- A function of `Fin 256` as a function of `ℕ`, `0` past `255` (`Mldsa.Ntt.get`). -/
def toN (f : Fin 256 → Zq) : Nat → Zq := fun x ↦ Mldsa.Ntt.get f x

/-- `toZ` (`Mldsa.Fips.NttZq`'s view of a polynomial) is `toN ∘ castP`. -/
theorem toZ_eq (w : Poly) : toZ w = toN (castP w) := by
  funext x
  by_cases hx : x < 256
  · simp only [toZ, toN, getElem!_pos w x hx]
    rw [Mldsa.Ntt.get_lt _ hx]
    rfl
  · simp only [toZ, toN, getElem!_neg w x hx, Mldsa.Ntt.get, hx, ↓reduceDIte]
    rfl

/-- `toN` is injective. -/
theorem toN_inj {f g : Fin 256 → Zq} (h : toN f = toN g) : f = g := by
  funext s
  have := congrFun h s.val
  simpa only [toN, Mldsa.Ntt.get_fin] using this

/-- `toN f` is zero past `255`. -/
theorem toN_supported (f : Fin 256 → Zq) : Supported (toN f) := by
  intro x hx
  simp only [toN, Mldsa.Ntt.get, show ¬ x < 256 by omega, ↓reduceDIte]

/-- **The twiddles are FIPS's**: `Mldsa.Ntt.zetas m = zetas[m]` in `ZMod q`, `m < 256`. -/
theorem zetas_cast {m : Nat} (h : m < 256) :
    ((Mldsa.Ntt.zetas m : Nat) : Zq) = ((zetas[m]! : Int) : Zq) := by
  rw [cast_zetas h, Mldsa.Ntt.zetas, ZMod.natCast_mod, Nat.cast_pow, Int.cast_natCast]

/-- **A layer of `Mldsa.Ntt.ntt` is FIPS's** (in its closed form `nttLayerZ`). -/
theorem toN_nttLayer {ℓ : Nat} (hℓ : ℓ < 8) (f : Fin 256 → Zq) :
    toN (Mldsa.Ntt.nttLayer ℓ f) = nttLayerZ ℓ (toN f) := by
  funext x
  by_cases hx : x < 256
  · have hmem : ∀ y, y ∈ pairs (2 ^ ℓ) (2 ^ (7 - ℓ)) ↔ y < 256 ∧ Mldsa.Ntt.IsTop ℓ y := fun y ↦
      by rw [pairs_char (nttFacts hℓ).pos (pow_mul_pow hℓ), Mldsa.Ntt.IsTop, Mldsa.Ntt.len]
         interval_cases ℓ <;> omega
    have hpow : 2 ^ ℓ ≤ 128 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show ℓ ≤ 7 by omega)
      simpa using this
    have hlen : Mldsa.Ntt.len ℓ = 2 ^ (7 - ℓ) := rfl
    simp only [toN, nttLayerZ, layerForm]
    rw [Mldsa.Ntt.get_lt _ hx]
    unfold Mldsa.Ntt.nttLayer
    dsimp only
    by_cases ht : Mldsa.Ntt.IsTop ℓ x
    · have hb := Mldsa.Ntt.block_lt hℓ hx
      rw [ite_eq_left ht, ite_eq_left ((hmem x).2 ⟨hx, ht⟩), nv1, zetaN, Mldsa.Ntt.get_lt _ hx, Mldsa.Ntt.zIdx,
        zetas_cast (by omega), hlen]
    · obtain ⟨hle, ht', hz, -⟩ := Mldsa.Ntt.bot_geom hℓ hx ht
      have hb := Mldsa.Ntt.block_lt hℓ (show x - Mldsa.Ntt.len ℓ < 256 by omega)
      rw [ite_eq_right ht, ite_eq_right (fun h ↦ ht ((hmem x).1 h).2), ← hlen,
        ite_eq_left ⟨hle, (hmem _).2 ⟨by omega, ht'⟩⟩, nv2, zetaN, ← hz, Mldsa.Ntt.get_lt _ hx, Mldsa.Ntt.zIdx,
        zetas_cast (by omega), hlen]
  · rw [nttLayerZ, layerForm_supported (nttFacts hℓ) _ _ (toN_supported f) x (by omega)]
    exact toN_supported _ x (by omega)

/-- `Mldsa.Ntt.ntt`'s first `n ≤ 8` layers are FIPS's. -/
theorem toN_nttUpTo : ∀ n, n ≤ 8 → ∀ f : Fin 256 → Zq,
    toN (Mldsa.Ntt.nttUpTo n f) = (List.range n).foldl (fun g ℓ ↦ nttLayerZ ℓ g) (toN f)
  | 0, _, _ => rfl
  | n + 1, hn, f => by
    rw [Mldsa.Ntt.nttUpTo, toN_nttLayer (by omega), toN_nttUpTo n (by omega), List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]

/-- **The NTT**: `castP (NTT w) = Mldsa.Ntt.ntt (castP w)` (FIPS 204, Algorithm 41, both ways). -/
theorem castP_ntt (w : Poly) : castP (ntt w) = Mldsa.Ntt.ntt (castP w) := by
  apply toN_inj
  rw [← toZ_eq, toZ_ntt, toZ_eq, Mldsa.Ntt.ntt, toN_nttUpTo 8 le_rfl, nttZ]

/-- `toN` of a function times a constant. -/
theorem toN_mul (c : Zq) (f : Fin 256 → Zq) : toN (fun j ↦ c * f j) = fun x ↦ c * toN f x := by
  funext x
  by_cases hx : x < 256
  · simp only [toN, Mldsa.Ntt.get_lt _ hx]
  · simp only [toN, Mldsa.Ntt.get, hx, ↓reduceDIte, mul_zero]

/-- The inverse's twiddle at layer `7 − l` is `Mldsa.Ntt`'s at layer `l`: `−zetas[2^(l+1) − 1 − b]`. -/
theorem zetaI_eq {l : Nat} (hl : l < 8) (j : Nat) :
    zetaI (7 - l) j = -((Mldsa.Ntt.zetas (Mldsa.Ntt.zIdxInv l j) : Nat) : Zq) := by
  have e8 : 8 - (7 - l) = l + 1 := by omega
  have hpow : 2 ^ (l + 1) ≤ 256 := by interval_cases l <;> decide
  rw [zetaI, e8, Int.cast_neg, ← zetas_cast (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega))]
  rfl

/-- **A layer of `Mldsa.Ntt.intt` is FIPS's**: Algorithm 42's layer `l` (`len = 2^(7−l)`) is FIPS's layer `7 − l`, in
its closed form `inttLayerZ`. -/
theorem toN_inttLayer {l : Nat} (hl : l < 8) (f : Fin 256 → Zq) :
    toN (Mldsa.Ntt.inttLayer l f) = inttLayerZ (7 - l) (toN f) := by
  have e7 : 7 - (7 - l) = l := by omega
  funext x
  by_cases hx : x < 256
  · have hmem : ∀ y, y ∈ pairs (2 ^ l) (2 ^ (7 - l)) ↔ y < 256 ∧ Mldsa.Ntt.IsTop l y := fun y ↦
      by rw [pairs_char (nttFacts hl).pos (pow_mul_pow hl), Mldsa.Ntt.IsTop, Mldsa.Ntt.len]
         interval_cases l <;> omega
    have hlen : Mldsa.Ntt.len l = 2 ^ (7 - l) := rfl
    simp only [toN, inttLayerZ, layerForm, e7]
    rw [Mldsa.Ntt.get_lt _ hx]
    unfold Mldsa.Ntt.inttLayer
    dsimp only
    by_cases ht : Mldsa.Ntt.IsTop l x
    · rw [ite_eq_left ht, ite_eq_left ((hmem x).2 ⟨hx, ht⟩), iv1, Mldsa.Ntt.get_lt _ hx, hlen]
    · obtain ⟨hle, ht', -, hz⟩ := Mldsa.Ntt.bot_geom hl hx ht
      rw [ite_eq_right ht, ite_eq_right (fun h ↦ ht ((hmem x).1 h).2), ← hlen,
        ite_eq_left ⟨hle, (hmem _).2 ⟨by omega, ht'⟩⟩, iv2, zetaI_eq hl, hz,
        Mldsa.Ntt.get_lt _ hx]
  · rw [inttLayerZ, layerForm_supported (inttFacts (by omega)) _ _ (toN_supported f) x (by omega)]
    exact toN_supported _ x (by omega)

/-- `Mldsa.Ntt.intt`'s last `n ≤ 8` layers are FIPS's first `n`. -/
theorem toN_inttTail : ∀ n, n ≤ 8 → ∀ f : Fin 256 → Zq,
    toN (Mldsa.Ntt.inttTail n f) = (List.range n).foldl (fun g ℓ ↦ inttLayerZ (8 - n + ℓ) g) (toN f)
  | 0, _, _ => rfl
  | n + 1, hn, f => by
    have h0 : 8 - (n + 1) + 0 = 7 - n := by omega
    have h1 : ∀ ℓ, 8 - (n + 1) + (ℓ + 1) = 8 - n + ℓ := fun ℓ ↦ by omega
    rw [Mldsa.Ntt.inttTail, toN_inttTail n (by omega), toN_inttLayer (by omega), List.range_succ_eq_map,
      List.foldl_cons, List.foldl_map]
    simp only [h0, h1]

/-- **The inverse NTT**: `castP (NTT⁻¹ ŵ) = Mldsa.Ntt.intt (castP ŵ)` (FIPS 204, Algorithm 42, both ways). -/
theorem castP_intt (w : Poly) : castP (intt w) = Mldsa.Ntt.intt (castP w) := by
  apply toN_inj
  rw [← toZ_eq, toZ_intt, toZ_eq]
  unfold Mldsa.Ntt.intt
  rw [toN_mul, toN_inttTail 8 le_rfl, inttZ]
  simp only [Nat.sub_self, Nat.zero_add]

/-- `castP` of a coefficient-wise difference. -/
theorem castP_subPoly (a b : Poly) : castP (subPoly a b) = fun s ↦ castP a s - castP b s := by
  funext s
  simp only [castP, subPoly, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [cast_modQ, Int.cast_sub]

/-- `castP` of a coefficient-wise product. -/
theorem castP_mulNtt (a b : Poly) : castP (mulNtt a b) = fun s ↦ castP a s * castP b s := by
  funext s
  simp only [castP, mulNtt, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [cast_modQ, Int.cast_mul]

/-- `castP` of a coefficient-wise sum. -/
theorem castP_addPoly (a b : Poly) : castP (addPoly a b) = fun s ↦ castP a s + castP b s := by
  funext s
  simp only [castP, addPoly, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [cast_modQ, Int.cast_add]

/-- A fold of sums is the sum. -/
theorem castP_foldl_add (g : Nat → Poly) :
    ∀ n (init : Poly), castP ((List.range n).foldl (fun acc s ↦ addPoly acc (g s)) init) =
      fun x ↦ castP init x + ∑ s ∈ Finset.range n, castP (g s) x
  | 0, init => by
    funext x
    simp
  | n + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, castP_addPoly,
      castP_foldl_add g n init]
    funext x
    rw [Finset.sum_range_succ, add_assoc]

/-- **MatrixVectorNTT, a row** (Algorithm 48): `castP (Σ_s Â[r][s] ∘ ẑ[s]) = Σ_j castP Â[r][j] · castP ẑ[j]`. -/
theorem castP_rowTimes (row zHat : Vector Poly 7) :
    castP (rowTimes row zHat) = fun x ↦ ∑ j : Fin 7, castP row[j] x * castP zHat[j] x := by
  unfold rowTimes
  rw [castP_foldl_add]
  funext x
  have h0 : castP Poly.zero x = 0 := by
    simp only [castP, Poly.zero, Fin.getElem_fin, Vector.getElem_replicate, Int.cast_zero]
  rw [h0, zero_add, ← Fin.sum_univ_eq_sum_range (fun s ↦ castP (mulNtt row[s]! zHat[s]!) x) 7]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [castP_mulNtt, getElem!_pos row j.val j.isLt, getElem!_pos zHat j.val j.isLt]
  rfl

/-- `w'_approx`, row `r`, in `ℤ_q`: `Mldsa.Ntt.intt` of `Σ_j Â[r][j] ∘ Mldsa.Ntt.ntt z[j] − Mldsa.Ntt.ntt c ∘ t̂[r]`. -/
theorem castP_wApprox_zq (key : ExpandedKey) (c : Poly) (z : Vector Poly 7) (r : Fin 8) :
    castP (wApprox key c z)[r] = Mldsa.Ntt.intt fun s ↦
      ∑ j : Fin 7, castP key.aHat[r][j] s * Mldsa.Ntt.ntt (castP z[j]) s -
        Mldsa.Ntt.ntt (castP c) s * castP key.tHat[r] s := by
  rw [wApprox]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  rw [castP_intt, castP_subPoly, castP_rowTimes, castP_mulNtt]
  refine congrArg Mldsa.Ntt.intt (funext fun s ↦ ?_)
  dsimp only
  rw [castP_ntt]
  refine congrArg (· - _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [Fin.getElem_fin, Vector.getElem_map, castP_ntt]

/-- **`w'_approx` is `Mldsa.Ntt.wApprox`**: row `r` of FIPS 204's `NTT⁻¹(Â ∘ NTT(z) − NTT(c) ∘ t̂)`, in `ZMod q`, is
`Mldsa.Ntt.wApprox` of the key's row, `z` and `c`, the form `Mldsa.Ntt.w_eq_wApprox` concludes with. -/
theorem castP_wApprox (key : ExpandedKey) (c : Poly) (z : Vector Poly 7) (r : Fin 8) :
    castP (wApprox key c z)[r] =
      Mldsa.Ntt.wApprox (fun j : Fin 7 ↦ castP key.aHat[r][j]) (castP key.tHat[r]) (fun j : Fin 7 ↦ castP z[j])
        (castP c) :=
  castP_wApprox_zq key c z r

/-- FIPS's `w'_approx` has its coefficients in `[0, q)`. -/
theorem wApprox_canon (key : ExpandedKey) (c : Poly) (z : Vector Poly 7) (r : Fin 8) :
    Canon (wApprox key c z)[r] := by
  rw [wApprox]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact intt_canon _

/-- **An integer vector congruent to `w'_approx` is it mod `q`**: if `w_r ≡ Mldsa.Ntt.wApprox(…)` coefficient by
coefficient (`Mldsa.Ntt.w_eq_wApprox`), then `w_r mod q = w'_approx_r`. -/
theorem wApprox_eq_of_castP (key : ExpandedKey) (c : Poly) (z : Vector Poly 7) (w : Vector Poly 8)
    (hw : ∀ r : Fin 8, castP w[r] =
      Mldsa.Ntt.wApprox (fun j : Fin 7 ↦ castP key.aHat[r][j]) (castP key.tHat[r]) (fun j : Fin 7 ↦ castP z[j])
        (castP c))
    (r : Fin 8) : w[r].map modQ = (wApprox key c z)[r] := by
  refine eq_of_toZ (map_modQ_canon _) (wApprox_canon key c z r) ?_
  rw [toZ_map_modQ, toZ_eq, toZ_eq, hw r, castP_wApprox]

end Mldsa.Fips

end
