module

public import Pi2.Piop.Indicator

/-!
# The verifier's constants are the subspace polynomials

`crates/leanvm/rec/src/pi2/circuit.rs` (`coset_constants`, `vanishing`, `pair_constants`) and `pi2/verifier.rs`
(`Spec::of`, `normalised_constants`, `block_vanishing`), given `CantorOK`: the blocks' constants are the steps of
`U_s = span(β_r, …)` (`cosetConstants_map`), `vanishing` is `Z_(U_s)` (`kE_vanishing`), a pair's `z` is
`Ẑ_s(ω_base)` (`kE_specPair_z`), `block_vanishing`'s entry `s` is `Ẑ_s(t)` (`blockVanishing_getD_of`), so a pair's
denominator `d_p = Ẑ_s(t) + z_p` is `Ẑ_s(t + ω_base)` (`pairDen_eq`) and **the pair's indicator times `d_p` is
`w_m(t) = S^m(t)`** (`pairIndicator`).
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2 Polynomial

local notation "sq" => QuotientSecurity.sq

/-! ## The blocks' constants -/

theorem cosetConstants_succ (r n : Nat) :
    cosetConstants r (n + 1) = cosetConstants r n ++ [vanishing (beta (r + n)) (cosetConstants r n) n] := by
  simp only [cosetConstants, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_cosetConstants (r n : Nat) : (cosetConstants r n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cosetConstants_succ, List.length_append, ih, List.length_singleton]

/-- `kE` is the homomorphism `ofKHom`. -/
theorem kE_eq_ofKHom (x : K) : kE x = ofKHom x := rfl

/-- `vanishing` in `E`: the subspace polynomial of its first `s` constants. -/
theorem kE_vanishing_take (e : List K) (x : K) (s : Nat) :
    kE (vanishing x e s) = subZ ((e.take s).map kE) (kE x) := by
  rw [vanishing, foldl_vanishing, kE_eq_ofKHom, map_subZ]
  rfl

/-- **The blocks' constants are the steps of `U_s`.** -/
theorem cosetConstants_map (r n : Nat) : (cosetConstants r n).map kE = uSteps r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cosetConstants_succ, List.map_append, ih, List.map_singleton, uSteps_succ, kE_vanishing_take,
      List.take_of_length_le (by rw [length_cosetConstants]), ih]
    rfl

/-- **`vanishing` is `Z_(U_s)`.** -/
theorem kE_vanishing (r : Nat) {s count : Nat} (hs : s ≤ count) (x : K) :
    kE (vanishing x (cosetConstants r count) s) = zU r s (kE x) := by
  rw [kE_vanishing_take, List.map_take, cosetConstants_map, take_uSteps r hs]
  rfl

/-- `kE` commutes with a list's product. -/
theorem kE_prod (l : List K) : kE l.prod = (l.map kE).prod := map_list_prod ofKHom l

/-- **The normalisation** `Π_(j < s) e_j`. -/
theorem kE_norm (r : Nat) {s count : Nat} (hs : s ≤ count) :
    kE (((cosetConstants r count).take s).foldl (· * ·) 1) = zNorm r s := by
  rw [← List.prod_eq_foldl, kE_prod, List.map_take, cosetConstants_map, take_uSteps r hs]
  rfl

/-- **A pair's constant** `z · norm⁻¹ = Ẑ_s(ω_base)` (`pair_constants`). -/
theorem kE_pairConstants (r : Nat) {count : Nat} (p : Pair) (hs : p.logRows ≤ count) :
    kE ((pairConstants p r (cosetConstants r count)).1 * (pairConstants p r (cosetConstants r count)).2⁻¹) =
      zHat r p.logRows (omega (pairBase r p.firstRow p.role)) := by
  rw [kE_eq_ofKHom, map_mul, map_inv₀, ← kE_eq_ofKHom, ← kE_eq_ofKHom, pairConstants]
  dsimp only
  rw [kE_vanishing r hs, kE_norm r hs]
  rfl

/-! ## The verifier's view of the pairs -/

/-- The pairs of the verifier's view (`Spec::of`). -/
theorem specOf_pairs (c : Circuit) : (VerifierSpec.of c).pairs = c.pairs.map fun p ↦
    let (z, norm) := pairConstants p c.logRow (cosetConstants c.logRow (c.logN - c.logRow))
    ⟨p.logRows, z * norm⁻¹⟩ := rfl

theorem specOf_c (c : Circuit) :
    (VerifierSpec.of c).c = normalisedConstants (cosetConstants c.logRow (c.logN - c.logRow)) := rfl

theorem specOf_pair_getD (c : Circuit) {i : Nat} (hi : i < c.pairs.size) :
    (VerifierSpec.of c).pairs.getD i default =
      ⟨c.pairs[i].logRows, (pairConstants c.pairs[i] c.logRow (cosetConstants c.logRow (c.logN - c.logRow))).1 *
        (pairConstants c.pairs[i] c.logRow (cosetConstants c.logRow (c.logN - c.logRow))).2⁻¹⟩ := by
  rw [specOf_pairs, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi]
  rfl

/-- **A pair's `z` is `Ẑ_s(ω_base)`**, for a pair of at most `2^(m−r)` rows. -/
theorem kE_specPair_z (c : Circuit) {i : Nat} (hi : i < c.pairs.size)
    (hs : c.pairs[i].logRows ≤ c.logN - c.logRow) :
    kE ((VerifierSpec.of c).pairs.getD i default).z =
      zHat c.logRow c.pairs[i].logRows (omega (pairBase c.logRow c.pairs[i].firstRow c.pairs[i].role)) := by
  rw [specOf_pair_getD c hi]
  exact kE_pairConstants c.logRow c.pairs[i] hs

/-- The verifier's pair `i` has the circuit's pair's `logRows`. -/
theorem specPair_logRows (c : Circuit) {i : Nat} (hi : i < c.pairs.size) :
    ((VerifierSpec.of c).pairs.getD i default).logRows = c.pairs[i].logRows := by
  rw [specOf_pair_getD c hi]

/-! ## `normalised_constants` -/

theorem normalisedConstants_fold (e : List K) :
    e.foldl (fun (out, norm) x ↦ (out ++ [norm * x⁻¹], norm * x)) (([] : List K), (1 : K)) =
      ((List.range e.length).map fun j ↦ (e.take j).prod * (e.getD j 0)⁻¹, e.prod) := by
  induction e using List.reverseRecOn with
  | nil => rfl
  | append_singleton e x ih =>
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    simp only [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton]
    refine Prod.ext ?_ rfl
    simp only
    congr 1
    · apply List.map_congr_left
      intro j hj
      have hj := List.mem_range.mp hj
      rw [List.take_append_of_le_length hj.le, List.getD_append _ _ _ _ hj]
    · rw [List.take_left' rfl, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl

/-- **`normalised_constants`**: `c_j = Π_(i < j) e_i / e_j`. -/
theorem normalisedConstants_getD (e : List K) {j : Nat} (hj : j < e.length) :
    (normalisedConstants e).getD j 0 = (e.take j).prod * (e.getD j 0)⁻¹ := by
  rw [normalisedConstants, normalisedConstants_fold]
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-! ## `block_vanishing` -/

/-- The sequence an array of pushes holds: `x0`, then `F j` of the previous. -/
def seqOf (F : Nat → E → E) (x0 : E) : Nat → E
  | 0 => x0
  | j + 1 => F j (seqOf F x0 j)

theorem foldPush_eq (F : Nat → E → E) (x0 : E) (n : Nat) :
    (List.range n).foldl (fun zt j ↦ zt.push (F j zt.back!)) #[x0] =
      ((List.range (n + 1)).map (seqOf F x0)).toArray := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      show List.range (n + 1 + 1) = List.range (n + 1) ++ [n + 1] from List.range_succ,
      List.map_append, List.map_singleton, ← List.push_toArray]
    congr 1
    show F n _ = F n (seqOf F x0 n)
    congr 1
    rw [Array.back!, getElem!_pos _ _ (by simp)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, List.size_toArray, List.length_map,
      List.length_range, Nat.add_sub_cancel]

/-- `block_vanishing`'s entries. -/
theorem blockVanishing_getD (spec : VerifierSpec) (t : E) {s : Nat} (hs : s ≤ spec.maxLogRows) :
    (blockVanishing spec t).getD s 0 = seqOf (fun j z ↦ z + kE (spec.c.getD j 0) * (z * z)) t s := by
  have e : blockVanishing spec t = ((List.range (spec.maxLogRows + 1)).map
      (seqOf (fun j z ↦ z + kE (spec.c.getD j 0) * (z * z)) t)).toArray :=
    foldPush_eq (fun j z ↦ z + kE (spec.c.getD j 0) * (z * z)) t spec.maxLogRows
  rw [e, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

section Cantor

variable (h : CantorOK)
include h

/-- **`block_vanishing`'s recursion is `Ẑ_s`**: `Ẑ_(s+1) = Ẑ_s + (Π_(j<s) e_j / e_s) Ẑ_s²`. -/
theorem seqOf_zHat {r count : Nat} (hc : r + count ≤ extBasis) (t : E) (s : Nat) (hs : s ≤ count) :
    seqOf (fun j z ↦ z + kE ((normalisedConstants (cosetConstants r count)).getD j 0) * (z * z)) t s =
      zHat r s t := by
  induction s with
  | zero => simp [seqOf, zHat, zU, zNorm, uSteps, betaVecs, stepsOf_nil]
  | succ s ih =>
    have hlen : s < (cosetConstants r count).length := by rw [length_cosetConstants]; omega
    have hP := zNorm_ne_zero h s (show r + s ≤ extBasis by omega)
    have hκ := kappa_ne_zero h (show r + s < extBasis by omega)
    have hget : kE ((cosetConstants r count).getD s 0) = zU r s (kE (beta (r + s))) := by
      rw [← getD_uSteps r (show s < count by omega), ← cosetConstants_map, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (cosetConstants r count)[s]? <;> rfl
    have hcs : kE ((normalisedConstants (cosetConstants r count)).getD s 0) =
        zNorm r s * (zU r s (kE (beta (r + s))))⁻¹ := by
      rw [normalisedConstants_getD _ hlen, kE_eq_ofKHom, map_mul, map_inv₀, ← kE_eq_ofKHom, ← kE_eq_ofKHom,
        kE_prod, List.map_take, cosetConstants_map, take_uSteps r (by omega), hget]
      rfl
    show seqOf _ t s + _ * (seqOf _ t s * seqOf _ t s) = _
    have hZ1 : zU r (s + 1) t = zU r s t * (zU r s t + zU r s (kE (beta (r + s)))) := by
      rw [zU, uSteps_succ, subZ_append]; rfl
    have hN1 : zNorm r (s + 1) = zNorm r s * zU r s (kE (beta (r + s))) := by
      rw [zNorm, uSteps_succ, List.prod_append, List.prod_singleton]; rfl
    rw [ih (by omega), hcs, zHat, zHat, hZ1, hN1]
    field_simp
    ring

/-- **`block_vanishing`'s entry `s` is `Ẑ_s(t)`** in the verifier's view of a circuit. -/
theorem blockVanishing_getD_of (c : Circuit) (hm : c.logN ≤ extBasis) (hr : c.logRow ≤ c.logN) (t : E)
    {s : Nat} (hs : s ≤ (VerifierSpec.of c).maxLogRows) (hsr : s ≤ c.logN - c.logRow) :
    (blockVanishing (VerifierSpec.of c) t).getD s 0 = zHat c.logRow s t := by
  rw [blockVanishing_getD _ t hs, specOf_c]
  exact seqOf_zHat h (by omega) t s hsr

/-- **A pair's denominator** at `t`, as the verifier computes it (`Ẑ_s(t) + z`), is `Ẑ_s(t + ω_base)`. -/
theorem pairDen_eq (c : Circuit) (hm : c.logN ≤ extBasis) (hr : c.logRow ≤ c.logN) (t : E) {i : Nat}
    (hi : i < c.pairs.size) (hs : c.pairs[i].logRows ≤ c.logN - c.logRow)
    (hmax : c.pairs[i].logRows ≤ (VerifierSpec.of c).maxLogRows) :
    (blockVanishing (VerifierSpec.of c) t).getD ((VerifierSpec.of c).pairs.getD i default).logRows 0 +
        kE ((VerifierSpec.of c).pairs.getD i default).z =
      zHat c.logRow c.pairs[i].logRows (t + omega (pairBase c.logRow c.pairs[i].firstRow c.pairs[i].role)) := by
  rw [specPair_logRows c hi, blockVanishing_getD_of h c hm hr t hmax hs, kE_specPair_z c hi hs, zHat_add]

/-- **A pair's indicator, as the verifier sees it** (`spec = VerifierSpec.of c`, `sp = spec.pairs.getD i default`,
`d_p = Ẑ_s(t) + z_p` the verifier's denominator): a polynomial of degree `≤ N − 2^s`, one at the pair's positions
`(firstRow + y) 2^r + role`, `y < 2^s`, zero at the other positions below `N`, and `I_p(t) d_p = w_m(t) = S^m(t)` at
every `t` (so `I_p(t) = w_m(t) / d_p` off the pair's coset, where `d_p ≠ 0`). -/
theorem pairIndicator (c : Circuit) (hm : c.logN ≤ extBasis) {i : Nat} (hi : i < c.pairs.size)
    (hp : PairShape c.logN c.logRow c.pairs[i].logRows c.pairs[i].firstRow c.pairs[i].role)
    (hmax : c.pairs[i].logRows ≤ (VerifierSpec.of c).maxLogRows) :
    let I := indPoly c.logN c.logRow c.pairs[i].logRows c.pairs[i].firstRow c.pairs[i].role
    let sp := (VerifierSpec.of c).pairs.getD i default
    I.natDegree ≤ 2 ^ c.logN - 2 ^ c.pairs[i].logRows ∧
    (∀ j < 2 ^ c.logN, I.eval (omega j) =
      if InPair c.logRow c.pairs[i].logRows c.pairs[i].firstRow c.pairs[i].role j then 1 else 0) ∧
    ∀ t : E, I.eval t * ((blockVanishing (VerifierSpec.of c) t).getD sp.logRows 0 + kE sp.z) = sq^[c.logN] t := by
  have hsr : c.pairs[i].logRows ≤ c.logN - c.logRow := by have := hp.s_le; omega
  refine ⟨natDegree_indPoly_le hp, fun j hj ↦ indPoly_eval_omega h hp hj, fun t ↦ ?_⟩
  show _ * ((blockVanishing (VerifierSpec.of c) t).getD ((VerifierSpec.of c).pairs.getD i default).logRows 0 +
    kE ((VerifierSpec.of c).pairs.getD i default).z) = _
  rw [pairDen_eq h c hm hp.width t hi hsr hmax]
  exact indPoly_eval_mul h hp t

end Cantor

/-- info: 'Pi2.Piop.pairIndicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.pairIndicator

/-- info: 'Pi2.Piop.pairDen_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.pairDen_eq

end Pi2.Piop

end
