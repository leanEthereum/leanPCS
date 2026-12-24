module

public import Pi2.Complete.Algebra.QPoints
public import Pi2.Complete.Algebra.Batch
public import Pi2.Piop.S32

/-!
# `q` of the honest prover

`Spec.Pi2.qValues` at `D`'s point `x`: the prover's `Z_V`, indicators and group sums are the PIOP's pushes at `x`
(`Pi2.Piop.pushPoly_eval_t`), so the entry is `num(x) / Z_V(x)`, `num = D h + w (α + σ) + P (α + X)` (`qValues_getD`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound
open Base.Ntt (chain_getD iterate_betaAt cantorUpTo)

/-- **The numerator** `num = D h + w (α + σ) + P (α + X)` of `q`. -/
noncomputable def numPoly (c : Circuit) (wP σP hP : E[X]) (α : E) (gammas : Nat → E) : E[X] :=
  dPoly σP α * hP + wP * (C α + σP) + pushPoly c wP gammas * (C α + X)

theorem zvOffset_eq {m : Nat} (hm : m + 2 ≤ extBasis) :
    (Spec.Membership.chain (extensionOffset m) (m + 1)).getD m 0 = Spec.Membership.betaAt 1 := by
  have hb : m + 2 ≤ Spec.Membership.basisSize := hm
  rw [chain_getD _ (by omega), extensionOffset_eq, iterate_betaAt (cantorUpTo hb) (by omega), ite_eq_left (by omega),
    show m + 1 - m = 1 by omega]

theorem kE_dPoint_xor (m i k : Nat) : kE (dPoint m (i ^^^ k)) = kE (dPoint m i) + omega k := by
  unfold dPoint omega
  rw [point_xor_pi2, kE_add, kE_add, kE_add, add_assoc]
where
  point_xor_pi2 (a b : Nat) : point (a ^^^ b) = point a + point b := by
    rw [← membership_point_eq, ← membership_point_eq, ← membership_point_eq]
    exact Base.Novel.point_xor a b

theorem foldl_add_sum {M ι : Type} [AddCommMonoid M] (f : ι → M) : ∀ (l : List ι) (a : M),
    l.foldl (fun s p ↦ s + f p) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_add_sum f l, List.map_cons, List.sum_cons, add_assoc]

/-- **The prover's group sums at a point are the PIOP's pushes there**, the indicators `Z_V / d_p` and the cells
`w(x + ω_k)` given. -/
theorem groups_sum_eq {c : Circuit} (S : Shape c) (wP : E[X]) (gammas : Nat → E) (t : E)
    (ind : Nat → E) (hind : ∀ p < c.pairs.size, ind p = QuotientSecurity.sq^[c.logN] t / pairDen c t p)
    (cell : Nat → E) (hcell : ∀ k < 2 ^ c.logRow, cell k = wP.eval (t + omega k)) :
    ((VerifierSpec.of c).groups.map fun g ↦ (g.pairs.map ind).sum *
        (g.formula.eval (fun x ↦ cell (x ^^^ g.role)) gammas + wP.eval t)).sum =
      ∑ p ∈ range c.pairs.size,
        QuotientSecurity.sq^[c.logN] t / pairDen c t p * ((exprPoly c wP gammas p).eval t + wP.eval t) := by
  have hgroups : (VerifierSpec.of c).groups = groupsOf c := rfl
  rw [finset_sum_range_eq, ← sum_groupsOf]
  unfold gsum
  rw [← hgroups]
  refine congrArg List.sum (List.map_congr_left fun g hg ↦ ?_)
  rw [← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  obtain ⟨hlt, hkey, -⟩ := groupsOf_key c (hgroups ▸ hg) hp
  have hk : g.formula.eval (fun x ↦ cell (x ^^^ g.role)) gammas =
      (formulaAt c p).eval (fun x ↦ cell (x ^^^ c.pairs[p].role)) gammas := by
    have hf : formulaAt c p = c.formulas.getD c.pairs[p].formula default := by
      unfold formulaAt; rw [pairAt_eq c hlt]
    unfold pairKey at hkey
    by_cases hr : c.logRow ≥ 5
    · simp only [hr, ↓reduceIte, Prod.mk.injEq] at hkey
      rw [hkey.1, hkey.2, Formula_eval_shifted, hf]
      simp only [Nat.xor_zero]
    · simp only [hr, ↓reduceIte, Prod.mk.injEq] at hkey
      rw [hkey.1, hkey.2, hf]
  rw [hind p hlt, eval_exprPoly, hk, pairAt_eq c hlt]
  have hf : (formulaAt c p).eval (fun x ↦ cell (x ^^^ c.pairs[p].role)) gammas =
      (formulaAt c p).eval (fun x ↦ wP.eval (t + omega (x ^^^ c.pairs[p].role))) gammas := by
    refine Formula_eval_congr _ (fun x hx ↦ ?_) gammas
    have hx' := S.inRow p hlt x hx
    have hrole := (S.shaped p hlt).role
    rw [pairAt_eq c hlt] at hrole
    exact hcell _ (Nat.xor_lt_two_pow hx' hrole)
  rw [hf]

/-- The prover's `q` at point `i` of `D` is `numPoly` there divided by `Z_V`. -/
theorem qValues_getD {c : Circuit} (S : Shape c) (hrm : c.logRow ≤ c.logN)
    (hm : c.logN + 2 ≤ extBasis)
    (wP σP hP : E[X]) (wD sD kD : Array K) (hD : Array E) (α : E) (gammas : Nat → E) {i : Nat}
    (hi : i < 2 ^ (c.logN + 1))
    (hw : ∀ j < 2 ^ (c.logN + 1), kE (wD.getD j 0) = wP.eval (kE (dPoint c.logN j)))
    (hs : kE (sD.getD i 0) = σP.eval (kE (dPoint c.logN i))) (hk : kD.getD i 0 = 0)
    (hh : hD.getD i 0 = hP.eval (kE (dPoint c.logN i))) :
    (qValues (VerifierSpec.of c) wD sD kD hD α gammas).getD i 0 =
      (numPoly c wP σP hP α gammas).eval (kE (dPoint c.logN i)) /
        (QuotientSecurity.digitPoly c.logN).eval (kE (dPoint c.logN i)) := by
  have hmE : (VerifierSpec.of c).logN = c.logN := rfl
  unfold qValues
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hmE, hi, ↓reduceDIte, Option.getD_some, zvOffset_eq hm]
  set m := c.logN
  set t := kE (dPoint m i) with ht
  rw [show extensionOffset m + point i = dPoint m i from rfl, ← zv_dPoint hm hi, hk, kE_zero, add_zero, hh, hs]
  have hZt : QuotientSecurity.sq^[m] t ≠ 0 := by
    have := digitPoly_dPoint_ne hm hi
    rwa [QuotientSecurity.digitPoly_eval] at this
  have hpd : ∀ p < c.pairs.size, pairDen c t p ≠ 0 := fun p hp ↦ pairDen_ne S hZt hp
  -- the inverses
  set xs := (VerifierSpec.of c).pairs.map fun p ↦ (zhats (VerifierSpec.of c) (dPoint m i)).getD p.logRows 0 + p.z
  have hxs : ∀ p < c.pairs.size, kE (xs.getD p 0) = pairDen c t p := by
    intro p hp
    have hp' : p < (VerifierSpec.of c).pairs.size := by rw [specOf_pairs, Array.size_map]; exact hp
    have hget : xs.getD p 0 = (zhats (VerifierSpec.of c) (dPoint m i)).getD
        ((VerifierSpec.of c).pairs.getD p default).logRows 0 + ((VerifierSpec.of c).pairs.getD p default).z := by
      simp [xs, Array.getD_eq_getD_getElem?, hp']
    have hmax : ((VerifierSpec.of c).pairs.getD p default).logRows ≤ (VerifierSpec.of c).maxLogRows := by
      rw [specPair_logRows c hp]; exact logRows_le_maxLogRows c hp
    rw [hget, kE_add, zhats_getD _ _ hmax]
    rfl
  have hxs0 : ∀ p < xs.size, xs.getD p 0 ≠ 0 := by
    intro p hp
    have hp' : p < c.pairs.size := by simpa [xs, specOf_pairs] using hp
    intro h0
    apply hpd p hp'
    rw [← hxs p hp', h0, kE_zero]
  have hinv : ∀ p < c.pairs.size, kE (QuotientSecurity.sq^[m] (dPoint m i)) * kE ((batchInverse xs).getD p 0) =
      QuotientSecurity.sq^[m] t / pairDen c t p := by
    intro p hp
    have hp' : p < xs.size := by simpa [xs, specOf_pairs] using hp
    rw [batchInverse_getD xs hxs0 hp', show kE ((xs.getD p 0)⁻¹) = (kE (xs.getD p 0))⁻¹ from map_inv₀ ofKHom _,
      hxs p hp, kE_sq_iterate, div_eq_mul_inv]
  have hcell : ∀ k < 2 ^ c.logRow, kE (wD.getD (i ^^^ k) 0) = wP.eval (t + omega k) := by
    intro k hk
    have hk' : k < 2 ^ (m + 1) := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hw _ (Nat.xor_lt_two_pow hi hk'), kE_dPoint_xor]
  have hkl : ∀ (l : List Nat) (f : Nat → K), kE ((l.map f).sum) = (l.map fun p ↦ kE (f p)).sum := fun l f ↦ by
    rw [kE_eq_ofKHom, map_list_sum, List.map_map]; rfl
  have hkm : ∀ a b : K, kE (a * b) = kE a * kE b := fun a b ↦ map_mul ofKHom a b
  simp only [foldl_add_sum, zero_add, hkl, hkm]
  rw [hw i hi, ← ht, groups_sum_eq S wP gammas t
      (fun p ↦ kE (QuotientSecurity.sq^[m] (dPoint m i)) * kE ((batchInverse xs).getD p 0)) hinv
      (fun k ↦ kE (wD.getD (i ^^^ k) 0)) hcell,
    ← pushPoly_eval_t c cantorOK S.logN_le_ext S.shaped wP gammas t hpd]
  rw [show kE ((QuotientSecurity.sq^[m] (dPoint m i))⁻¹) = (QuotientSecurity.sq^[m] t)⁻¹ by
    rw [show kE ((QuotientSecurity.sq^[m] (dPoint m i))⁻¹) = (kE (QuotientSecurity.sq^[m] (dPoint m i)))⁻¹ from
      map_inv₀ ofKHom _, kE_sq_iterate]]
  unfold numPoly dPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_C, eval_X, QuotientSecurity.digitPoly_eval]
  rw [div_eq_mul_inv]
  ring

end Pi2.Complete.Alg

end
