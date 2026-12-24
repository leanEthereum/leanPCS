module

public import Pi2.Complete.Algebra.Poly

/-!
# `h` of the honest prover

`Spec.Pi2.hValues`: position `i`'s `h` is `(w_i (α + σ_i) + p_i (α + ω_i)) / ((α + ω_i)(α + σ_i))`, `p_i` its push
(`pushAt`, the formula of the pair covering it, `pairCover`): the push of the PIOP (`pushPoly` at `ω_i`,
`pushAt_eq`). Off the poles, `h_i = w_i / (α + ω_i) + p_i / (α + ω_(σ(i)))`, so the balanced copy sums them to the
public side's `c(α)` (`sum_hValues`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound

/-! ## The pair covering a position -/

/-- What `pairCover`'s step writes at a position: the pair's index plus one where it covers it. -/
def CoversAt (r : Nat) (e : Pair × Nat) (j : Nat) : Prop :=
  ∃ y < 2 ^ e.1.logRows, j = (e.1.firstRow + y) * 2 ^ r + e.1.role

instance (r : Nat) (e : Pair × Nat) (j : Nat) : Decidable (CoversAt r e j) :=
  inferInstanceAs (Decidable (∃ y < 2 ^ e.1.logRows, j = (e.1.firstRow + y) * 2 ^ r + e.1.role))

/-- One pair's writes. -/
def coverStep (r : Nat) (a : Array Nat) (e : Pair × Nat) : Array Nat :=
  (List.range (2 ^ e.1.logRows)).foldl (fun a row ↦ a.set! ((e.1.firstRow + row) * 2 ^ r + e.1.role) (e.2 + 1)) a

theorem size_rowsFold (r : Nat) (p : Pair) (v : Nat) : ∀ (rows : List Nat) (a : Array Nat),
    (rows.foldl (fun a row ↦ a.set! ((p.firstRow + row) * 2 ^ r + p.role) v) a).size = a.size
  | [], _ => rfl
  | _ :: rows, a => by rw [List.foldl_cons, size_rowsFold r p v rows, Array.set!_eq_setIfInBounds,
      Array.size_setIfInBounds]

theorem getD_rowsFold (r : Nat) (p : Pair) (v j : Nat) : ∀ (rows : List Nat) (a : Array Nat), j < a.size →
    (rows.foldl (fun a row ↦ a.set! ((p.firstRow + row) * 2 ^ r + p.role) v) a).getD j 0 =
      if ∃ y ∈ rows, j = (p.firstRow + y) * 2 ^ r + p.role then v else a.getD j 0
  | [], _, _ => by simp
  | y :: rows, a, hj => by
    rw [List.foldl_cons, Array.set!_eq_setIfInBounds,
      getD_rowsFold r p v j rows _ (by rw [Array.size_setIfInBounds]; exact hj)]
    by_cases h1 : ∃ y' ∈ rows, j = (p.firstRow + y') * 2 ^ r + p.role
    · rw [ite_eq_left h1, ite_eq_left (let ⟨y', hy', e⟩ := h1; ⟨y', List.mem_cons_of_mem _ hy', e⟩)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = (p.firstRow + y) * 2 ^ r + p.role
      · rw [ite_eq_left ⟨y, List.mem_cons_self, h2⟩, h2, Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds_self_of_lt
          (by rw [← h2]; exact hj)]
        rfl
      · have hn : ¬ ∃ y' ∈ y :: rows, j = (p.firstRow + y') * 2 ^ r + p.role := by
          rintro ⟨y', hy', e⟩
          rcases List.mem_cons.mp hy' with rfl | hy'
          · exact h2 e
          · exact h1 ⟨y', hy', e⟩
        rw [ite_eq_right hn, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds_ne (Ne.symm h2)]

theorem getD_coverStep (r : Nat) (a : Array Nat) (e : Pair × Nat) {j : Nat} (hj : j < a.size) :
    (coverStep r a e).getD j 0 = if CoversAt r e j then e.2 + 1 else a.getD j 0 := by
  unfold coverStep CoversAt
  rw [getD_rowsFold r e.1 (e.2 + 1) j _ a hj]
  simp only [List.mem_range]
  congr

theorem size_coverStep (r : Nat) (a : Array Nat) (e : Pair × Nat) : (coverStep r a e).size = a.size :=
  size_rowsFold r e.1 _ _ a

theorem size_coverFold (r : Nat) : ∀ (L : List (Pair × Nat)) (a : Array Nat), (L.foldl (coverStep r) a).size = a.size
  | [], _ => rfl
  | e :: L, a => by rw [List.foldl_cons, size_coverFold r L, size_coverStep]

theorem getD_coverFold_none (r j : Nat) : ∀ (L : List (Pair × Nat)) (a : Array Nat), j < a.size →
    (∀ e ∈ L, ¬ CoversAt r e j) → (L.foldl (coverStep r) a).getD j 0 = a.getD j 0
  | [], _, _, _ => rfl
  | e :: L, a, hj, h => by
    rw [List.foldl_cons, getD_coverFold_none r j L _ (by rw [size_coverStep]; exact hj)
      fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'), getD_coverStep r a e hj, ite_eq_right (h e List.mem_cons_self)]

theorem getD_coverFold_one (r j : Nat) (e : Pair × Nat) (he : CoversAt r e j) :
    ∀ (L : List (Pair × Nat)) (a : Array Nat),
    j < a.size → e ∈ L → (∀ e' ∈ L, CoversAt r e' j → e' = e) → (L.foldl (coverStep r) a).getD j 0 = e.2 + 1
  | [], _, _, hm, _ => absurd hm List.not_mem_nil
  | x :: L, a, hj, hm, hu => by
    rw [List.foldl_cons]
    have hj' : j < (coverStep r a x).size := by rw [size_coverStep]; exact hj
    by_cases hL : e ∈ L
    · exact getD_coverFold_one r j e he L _ hj' hL fun e' he' hc ↦ hu e' (List.mem_cons_of_mem _ he') hc
    · have hx : x = e := by
        rcases List.mem_cons.mp hm with h | h
        · exact h.symm
        · exact absurd h hL
      subst hx
      rw [getD_coverFold_none r j L _ hj' fun e' he' hc ↦ hL (hu e' (List.mem_cons_of_mem _ he') hc ▸ he'),
        getD_coverStep r a _ hj, ite_eq_left he]

theorem pairCover_eq (c : Circuit) :
    pairCover c = c.pairs.toList.zipIdx.foldl (coverStep c.logRow) (Array.replicate (2 ^ c.logN) 0) := rfl

theorem coversAt_iff {c : Circuit} {k j : Nat} (hk : k < c.pairs.size) :
    CoversAt c.logRow (c.pairs[k], k) j ↔ InPairAt c k j := by
  unfold CoversAt InPairAt InPair
  rw [pairAt_eq c hk]

theorem mem_zipIdx_pairs {c : Circuit} {e : Pair × Nat} (he : e ∈ c.pairs.toList.zipIdx) :
    ∃ h : e.2 < c.pairs.size, e.1 = c.pairs[e.2] := by
  rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] at he
  have hlt : e.2 < c.pairs.size := by
    by_contra h
    rw [Array.getElem?_eq_none (by omega)] at he
    cases he
  rw [Array.getElem?_eq_getElem hlt] at he
  exact ⟨hlt, (Option.some.inj he).symm⟩

theorem mem_zipIdx_pairs_of {c : Circuit} {k : Nat} (hk : k < c.pairs.size) :
    (c.pairs[k], k) ∈ c.pairs.toList.zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList, Array.getElem?_eq_getElem hk]

/-- **The position's pair**, where one covers it. -/
theorem pairCover_getD_in {c : Circuit} (S : Shape c) {k j : Nat} (hk : k < c.pairs.size) (hj : j < 2 ^ c.logN)
    (hin : InPairAt c k j) : (pairCover c).getD j 0 = k + 1 := by
  rw [pairCover_eq]
  refine getD_coverFold_one c.logRow j (c.pairs[k], k) ((coversAt_iff hk).mpr hin) _ _ (by simpa using hj)
    (mem_zipIdx_pairs_of hk) fun e' he' hc ↦ ?_
  obtain ⟨hk', he1⟩ := mem_zipIdx_pairs he'
  have hc' : CoversAt c.logRow (c.pairs[e'.2], e'.2) j := by rw [← he1]; exact hc
  have := S.onePair j hj e'.2 hk' k hk ((coversAt_iff hk').mp hc') hin
  ext
  · rw [he1]; simp only [this]
  · exact this

/-- **No pair's position** is zero in the cover. -/
theorem pairCover_getD_none {c : Circuit} {j : Nat} (hj : j < 2 ^ c.logN)
    (hno : ∀ k < c.pairs.size, ¬ InPairAt c k j) : (pairCover c).getD j 0 = 0 := by
  rw [pairCover_eq, getD_coverFold_none c.logRow j _ _ (by simpa using hj) fun e he hc ↦ ?_]
  · simp [Array.getD_eq_getD_getElem?, hj]
  · obtain ⟨hk, he1⟩ := mem_zipIdx_pairs he
    have hc' : CoversAt c.logRow (c.pairs[e.2], e.2) j := by rw [← he1]; exact hc
    exact hno e.2 hk ((coversAt_iff hk).mp hc')

/-! ## The pushes on `V_m` -/

/-- **The prover's push is the PIOP's** on `V_m` (`h_on_v`'s `push`, `pushPoly`). -/
theorem pushAt_eq {c : Circuit} (S : Shape c) (w : Array K) (hw : w.size = 2 ^ c.logN) (gammas : Nat → E)
    {j : Nat} (hj : j < 2 ^ c.logN) :
    pushAt c (pairCover c) w gammas j = (pushPoly c (wPoly c.logN w) gammas).eval (omega j) := by
  have hm := S.logN_le_ext
  have hwP : ∀ i < 2 ^ c.logN, (wPoly c.logN w).eval (omega i) = kE (w.getD i 0) := fun i hi ↦ by
    rw [wPoly_eval_omega hm w hi, padTo_eq_self w hw]
  by_cases h : ∃ k < c.pairs.size, InPairAt c k j
  · obtain ⟨k, hk, hin⟩ := h
    rw [pushPoly_eval_inPair c cantorOK S.shaped (wPoly c.logN w) gammas hk hj hin
      (fun k' hk' h' ↦ S.onePair j hj k' hk' k hk h' hin), eval_exprPoly]
    unfold pushAt
    rw [pairCover_getD_in S hk hj hin]
    refine Formula_eval_congr _ (fun x hx ↦ ?_) gammas
    have hx := S.inRow k hk x hx
    obtain ⟨y, hy, rfl⟩ := hin
    have hps := S.shaped k hk
    have hrole := hps.role
    have hdvd : 2 ^ c.logRow ∣ ((pairAt c k).firstRow + y) * 2 ^ c.logRow := Dvd.intro_left _ rfl
    have hbase : (((pairAt c k).firstRow + y) * 2 ^ c.logRow + (pairAt c k).role) / 2 ^ c.logRow * 2 ^ c.logRow =
        ((pairAt c k).firstRow + y) * 2 ^ c.logRow := by
      rw [show ((pairAt c k).firstRow + y) * 2 ^ c.logRow + (pairAt c k).role =
          (pairAt c k).role + 2 ^ c.logRow * ((pairAt c k).firstRow + y) by ring,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hrole, zero_add]
    have hlt : ((pairAt c k).firstRow + y) * 2 ^ c.logRow + x < 2 ^ c.logN := by
      have h1 : (pairAt c k).firstRow + y + 1 ≤ 2 ^ (c.logN - c.logRow) := by
        have := hps.rows
        have : y + 1 ≤ 2 ^ (pairAt c k).logRows := hy
        omega
      have h2 : 2 ^ (c.logN - c.logRow) * 2 ^ c.logRow = 2 ^ c.logN := by
        rw [← pow_add, Nat.sub_add_cancel hps.width]
      calc ((pairAt c k).firstRow + y) * 2 ^ c.logRow + x < ((pairAt c k).firstRow + y) * 2 ^ c.logRow +
            2 ^ c.logRow := by omega
        _ = ((pairAt c k).firstRow + y + 1) * 2 ^ c.logRow := by ring
        _ ≤ 2 ^ (c.logN - c.logRow) * 2 ^ c.logRow := Nat.mul_le_mul_right _ h1
        _ = 2 ^ c.logN := h2
    rw [hbase, ← omega_xor cantorOK, Heap.add_eq_xor_of_dvd hdvd hrole, Nat.xor_assoc,
      ← Nat.xor_assoc (pairAt c k).role, Nat.xor_comm (pairAt c k).role x, Nat.xor_assoc, Nat.xor_self,
      Nat.xor_zero, ← Heap.add_eq_xor_of_dvd hdvd hx, hwP _ hlt]
    rfl
  · simp only [not_exists, not_and] at h
    unfold pushAt
    rw [pairCover_getD_none hj h, pushPoly_eval_free c cantorOK S.shaped _ _ hj h, hwP j hj]
    rfl

/-! ## `h` on `V_m` -/

theorem kappaValues_getD {c : Circuit} (hk : c.kappa = []) (i : Nat) : (kappaValues c).getD i 0 = 0 := by
  unfold kappaValues
  rw [hk, List.foldl_nil, Array.getD_eq_getD_getElem?]
  by_cases h : i < 2 ^ c.logN <;> simp [h]

theorem hValues_getD {c : Circuit} (S : Shape c) (w : Array K) (hw : w.size = 2 ^ c.logN) (α : E)
    (gammas : Nat → E) {i : Nat} (hi : i < 2 ^ c.logN) :
    (hValues c w α gammas).getD i 0 =
      (kE (w.getD i 0) * (α + omega (c.sigma.getD i 0)) +
          (pushPoly c (wPoly c.logN w) gammas).eval (omega i) * (α + omega i)) *
        ((α + omega i) * (α + omega (c.sigma.getD i 0)))⁻¹ := by
  unfold hValues
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hi, ↓reduceDIte, Option.getD_some]
  rw [pushAt_eq S w hw gammas hi, kappaValues_getD S.noKappa, kE_zero, add_zero]
  rfl

/-- **`h` off the poles**: `w_i / (α + ω_i) + p_i / (α + ω_(σ(i)))`. -/
theorem hValues_getD_eq {c : Circuit} (S : Shape c) (w : Array K) (hw : w.size = 2 ^ c.logN) {α : E}
    (gammas : Nat → E) {i : Nat} (hi : i < 2 ^ c.logN) (h1 : α + omega i ≠ 0)
    (h2 : α + omega (c.sigma.getD i 0) ≠ 0) :
    (hValues c w α gammas).getD i 0 = (wPoly c.logN w).eval (omega i) / (α + omega i) +
      (pushPoly c (wPoly c.logN w) gammas).eval (omega i) / (α + omega (c.sigma.getD i 0)) := by
  rw [hValues_getD S w hw α gammas hi, wPoly_eval_omega S.logN_le_ext w hi, padTo_eq_self w hw]
  field_simp

/-- **The balanced copy sums `h` to the public side's `c(α)`**, off the poles. -/
theorem sum_hValues {c : Circuit} (S : Shape c) (w : Array K) (hw : w.size = 2 ^ c.logN) (scalars : Array E)
    (hsat : Satisfies c (fun i ↦ c.sigma.getD i 0) scalars (wPoly c.logN w))
    (hσ : ∀ i < 2 ^ c.logN, c.sigma.getD i 0 ∈ tags (2 ^ c.logN) (VerifierSpec.of c).portTerms.length
      (tauOf (VerifierSpec.of c)))
    {α : E} (hα : ∀ k ∈ tags (2 ^ c.logN) (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c)),
      α + omega k ≠ 0) (γ : E) :
    ∑ i ∈ range (2 ^ c.logN), (hValues c w α (gammasOf (VerifierSpec.of c) γ)).getD i 0 =
      cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubAt c scalars γ) α := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hsum := lcSum_add_cOf omega hσ (fun i ↦ (wPoly c.logN w).eval (omega i)) (pushesAt c (wPoly c.logN w) γ)
    (pubAt c scalars γ) α
  rw [Finset.sum_eq_zero fun k hk ↦ by rw [hsat γ k hk, zero_div]] at hsum
  have hl : lcSum omega (2 ^ c.logN) (fun i ↦ c.sigma.getD i 0) (fun i ↦ (wPoly c.logN w).eval (omega i))
      (pushesAt c (wPoly c.logN w) γ) α =
      ∑ i ∈ range (2 ^ c.logN), (hValues c w α (gammasOf (VerifierSpec.of c) γ)).getD i 0 := by
    unfold lcSum
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    rw [hValues_getD_eq S w hw _ hi' (hα i (mem_union_left _ hi)) (hα _ (hσ i hi'))]
    rfl
  rw [← hl]
  linear_combination hsum - (cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
    (pubAt c scalars γ) α) * h2

end Pi2.Complete.Alg

end
