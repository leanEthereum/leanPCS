-- New here: the tree quotient is exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Prefix

/-!
# The tree quotient

`treeQuotient h T` divides `N = (T(w_1) + T · T(X + 1)) · w_1` (**`treeNum`**, `T` the heap's polynomial of its novel
coefficients) by `w_h`. At `ω_j`, `j < 2^h`: `w_1(ω_j) = ω_(j >> 1)`, which is zero for `j < 2`; otherwise the heap's
node `i = j >> 1` is the product of its children `2i, 2i + 1 = j, j ^ 1`, so `T(ω_i) + T(ω_j) T(ω_(j ^ 1))` is zero
(characteristic 2). **`treeQuotient_exact`**: on a heap whose inner nodes are their children's products, the
quotient is the `Q` with `N = Q · w_h`, its check holds, it fits its count `2^h + 1`.

Shared with the leaf quotients: **`exists_quot`** (a numerator vanishing on `V_d` is `nov q · w_d` with `q` zero from
the count on), **`quotientOn_congr`** (`quotientOn` reads its pieces only at the blocks' and the check's sizes).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Membership.Completeness.Novel (nov natDegree_nov_lt digit_monic digit_natDegree)
open Membership.Completeness.Honest (getD_ofFn)

/-! ## A numerator vanishing on `V_d` -/

/-- **A numerator vanishing on `V_d` is `nov q · w_d`**, `q` zero from `count` on, when its degree is below
`count + 2^d`. -/
theorem exists_quot {N : E[X]} {d count : ℕ} (hd : d ≤ 32) (hc : count ≤ 2 ^ 33)
    (hvan : ∀ j < 2 ^ d, N.eval (ofK (point j)) = 0) (hdeg : N.natDegree < count + 2 ^ d) :
    ∃ q : ℕ → E, (∀ a, count ≤ a → q a = 0) ∧ N = nov 0 basisSize q * digitPoly d := by
  have h36 : basisSize = 36 := rfl
  obtain ⟨Q, hNQ, hQ⟩ := div_of_vanishing (count := count) (by omega) hvan hdeg
  have h33 : (2 : ℕ) ^ 33 < 2 ^ basisSize := by rw [h36]; norm_num
  obtain ⟨q, hq, hqz⟩ := exists_nov basisSize Q (by
    rcases hQ with h | h
    · omega
    · rw [h, natDegree_zero]; positivity)
  refine ⟨q, fun a ha ↦ ?_, by rw [hq]; exact hNQ⟩
  by_cases hlt : a < 2 ^ basisSize
  · exact nov_coeff_zero basisSize q count (by rw [hq]; exact hQ) a hlt ha
  · exact hqz a (by omega)

/-! ## `quotientOn` reads its pieces at given sizes only -/

theorem foldl_congr_mem' {α β : Type} : ∀ (l : List α) (f g : β → α → β), (∀ a ∈ l, ∀ b, f b a = g b a) →
    ∀ b, l.foldl f b = l.foldl g b
  | [], _, _, _, _ => rfl
  | a :: l, f, g, h, b => by
    rw [List.foldl_cons, List.foldl_cons, h a (by simp) b]
    exact foldl_congr_mem' l f g (fun a' ha' ↦ h a' (by simp [ha'])) _

theorem prefixValues_congr {sizes : List ℕ} {base cap : ℕ} {piece piece' : ℕ → ℕ → Array E}
    (h : ∀ first, ∀ e ∈ sizes, piece first (min e cap) = piece' first (min e cap)) :
    prefixValues sizes base cap piece = prefixValues sizes base cap piece' := by
  unfold prefixValues
  apply foldl_congr_mem'
  rintro ⟨s, e⟩ hmem acc
  have he : e ∈ sizes := (List.of_mem_zip hmem).2
  simp only
  congr 1
  funext acc j
  rw [h _ e he]

/-- **`quotientOn` in its pieces**: two piece functions agreeing at the blocks' sizes and at the check's are the same
quotient. -/
theorem quotientOn_congr {sizes : List ℕ} {base g cap count : ℕ} {piece piece' : ℕ → ℕ → Array E}
    (h : ∀ first, ∀ e ∈ sizes, piece first (min e cap) = piece' first (min e cap))
    (hg : ∀ first, piece first g = piece' first g) :
    quotientOn sizes base g cap count piece = quotientOn sizes base g cap count piece' := by
  rw [quotientOn_eq, quotientOn_eq, prefixValues_congr h]
  simp only [hg]

/-! ## The tree's numerator -/

/-- The heap's polynomial from its novel coefficients. -/
noncomputable def heapPoly (h : ℕ) (novel : Array E) : E[X] := nov 0 h fun j ↦ novel.getD j 0

/-- **The tree quotient's numerator** `(T(w_1) + T · T(X + 1)) · w_1`. -/
noncomputable def treeNum (P : E[X]) : E[X] := (P.comp (digitPoly 1) + P * P.comp (X + 1)) * digitPoly 1

theorem ofK_point_xor_one (j : ℕ) : ofK (point j) + 1 = ofK (point (j ^^^ 1)) := by
  rw [Membership.Completeness.Honest.point_xor_one, ofK_add', ofK_one']

theorem treeNum_eval (P : E[X]) {j : ℕ} (hj : j < 2 ^ basisSize) :
    (treeNum P).eval (ofK (point j)) = (P.eval (ofK (point (j >>> 1))) +
      P.eval (ofK (point j)) * P.eval (ofK (point (j ^^^ 1)))) * ofK (point (j >>> 1)) := by
  have h1 : (digitPoly 1 : E[X]).eval (ofK (point j)) = ofK (point (j >>> 1)) := by
    rw [digitPoly_eval_ofK, iterate_pointK hj (by unfold basisSize; omega)]
  unfold treeNum
  rw [eval_mul, eval_add, eval_mul, eval_comp, eval_comp, h1, eval_add, eval_X, eval_one, ofK_point_xor_one]

theorem treeNum_natDegree {P : E[X]} {h : ℕ} (hP : P.natDegree < 2 ^ h) : (treeNum P).natDegree ≤ 2 ^ (h + 1) := by
  have hd1 : (digitPoly 1 : E[X]).natDegree = 2 := by rw [digit_natDegree]; norm_num
  have hx : (X + 1 : E[X]).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_X, natDegree_one]; omega
  have hc1 : (P.comp (digitPoly 1)).natDegree ≤ 2 * (2 ^ h - 1) := by
    refine natDegree_comp_le.trans ?_
    rw [hd1]; have : P.natDegree ≤ 2 ^ h - 1 := by omega
    nlinarith
  have hc2 : (P * P.comp (X + 1)).natDegree ≤ 2 * (2 ^ h - 1) := by
    refine natDegree_mul_le.trans ?_
    have : (P.comp (X + 1)).natDegree ≤ P.natDegree * 1 :=
      natDegree_comp_le.trans (Nat.mul_le_mul_left _ hx)
    omega
  unfold treeNum
  refine natDegree_mul_le.trans ?_
  rw [hd1]
  have := (natDegree_add_le (P.comp (digitPoly 1)) (P * P.comp (X + 1))).trans (max_le hc1 hc2)
  have hp : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  rw [pow_succ]
  omega

theorem xor_one_even (c : ℕ) : (2 * c) ^^^ 1 = 2 * c + 1 :=
  (add_eq_xor_of_dvd (e := 1) (by simp) (by norm_num)).symm

theorem xor_one_odd (c : ℕ) : (2 * c + 1) ^^^ 1 = 2 * c := by
  rw [← xor_one_even, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- **The numerator vanishes on `V_h`** when every inner node is its children's product. -/
theorem treeNum_vanishes {h : ℕ} (hh : 1 ≤ h) (hh36 : h ≤ basisSize) (heap : Array E) (hsize : heap.size = 2 ^ h)
    (hnode : ∀ i, 1 ≤ i → i < 2 ^ (h - 1) → heap.getD i 0 = heap.getD (2 * i) 0 * heap.getD (2 * i + 1) 0) :
    ∀ j < 2 ^ h, (treeNum (heapPoly h (coefficientsE h 0 heap))).eval (ofK (point j)) = 0 := by
  intro j hj
  have hb : 2 ^ h ≤ 2 ^ basisSize := Nat.pow_le_pow_right (by norm_num) hh36
  have hval : ∀ n < 2 ^ h, (heapPoly h (coefficientsE h 0 heap)).eval (ofK (point n)) = heap.getD n 0 := by
    intro n hn
    have := nov_coefficientsE hh36 0 heap hsize hn
    rwa [zero_add] at this
  rw [treeNum_eval _ (by omega)]
  have hsh : j >>> 1 = j / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  rcases Nat.eq_zero_or_pos (j >>> 1) with h0 | hpos
  · rw [h0, Membership.Claims.point_zero, ofK_zero', mul_zero]
  · have hhalf : 2 ^ h = 2 * 2 ^ (h - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hi : j / 2 < 2 ^ (h - 1) := by omega
    have hn := hnode (j / 2) (by omega) hi
    have hxor : j ^^^ 1 < 2 ^ h := by
      rcases Nat.even_or_odd' j with ⟨c, rfl | rfl⟩
      · rw [xor_one_even]; omega
      · rw [xor_one_odd]; omega
    rw [hval _ (by omega), hval _ hj, hval _ hxor, hsh, hn]
    rcases Nat.even_or_odd' j with ⟨c, rfl | rfl⟩
    · rw [xor_one_even, show 2 * c / 2 = c by omega, CharTwo.add_self_eq_zero, zero_mul]
    · rw [xor_one_odd, show (2 * c + 1) / 2 = c by omega, mul_comm (heap.getD (2 * c + 1) 0),
        CharTwo.add_self_eq_zero, zero_mul]

/-! ## The tree quotient -/

/-- `treeQuotient`'s piece. -/
def treePiece (h : ℕ) (heapNovel : Array E) (first p : ℕ) : Array E :=
  let at_ := valuesOnE h heapNovel first p
  let atS := valuesOnE h heapNovel (first >>> 1) (p - 1)
  Array.ofFn (n := 2 ^ p) fun i ↦
    let j := first + i.val
    (atS.getD (i.val >>> 1) 0 + at_.getD i.val 0 * at_.getD (i.val ^^^ 1) 0) * ofK (pointK (j >>> 1)) * wInv h j

theorem treeQuotient_eq (h : ℕ) (heapNovel : Array E) :
    treeQuotient h heapNovel = quotientOn [h, min 13 (h - 1)] (2 ^ (h + 1)) (min 6 (min 13 (h - 1))) h (2 ^ h + 1)
      (treePiece h heapNovel) := rfl

/-- **`treePiece`'s values** at a block of `2^p ≥ 2` points: the numerator's over `w_h`. -/
theorem treePiece_getD {h : ℕ} (hh36 : h ≤ basisSize) {heapNovel : Array E} (hs : heapNovel.size = 2 ^ h)
    {first p : ℕ} (hp : 1 ≤ p) (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) {i : ℕ}
    (hi : i < 2 ^ p) :
    (treePiece h heapNovel first p).getD i 0 =
      (treeNum (heapPoly h heapNovel)).eval (ofK (point (first + i))) * wInv h (first + i) := by
  obtain ⟨c, rfl⟩ := hdiv
  have hp2 : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  have hev : 2 ∣ 2 ^ p * c := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  unfold treePiece
  rw [getD_ofFn _ hi]
  simp only
  rw [treeNum_eval _ (by omega)]
  have hsh : ∀ n, n >>> 1 = n / 2 := fun n ↦ by rw [Nat.shiftRight_eq_div_pow, pow_one]
  -- the values at `ω_j`, `ω_(j ^ 1)`, `ω_(j >> 1)`
  have e1 := valuesOnE_getD hh36 heapNovel hs (first := 2 ^ p * c) (Dvd.intro c rfl) hlt hi
  have hxi : i ^^^ 1 < 2 ^ p := by
    rcases Nat.even_or_odd' i with ⟨d, rfl | rfl⟩
    · rw [xor_one_even]; omega
    · rw [xor_one_odd]; omega
  have e2 := valuesOnE_getD hh36 heapNovel hs (first := 2 ^ p * c) (Dvd.intro c rfl) hlt hxi
  have hxj : 2 ^ p * c + (i ^^^ 1) = (2 ^ p * c + i) ^^^ 1 := by
    rw [add_eq_xor_of_dvd (Dvd.intro c rfl) hxi, add_eq_xor_of_dvd (Dvd.intro c rfl) hi, Nat.xor_assoc]
  have hdiv' : 2 ^ (p - 1) ∣ (2 ^ p * c) >>> 1 := by
    rw [hsh, hp2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    exact Dvd.intro c rfl
  have hlt' : (2 ^ p * c) >>> 1 + 2 ^ (p - 1) ≤ 2 ^ basisSize := by rw [hsh]; omega
  have e3 := valuesOnE_getD hh36 heapNovel hs hdiv' hlt' (i := i >>> 1) (by rw [hsh]; omega)
  have hj : (2 ^ p * c) >>> 1 + i >>> 1 = (2 ^ p * c + i) >>> 1 := by
    rw [hsh, hsh, hsh]; obtain ⟨d, hd⟩ := hev; rw [hd]; omega
  rw [e1, e2, e3, hxj, hj, pointK_eq]
  rfl

/-- **The tree quotient is exact**: on a heap of `2^h` values (`2 ≤ h ≤ 30`) whose inner nodes are their children's
products, `treeQuotient h` of its novel coefficients is the `Q` with `treeNum T = Q · w_h`, `Q`'s coefficients `q`
zero from `2^h + 1` on; its check holds and it fits. -/
theorem treeQuotient_exact {h : ℕ} (hh : 2 ≤ h) (hh30 : h ≤ 30) (heap : Array E) (hsize : heap.size = 2 ^ h)
    (hnode : ∀ i, 1 ≤ i → i < 2 ^ (h - 1) → heap.getD i 0 = heap.getD (2 * i) 0 * heap.getD (2 * i + 1) 0) :
    ∃ q : ℕ → E, (∀ a, 2 ^ h + 1 ≤ a → q a = 0) ∧
      treeNum (heapPoly h (coefficientsE h 0 heap)) = nov 0 basisSize q * digitPoly h ∧
      (treeQuotient h (coefficientsE h 0 heap)).novel =
        Array.ofFn (n := 2 ^ h + 2 ^ min 13 (h - 1)) (fun a ↦ q a.val) ∧
      (treeQuotient h (coefficientsE h 0 heap)).holds = true ∧
      (treeQuotient h (coefficientsE h 0 heap)).fits = true := by
  have h36 : basisSize = 36 := rfl
  have hh36 : h ≤ basisSize := by rw [h36]; omega
  set novel := coefficientsE h 0 heap with hnovel
  have hs : novel.size = 2 ^ h := coefficientsE_size h 0 heap hsize
  have hP : (heapPoly h novel).natDegree < 2 ^ h := natDegree_nov_lt _ _
  have h30 : (2 : ℕ) ^ h ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hh30
  obtain ⟨q, hqc, hNQ⟩ := exists_quot (N := treeNum (heapPoly h novel)) (d := h) (count := 2 ^ h + 1) (by omega)
    (by have : (2 : ℕ) ^ 30 + 1 ≤ 2 ^ 33 := by norm_num
        omega)
    (treeNum_vanishes (by omega) hh36 heap hsize hnode)
    (by have := treeNum_natDegree hP; rw [pow_succ] at this; omega)
  refine ⟨q, hqc, hNQ, ?_⟩
  set m' := min 13 (h - 1) with hm'
  have hm1 : 1 ≤ m' := by omega
  have hmh : m' < h := by omega
  set g := min 6 m' with hg
  have hg1 : 1 ≤ g := by omega
  have hgm : g ≤ m' := min_le_right _ _
  -- the pieces at the sizes `quotientOn` reads, and the polynomial's values elsewhere
  let piece' : ℕ → ℕ → Array E := fun first p ↦
    if 1 ≤ p then treePiece h novel first p
    else Array.ofFn (n := 2 ^ p) fun i ↦ (nov 0 basisSize q).eval (ofK (point (first + i.val)))
  have hcongr : treeQuotient h novel =
      quotientOn [h, m'] (2 ^ (h + 1)) g h (2 ^ h + 1) piece' := by
    rw [treeQuotient_eq]
    apply quotientOn_congr
    · intro first e he
      have : 1 ≤ min e h := by simp at he; omega
      simp only [piece', if_pos this]
    · intro first; simp only [piece']; rw [if_pos (by omega)]
  rw [hcongr]
  have hT : T [h, m'] = 2 ^ h + 2 ^ m' := by simp [T]
  have hmlt : 2 ^ m' ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hmh.le
  have hglt : 2 ^ g ≤ 2 ^ m' := Nat.pow_le_pow_right (by norm_num) hgm
  have hbig : 2 ^ (h + 1) + T [h, m'] + 2 ^ g ≤ 2 ^ basisSize := by
    rw [hT, pow_succ, h36]
    have : (2 : ℕ) ^ 30 * 4 + 2 ^ 30 ≤ 2 ^ 36 := by norm_num
    omega
  have := quotientOn_exact (sizes := [h, m']) (base := 2 ^ (h + 1)) (g := g) (cap := h) (count := 2 ^ h + 1)
    (piece := piece') (q := q)
    (by simp; omega)
    (fun j hj ↦ by
      simp at hj
      interval_cases j <;> simp [ex] <;> omega)
    (by simp [ex])
    (by rw [hT, ← add_assoc]
        refine Nat.dvd_add (Nat.dvd_add ?_ ?_) ?_
        · exact Nat.pow_dvd_pow 2 (by omega)
        · exact Nat.pow_dvd_pow 2 (by omega)
        · exact Nat.pow_dvd_pow 2 hgm)
    hbig
    (by rw [hT]; have : 1 ≤ 2 ^ m' := Nat.one_le_two_pow; omega)
    hqc
    (by omega)
    (fun first p _ hdiv hge hle ↦ by
      by_cases hp : 1 ≤ p
      · simp only [piece', if_pos hp]
        refine ⟨Array.size_ofFn, fun i hi ↦ ?_⟩
        rw [treePiece_getD hh36 hs hp hdiv (by omega) hi, hNQ]
        have hjr : 2 ^ h ≤ first + i := by
          have : 2 ^ h ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact piece_of_div hh36 (by omega) hjr rfl
      · simp only [piece', if_neg hp]
        exact ⟨Array.size_ofFn, fun i hi ↦ getD_ofFn _ hi 0⟩)
  rw [hT] at this
  exact this

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.exists_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.exists_quot

/-- info: 'Pi1.Complete.Core.Quot.quotientOn_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.quotientOn_congr

/-- info: 'Pi1.Complete.Core.Quot.treeQuotient_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.treeQuotient_exact
