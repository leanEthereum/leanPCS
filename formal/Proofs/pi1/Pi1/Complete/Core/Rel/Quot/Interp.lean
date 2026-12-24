-- New here: the prover's prefix interpolation is exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Values

/-!
# `interpolatePrefix` interpolates

`Spec.Pi1.Prover.interpolatePrefix sizes base values`, on blocks `ω_(s_j) + V_(e_j)` (`e_j` strictly decreasing,
`2^(e_0 + 1) ∣ base`), returns the novel coefficients of the polynomial of degree below `T = Σ 2^(e_j)` through the
values (**`interpolatePrefix_eq`**): with `f_j a = q (S_j + a)` (`S_j = Σ_(k<j) 2^(e_k)`) and `R_j` its polynomial,
`R_j = Q_j + w_(e_j) R_(j+1)` (`R_split`); on block `j`, `w_(e_j) = λ_j` and the transform gives
`U_j = Q_j + λ_j R_(j+1)`; on the later blocks `w_(e_j) = λ_j + 1`, so adding `U_j` turns `R_j` into `R_(j+1)`; the
back substitution `Q_j = U_j + λ_j R_(j+1)` gives the coefficients.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Base.Novel (nov nov_split nov_extend nov_add nov_congr nov_smul)
open Base.Novel (getD_ofFn)

/-! ## Array updates -/

theorem getD_modify (xs : Array E) (i j : ℕ) (f : E → E) :
    (xs.modify i f).getD j 0 = if i = j ∧ j < xs.size then f (xs.getD j 0) else xs.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
  by_cases hij : i = j
  · subst hij
    by_cases hs : i < xs.size
    · rw [Array.getElem?_eq_getElem hs]; simp [hs]
    · rw [Array.getElem?_eq_none (by omega)]; simp [hs]
  · simp [hij]

/-- **Adding `g` on the positions `off … off + n − 1`.** -/
theorem range_modify (off n : ℕ) (g : ℕ → E) (cur : Array E) (hsz : off + n ≤ cur.size) :
    ((List.range n).foldl (fun cur i ↦ cur.modify (off + i) (· + g i)) cur).size = cur.size ∧
    ∀ idx, ((List.range n).foldl (fun cur i ↦ cur.modify (off + i) (· + g i)) cur).getD idx 0 =
      cur.getD idx 0 + (if off ≤ idx ∧ idx < off + n then g (idx - off) else 0) := by
  induction n with
  | zero => refine ⟨rfl, fun idx ↦ ?_⟩; simp
  | succ n ih =>
    obtain ⟨hs, hg⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Array.size_modify, hs], fun idx ↦ ?_⟩
    rw [getD_modify, hs, hg]
    by_cases h1 : off + n = idx
    · subst h1
      have h0 : off + n < cur.size := by omega
      have c1 : ¬ (off ≤ off + n ∧ off + n < off + n) := by omega
      have c2 : off ≤ off + n ∧ off + n < off + (n + 1) := by omega
      simp only [h0, c1, c2, and_self, ↓reduceIte, add_zero, Nat.add_sub_cancel_left]
      have c4 : ¬ (True ∧ off + n < off + n) := by omega
      simp only [c4, ↓reduceIte, add_zero]
    · have c : ¬ (off + n = idx ∧ idx < cur.size) := by tauto
      simp only [c, ↓reduceIte]
      congr 1
      by_cases h2 : off ≤ idx ∧ idx < off + n
      · have c3 : off ≤ idx ∧ idx < off + (n + 1) := by omega
        simp only [h2, c3, ↓reduceIte]
      · have c3 : ¬ (off ≤ idx ∧ idx < off + (n + 1)) := by omega
        simp only [h2, c3, ↓reduceIte]

/-! ## The blocks -/

section Blocks

variable (sz : List ℕ)

/-- `S_j`: the coefficients before block `j`. -/
def S (j : ℕ) : ℕ := ((sz.take j).map (2 ^ ·)).sum

/-- `T`: all the coefficients. -/
def T : ℕ := (sz.map (2 ^ ·)).sum

/-- Block `j`'s size exponent. -/
def ex (j : ℕ) : ℕ := sz.getD j 0

/-- No coefficients come before block `0`. -/
theorem S_zero : S sz 0 = 0 := by simp [S]

/-- `S` grows by `2^(ex j)` at block `j`. -/
theorem S_succ {j : ℕ} (hj : j < sz.length) : S sz (j + 1) = S sz j + 2 ^ ex sz j := by
  unfold S ex
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem T_sub_S (j : ℕ) : T sz = S sz j + ((sz.drop j).map (2 ^ ·)).sum := by
  unfold T S
  conv_lhs => rw [← List.take_append_drop j sz]
  rw [List.map_append, List.sum_append]

/-- `S sz j ≤ T sz`. -/
theorem S_le_T (j : ℕ) : S sz j ≤ T sz := by rw [T_sub_S sz j]; omega

theorem S_mono {j k : ℕ} (h : j ≤ k) : S sz j ≤ S sz k := by
  unfold S
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  omega

/-- A strictly decreasing list of exponents below `E` sums to less than `2^E`. -/
theorem sum_pow_lt : ∀ (L : List ℕ) (E : ℕ), L.Pairwise (· > ·) → (∀ a ∈ L, a < E) → (L.map (2 ^ ·)).sum < 2 ^ E
  | [], E, _, _ => by simp
  | a :: L, E, hd, hlt => by
    rw [List.pairwise_cons] at hd
    have ha := hlt a (by simp)
    have h1 := sum_pow_lt L a hd.2 fun b hb ↦ hd.1 b hb
    rw [List.map_cons, List.sum_cons]
    calc 2 ^ a + (L.map (2 ^ ·)).sum < 2 ^ a + 2 ^ a := by omega
      _ = 2 ^ (a + 1) := by ring
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) ha

variable {sz}

/-- **What follows block `j` is shorter than it**: `T − S_(j+1) < 2^(e_j)`. -/
theorem tail_lt (hd : sz.Pairwise (· > ·)) {j : ℕ} (hj : j < sz.length) :
    T sz - S sz (j + 1) < 2 ^ ex sz j := by
  rw [T_sub_S sz (j + 1), Nat.add_sub_cancel_left]
  apply sum_pow_lt _ _ (hd.sublist (List.drop_sublist _ _))
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [List.getElem_drop]
  unfold ex
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.pairwise_iff_getElem.mp hd j (j + 1 + i) hj (by simp at hi; omega) (by omega)

/-- Every later exponent is smaller. -/
theorem ex_lt (hd : sz.Pairwise (· > ·)) {j k : ℕ} (hjk : j < k) (hk : k < sz.length) : ex sz k < ex sz j := by
  unfold ex
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  exact List.pairwise_iff_getElem.mp hd j k (by omega) hk hjk

/-- `2^(e_j + 1) ∣ S_j`: the blocks before `j` are larger. -/
theorem dvd_S (hd : sz.Pairwise (· > ·)) {j : ℕ} (hj : j < sz.length) : 2 ^ (ex sz j + 1) ∣ S sz j := by
  have : ∀ k ≤ j, 2 ^ (ex sz j + 1) ∣ S sz k := by
    intro k hk
    induction k with
    | zero => rw [S_zero]; exact dvd_zero _
    | succ k ih =>
      rw [S_succ sz (by omega)]
      exact Nat.dvd_add (ih (by omega)) (Nat.pow_dvd_pow 2 (ex_lt hd (by omega) hj))
  exact this j le_rfl

/-- The coefficients before the end are all `T` of them. -/
theorem S_length : S sz sz.length = T sz := by unfold S T; rw [List.take_length]

/-- The starts: `prefixStarts sizes base = [base + S_0, base + S_1, …]`. -/
theorem prefixStarts_eq (base : ℕ) :
    prefixStarts sz base = (List.range sz.length).map fun k ↦ base + S sz k := by
  unfold prefixStarts
  suffices h : ∀ (L : List ℕ) (acc : Array ℕ) (at0 : ℕ), (L.foldl (fun (acc, at_) e ↦ (acc.push at_, at_ + 2 ^ e))
      (acc, at0)).1.toList = acc.toList ++ (List.range L.length).map fun k ↦ at0 + S L k by
    simpa using h sz #[] base
  intro L
  induction L with
  | nil => intro acc at0; simp
  | cons e L ih =>
    intro acc at0
    rw [List.foldl_cons, ih, Array.toList_push, List.append_assoc, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [List.singleton_append, S_zero, add_zero]
    congr 2
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp, S, List.take_succ_cons, List.map_cons, List.sum_cons]
    ring

/-- **The blocks**: `(base + S_k, e_k)`. -/
theorem blocks_eq (base : ℕ) :
    (prefixStarts sz base).zip sz = (List.range sz.length).map fun k ↦ (base + S sz k, ex sz k) := by
  rw [prefixStarts_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, ex, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2)]
    rfl

end Blocks

/-! ## The inverse transform over `E` -/

theorem coefficientsE_limbs {m : ℕ} (o : K) (v : Array E) (hv : v.size = 2 ^ m) (a : ℕ) :
    ((coefficientsE m o v).getD a 0).c0 = (coefficients m o (v.map (·.c0))).getD a 0 ∧
    ((coefficientsE m o v).getD a 0).c1 = (coefficients m o (v.map (·.c1))).getD a 0 ∧
    ((coefficientsE m o v).getD a 0).c2 = (coefficients m o (v.map (·.c2))).getD a 0 := by
  have hE : coefficientsE m o v = Array.ofFn (n := (coefficients m o (v.map (·.c0))).size) fun i ↦
      ⟨(coefficients m o (v.map (·.c0))).getD i.val 0, (coefficients m o (v.map (·.c1))).getD i.val 0,
        (coefficients m o (v.map (·.c2))).getD i.val 0⟩ := rfl
  have hs : ∀ g : E → K, (coefficients m o (v.map g)).size = 2 ^ m := fun g ↦ by
    rw [Base.Ntt.coefficients_size, Array.size_map, hv]
  rw [hE]
  by_cases ha : a < 2 ^ m
  · rw [getD_ofFn _ (by rw [hs]; exact ha)]
    exact ⟨rfl, rfl, rfl⟩
  · have hz : ∀ (b : Array K), b.size = 2 ^ m → b.getD a 0 = 0 := fun b hb ↦ by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [Array.size_ofFn, hs]; omega)]
    simp only [Option.getD_none, E.c0_zero, E.c1_zero, E.c2_zero]
    exact ⟨(hz _ (hs _)).symm, (hz _ (hs _)).symm, (hz _ (hs _)).symm⟩

/-- **`coefficientsE` interpolates**: its polynomial takes the values at `o + ω_p`. -/
theorem nov_coefficientsE {m : ℕ} (hm : m ≤ basisSize) (o : K) (v : Array E) (hv : v.size = 2 ^ m) {p : ℕ}
    (hp : p < 2 ^ m) :
    (nov 0 m fun a ↦ (coefficientsE m o v).getD a 0).eval (ofK (o + point p)) = v.getD p 0 := by
  rw [nov_eval_ofK_limbs]
  have hl := coefficientsE_limbs (m := m) o v hv
  have h0 : (nov 0 m fun a ↦ ((coefficientsE m o v).getD a 0).c0) =
      nov 0 m fun a ↦ (coefficients m o (v.map (·.c0))).getD a 0 := nov_congr 0 m fun a _ ↦ (hl a).1
  have h1 : (nov 0 m fun a ↦ ((coefficientsE m o v).getD a 0).c1) =
      nov 0 m fun a ↦ (coefficients m o (v.map (·.c1))).getD a 0 := nov_congr 0 m fun a _ ↦ (hl a).2.1
  have h2 : (nov 0 m fun a ↦ ((coefficientsE m o v).getD a 0).c2) =
      nov 0 m fun a ↦ (coefficients m o (v.map (·.c2))).getD a 0 := nov_congr 0 m fun a _ ↦ (hl a).2.2
  rw [h0, h1, h2, Base.Novel.nov_coefficients_K hm o _ (by rw [Array.size_map, hv]) hp,
    Base.Novel.nov_coefficients_K hm o _ (by rw [Array.size_map, hv]) hp,
    Base.Novel.nov_coefficients_K hm o _ (by rw [Array.size_map, hv]) hp,
    getD_map_limb v _ E.c0_zero, getD_map_limb v _ E.c1_zero, getD_map_limb v _ E.c2_zero]

/-- **The inverse transform on a coset gives back the coefficients**: values of `nov 0 m g` at `ω_(s + a)`,
`2^m ∣ s`, transformed back from `ω_s`, are `g`'s first `2^m` coefficients. -/
theorem coefficientsE_eq {m s : ℕ} (hm : m ≤ basisSize) (hdiv : 2 ^ m ∣ s) (hlt : s + 2 ^ m ≤ 2 ^ basisSize)
    (v : Array E) (hv : v.size = 2 ^ m) (g : ℕ → E)
    (hval : ∀ a < 2 ^ m, v.getD a 0 = (nov 0 m g).eval (ofK (point (s + a)))) :
    ∀ a < 2 ^ m, (coefficientsE m (point s) v).getD a 0 = g a := by
  apply nov_eq_of_eq m
  apply eq_of_eval_points (base := s) (T := 2 ^ m) (Base.Novel.natDegree_nov_lt _ _)
    (Base.Novel.natDegree_nov_lt _ _) hlt
  intro a ha
  rw [point_add_of_dvd hdiv ha, nov_coefficientsE hm _ v hv ha, hval a ha, point_add_of_dvd hdiv ha]

/-! ## The polynomials of the blocks -/

/-- **The interpolation's hypotheses**: the exponents strictly decreasing, below `36`; `2^(e_0 + 1) ∣ base`; the
points below `2^36`; the coefficients zero from `T` on. -/
structure Hyp (sz : List ℕ) (base : ℕ) (q : ℕ → E) : Prop where
  desc : sz.Pairwise (· > ·)
  small : ∀ j < sz.length, ex sz j < basisSize
  dvd : 2 ^ (ex sz 0 + 1) ∣ base
  fits : base + T sz ≤ 2 ^ basisSize
  zero : ∀ a, T sz ≤ a → q a = 0

/-- Block `j`'s polynomial's coefficients `q (S_j + ·)`. -/
def fq (sz : List ℕ) (q : ℕ → E) (j a : ℕ) : E := q (S sz j + a)

/-- `R_j`. -/
noncomputable def Rp (sz : List ℕ) (q : ℕ → E) (j : ℕ) : E[X] := nov 0 basisSize (fq sz q j)

/-- `λ_j = w_(e_j)(ω_(s_j))` (the prover's). -/
def lam (sz : List ℕ) (base j : ℕ) : E := ofK (wK (ex sz j) (pointK (base + S sz j)))

/-- `U_j`'s coefficients: `Q_j + λ_j R_(j+1)`. -/
def ustar (sz : List ℕ) (base : ℕ) (q : ℕ → E) (j a : ℕ) : E := fq sz q j a + lam sz base j * fq sz q (j + 1) a

/-- The point `ω_(base + i)` in `E`. -/
def xp (base i : ℕ) : E := ofK (point (base + i))

variable {sz : List ℕ} {base : ℕ} {q : ℕ → E}

theorem ex_le_ex0 (h : Hyp sz base q) {j : ℕ} (hj : j < sz.length) : ex sz j ≤ ex sz 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact le_rfl
  · exact (ex_lt h.desc hpos hj).le

/-- `2^(e_j + 1) ∣ s_j`. -/
theorem dvd_start (h : Hyp sz base q) {j : ℕ} (hj : j < sz.length) : 2 ^ (ex sz j + 1) ∣ base + S sz j :=
  Nat.dvd_add ((Nat.pow_dvd_pow 2 (by have := ex_le_ex0 h hj; omega)).trans h.dvd) (dvd_S h.desc hj)

theorem fq_zero (h : Hyp sz base q) {j a : ℕ} (ha : T sz ≤ S sz j + a) : fq sz q j a = 0 := h.zero _ ha

theorem tail_le (h : Hyp sz base q) {j : ℕ} (hj : j < sz.length) : T sz - S sz j < 2 ^ (ex sz j + 1) := by
  have h1 := tail_lt h.desc hj
  have h2 := S_succ sz hj
  have h3 := S_le_T sz (j + 1)
  rw [pow_succ]; omega

/-- `R_j` on fewer digits. -/
theorem Rp_digits (h : Hyp sz base q) (j : ℕ) {k : ℕ} (hk : k ≤ basisSize) (hT : T sz - S sz j ≤ 2 ^ k) :
    Rp sz q j = nov 0 k (fq sz q j) := by
  unfold Rp
  have := nov_extend k (fq sz q j) (fun a ha ↦ fq_zero h (by omega)) (basisSize - k)
  rwa [Nat.add_sub_cancel' hk] at this

/-- **`R_j = Q_j + w_(e_j) R_(j+1)`.** -/
theorem R_split (h : Hyp sz base q) {j : ℕ} (hj : j < sz.length) :
    Rp sz q j = nov 0 (ex sz j) (fq sz q j) + digitPoly (ex sz j) * Rp sz q (j + 1) := by
  have hsm := h.small j hj
  rw [Rp_digits h j (k := ex sz j + 1) (by omega) (tail_le h hj).le, nov_split,
    Rp_digits h (j + 1) (k := ex sz j) (by omega) (tail_lt h.desc hj).le]
  refine congrArg (_ + ·) (congrArg (_ * ·) (nov_congr 0 _ fun a _ ↦ ?_))
  unfold fq
  rw [S_succ sz hj, add_assoc]

/-- `U_j = Q_j + λ_j R_(j+1)`. -/
theorem U_eq (h : Hyp sz base q) {j : ℕ} (hj : j < sz.length) :
    nov 0 (ex sz j) (ustar sz base q j) = nov 0 (ex sz j) (fq sz q j) + C (lam sz base j) * Rp sz q (j + 1) := by
  unfold ustar
  rw [nov_add, nov_smul, Rp_digits h (j + 1) (k := ex sz j) (by have := h.small j hj; omega)
    (tail_lt h.desc hj).le]

/-- `digitPoly k` at `ofK x` is `ofK (sMap^[k] x)`. -/
theorem digitPoly_eval_ofK (k : ℕ) (x : K) : (digitPoly k : E[X]).eval (ofK x) = ofK (sMap^[k] x) := by
  rw [digitPoly_eval, ← Base.Novel.ofK_sq_iterate, ← Base.Ntt.S_eq_sq]

theorem base_add_lt (h : Hyp sz base q) {i : ℕ} (hi : i < T sz) : base + i < 2 ^ basisSize := by
  have := h.fits; omega

/-- **On block `j`, `w_(e_j) = λ_j`.** -/
theorem digit_block (h : Hyp sz base q) {j i : ℕ} (hj : j < sz.length) (h1 : S sz j ≤ i)
    (h2 : i < S sz (j + 1)) : (digitPoly (ex sz j) : E[X]).eval (xp base i) = lam sz base j := by
  have hT := S_le_T sz (j + 1)
  have hs1 := S_succ sz hj
  have hsm := (h.small j hj).le
  have hpos := Nat.one_le_two_pow (n := ex sz j)
  unfold xp lam
  rw [digitPoly_eval_ofK, iterate_pointK (base_add_lt h (by omega)) hsm,
    wK_pointK (by have := base_add_lt h (show S sz j < T sz by omega); omega) hsm]
  congr 2
  have hd : 2 ^ ex sz j ∣ base + S sz j := (Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans (dvd_start h hj)
  have := shift_add_small (l := 0) hd (i := i - S sz j) (by rw [S_succ sz hj] at h2; omega)
  rw [add_zero, show base + S sz j + (i - S sz j) = base + i by omega] at this
  exact this

/-- **On the later blocks, `w_(e_j) = λ_j + 1`.** -/
theorem digit_later (h : Hyp sz base q) {j i : ℕ} (hj : j < sz.length) (h1 : S sz (j + 1) ≤ i)
    (h2 : i < T sz) : (digitPoly (ex sz j) : E[X]).eval (xp base i) = lam sz base j + 1 := by
  have hsm := (h.small j hj).le
  have htl := tail_lt h.desc hj
  have hs1 := S_succ sz hj
  have hb : base + S sz j < 2 ^ basisSize := by have := base_add_lt h h2; omega
  unfold xp lam
  rw [digitPoly_eval_ofK, iterate_pointK (base_add_lt h h2) hsm, wK_pointK hb hsm]
  obtain ⟨c, hc⟩ := dvd_start h hj
  have hshift : (base + i) >>> ex sz j = 2 * c + 1 := by
    rw [Nat.shiftRight_eq_div_pow,
      show base + i = 2 ^ ex sz j * (2 * c + 1) + (i - S sz (j + 1)) by
        have : 2 ^ ex sz j * (2 * c + 1) = 2 ^ (ex sz j + 1) * c + 2 ^ ex sz j := by ring
        omega,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), add_zero]
  have hshift0 : (base + S sz j) >>> ex sz j = 2 * c := by
    rw [Nat.shiftRight_eq_div_pow, hc, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hshift, hshift0, point_odd, ofK_add, ofK_one]
  rfl

/-! ## The passes -/

/-- The update of the later blocks (the forward step's inner fold). -/
def laterStep (base e : ℕ) (u : Array E) : Array E → ℕ × ℕ → Array E :=
  fun cur (sk, ek) ↦
    let v := valuesOnE e u sk ek
    (List.range (2 ^ ek)).foldl (fun cur i ↦ cur.modify (sk - base + i) (· + v.getD i 0)) cur

/-- The forward pass's step (`interpolatePrefix`'s code). -/
def fwdF (sizes : List ℕ) (base : ℕ) : Array (Array E) × Array E → (ℕ × ℕ) × ℕ → Array (Array E) × Array E :=
  fun (us, cur) ((s, e), j) ↦
    let u := coefficientsE e (pointK s) (cur.extract (s - base) (s - base + 2 ^ e))
    let cur := (((prefixStarts sizes base).zip sizes).drop (j + 1)).foldl (laterStep base e u) cur
    (us.push u, cur)

/-- The back substitution's step. -/
def backF : Array E → (ℕ × ℕ) × Array E → Array E :=
  fun r ((s, e), u) ↦
    let lambda := ofK (wK e (pointK s))
    (Array.ofFn (n := 2 ^ e) fun i ↦ u.getD i.val 0 + lambda * r.getD i.val 0) ++ r

/-- The forward pass over the first `j` blocks. -/
def fwd (sizes : List ℕ) (base : ℕ) (values : Array E) (j : ℕ) : Array (Array E) × Array E :=
  ((((prefixStarts sizes base).zip sizes).zipIdx).take j).foldl (fwdF sizes base) ((#[] : Array (Array E)), values)

theorem interpolatePrefix_passes (sizes : List ℕ) (base : ℕ) (values : Array E) :
    interpolatePrefix sizes base values =
      (((prefixStarts sizes base).zip sizes).zip (fwd sizes base values sizes.length).1.toList).reverse.foldl
        backF #[] := by
  have hl : (((prefixStarts sizes base).zip sizes).zipIdx).length ≤ sizes.length := by
    simp [List.length_zipIdx, List.length_zip]
  unfold fwd
  rw [List.take_of_length_le hl]
  rfl

/-- **The later blocks' update**: each position of block `k ∈ [a, a + m)` gets `U`'s value there added, the others
are kept. -/
theorem later_fold (h : Hyp sz base q) (e : ℕ) (u : Array E) :
    ∀ (m a : ℕ), a + m ≤ sz.length → ∀ (cur : Array E), cur.size = T sz →
    (((List.range' a m).map fun k ↦ (base + S sz k, ex sz k)).foldl (laterStep base e u) cur).size = T sz ∧
    ∀ i, (∀ k, a ≤ k → k < a + m → S sz k ≤ i → i < S sz (k + 1) →
        (((List.range' a m).map fun k ↦ (base + S sz k, ex sz k)).foldl (laterStep base e u) cur).getD i 0 =
          cur.getD i 0 + (valuesOnE e u (base + S sz k) (ex sz k)).getD (i - S sz k) 0) ∧
      ((i < S sz a ∨ S sz (a + m) ≤ i) →
        (((List.range' a m).map fun k ↦ (base + S sz k, ex sz k)).foldl (laterStep base e u) cur).getD i 0 =
          cur.getD i 0)
  | 0, a, _, cur, hc => by
    refine ⟨hc, fun i ↦ ⟨fun k h1 h2 ↦ by omega, fun _ ↦ rfl⟩⟩
  | m + 1, a, ham, cur, hc => by
    rw [List.range'_succ, List.map_cons, List.foldl_cons]
    have ha : a < sz.length := by omega
    have hs1 := S_succ sz ha
    have hT := S_le_T sz (a + 1)
    obtain ⟨hs, hg⟩ := range_modify (base + S sz a - base) (2 ^ ex sz a)
      (fun i ↦ (valuesOnE e u (base + S sz a) (ex sz a)).getD i 0) cur (by omega)
    have hstep : laterStep base e u cur (base + S sz a, ex sz a) =
        (List.range (2 ^ ex sz a)).foldl (fun cur i ↦ cur.modify (base + S sz a - base + i)
          (· + (valuesOnE e u (base + S sz a) (ex sz a)).getD i 0)) cur := rfl
    rw [hstep]
    obtain ⟨hs', hg'⟩ := later_fold h e u m (a + 1) (by omega) _ (by rw [hs, hc])
    refine ⟨hs', fun i ↦ ⟨fun k h1 h2 h3 h4 ↦ ?_, fun hout ↦ ?_⟩⟩
    · rcases Nat.eq_or_lt_of_le h1 with hka | hlt
      · subst hka
        rw [(hg' i).2 (Or.inl h4), hg i]
        have c : base + S sz a - base ≤ i ∧ i < base + S sz a - base + 2 ^ ex sz a := by omega
        rw [if_pos c, show i - (base + S sz a - base) = i - S sz a by omega]
      · rw [(hg' i).1 k hlt (by omega) h3 h4, hg i]
        have hmono := S_mono sz (show a + 1 ≤ k by omega)
        have c : ¬ (base + S sz a - base ≤ i ∧ i < base + S sz a - base + 2 ^ ex sz a) := by omega
        rw [if_neg c, add_zero]
    · have heq : a + (m + 1) = a + 1 + m := by omega
      rw [heq] at hout
      have hmono := S_mono sz (show a + 1 ≤ a + 1 + m by omega)
      have hout' : i < S sz (a + 1) ∨ S sz (a + 1 + m) ≤ i := by
        rcases hout with h' | h'
        · left; exact lt_of_lt_of_le h' (by rw [hs1]; exact Nat.le_add_right _ _)
        · right; exact h'
      rw [(hg' i).2 hout', hg i]
      have c : ¬ (base + S sz a - base ≤ i ∧ i < base + S sz a - base + 2 ^ ex sz a) := by
        rcases hout with h' | h' <;> omega
      rw [if_neg c, add_zero]

/-! ## The forward pass -/

/-- Every position below `T` is in a block. -/
theorem exists_block {i : ℕ} (hi : i < T sz) : ∃ k < sz.length, S sz k ≤ i ∧ i < S sz (k + 1) := by
  have : ∀ N ≤ sz.length, i < S sz N → ∃ k < N, S sz k ≤ i ∧ i < S sz (k + 1) := by
    intro N
    induction N with
    | zero => intro _ h; rw [S_zero] at h; omega
    | succ N ih =>
      intro hN h
      by_cases hlt : i < S sz N
      · obtain ⟨k, hk, h1⟩ := ih (by omega) hlt
        exact ⟨k, by omega, h1⟩
      · exact ⟨N, by omega, by omega, h⟩
  obtain ⟨k, hk, h1⟩ := this sz.length le_rfl (by rw [S_length]; exact hi)
  exact ⟨k, hk, h1⟩

theorem getD_extract (xs : Array E) (a b i : ℕ) (h : a + i < b) (hb : b ≤ xs.size) :
    (xs.extract a b).getD i 0 = xs.getD (a + i) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract_of_lt (by omega),
    Array.getElem?_eq_getElem (by omega)]

/-- **The forward invariant** after `j` blocks: the transforms `U_k` made, and the current values those of `R_j` on
the blocks not yet done. -/
structure FwdInv (sz : List ℕ) (base : ℕ) (q : ℕ → E) (j : ℕ) (st : Array (Array E) × Array E) : Prop where
  us_size : st.1.size = j
  us_get : ∀ k < j, ∀ a < 2 ^ ex sz k, (st.1.getD k #[]).getD a 0 = ustar sz base q k a
  cur_size : st.2.size = T sz
  cur_get : ∀ i, S sz j ≤ i → i < T sz → st.2.getD i 0 = (Rp sz q j).eval (xp base i)

theorem getD_push_arr (us : Array (Array E)) (u : Array E) (k : ℕ) :
    (us.push u).getD k #[] = if k < us.size then us.getD k #[] else if k = us.size then u else #[] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.getD_eq_getD_getElem?]
  by_cases h1 : k < us.size
  · rw [if_neg (by omega), if_pos h1]
  · rw [if_neg h1, Array.getElem?_eq_none (by omega)]
    by_cases h2 : k = us.size
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2]; rfl

/-- `coefficientsE m` keeps the size `2^m`. -/
theorem coefficientsE_size (m : ℕ) (o : K) (v : Array E) (hv : v.size = 2 ^ m) :
    (coefficientsE m o v).size = 2 ^ m := by
  have hE : coefficientsE m o v = Array.ofFn (n := (coefficients m o (v.map (·.c0))).size) fun i ↦
      ⟨(coefficients m o (v.map (·.c0))).getD i.val 0, (coefficients m o (v.map (·.c1))).getD i.val 0,
        (coefficients m o (v.map (·.c2))).getD i.val 0⟩ := rfl
  rw [hE, Array.size_ofFn, Base.Ntt.coefficients_size, Array.size_map, hv]

theorem fwd_zero (sizes : List ℕ) (base : ℕ) (values : Array E) : fwd sizes base values 0 = (#[], values) := by
  unfold fwd; simp

theorem fwd_succ (sizes : List ℕ) (base : ℕ) (values : Array E) {j : ℕ} (hj : j < sizes.length) :
    fwd sizes base values (j + 1) = fwdF sizes base (fwd sizes base values j) ((base + S sizes j, ex sizes j), j) := by
  unfold fwd
  rw [List.take_add_one, List.foldl_append, List.getElem?_zipIdx, blocks_eq]
  simp [List.getElem?_map, List.getElem?_range hj]

theorem blocks_drop (base j : ℕ) :
    ((prefixStarts sz base).zip sz).drop j =
      (List.range' j (sz.length - j)).map fun k ↦ (base + S sz k, ex sz k) := by
  rw [blocks_eq, ← List.map_drop, List.range_eq_range', List.drop_range']
  simp

/-- **The forward pass keeps its invariant.** -/
theorem fwd_inv (h : Hyp sz base q) (values : Array E) (hv : values.size = T sz)
    (hval : ∀ i < T sz, values.getD i 0 = (nov 0 basisSize q).eval (xp base i)) :
    ∀ j ≤ sz.length, FwdInv sz base q j (fwd sz base values j)
  | 0, _ => by
    rw [fwd_zero]
    refine ⟨rfl, fun k hk ↦ by omega, hv, fun i _ hi ↦ ?_⟩
    rw [hval i hi]
    unfold Rp fq
    congr 2
    funext a
    rw [S_zero, zero_add]
  | j + 1, hj => by
    have ih := fwd_inv h values hv hval j (by omega)
    have hjn : j < sz.length := by omega
    rw [fwd_succ sz base values hjn]
    generalize fwd sz base values j = st at ih
    obtain ⟨us, cur⟩ := st
    obtain ⟨hus, husg, hcs, hcg⟩ := ih
    simp only at hus husg hcs hcg
    have hs1 := S_succ sz hjn
    have hT1 := S_le_T sz (j + 1)
    have hsm := h.small j hjn
    have hdv : 2 ^ ex sz j ∣ base + S sz j := (Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans (dvd_start h hjn)
    have hfit := h.fits
    -- The transform of block `j`.
    have hvsize : (cur.extract (base + S sz j - base) (base + S sz j - base + 2 ^ ex sz j)).size = 2 ^ ex sz j := by
      rw [Array.size_extract]; omega
    have hvget : ∀ a < 2 ^ ex sz j,
        (cur.extract (base + S sz j - base) (base + S sz j - base + 2 ^ ex sz j)).getD a 0 =
          (nov 0 (ex sz j) (ustar sz base q j)).eval (ofK (point (base + S sz j + a))) := by
      intro a ha
      rw [getD_extract _ _ _ _ (by omega) (by omega), Nat.add_sub_cancel_left, hcg _ (by omega) (by omega),
        R_split h hjn, U_eq h hjn, eval_add, eval_mul, digit_block h hjn (by omega) (by omega), eval_add, eval_mul,
        eval_C]
      unfold xp
      rw [add_assoc]
    have hU := coefficientsE_eq (m := ex sz j) (s := base + S sz j) hsm.le hdv (by omega) _ hvsize _ hvget
    have hUsize := coefficientsE_size (ex sz j) (pointK (base + S sz j)) _ hvsize
    set u := coefficientsE (ex sz j) (pointK (base + S sz j))
      (cur.extract (base + S sz j - base) (base + S sz j - base + 2 ^ ex sz j)) with hudef
    have hnov : (nov 0 (ex sz j) fun a ↦ u.getD a 0) = nov 0 (ex sz j) (ustar sz base q j) :=
      nov_congr 0 _ fun a ha ↦ hU a ha
    have hlf := later_fold h (ex sz j) u (sz.length - (j + 1)) (j + 1) (by omega) cur hcs
    rw [show j + 1 + (sz.length - (j + 1)) = sz.length by omega, S_length] at hlf
    dsimp only [fwdF]
    rw [blocks_drop]
    refine ⟨by rw [Array.size_push, hus], fun k hk a ha ↦ ?_, hlf.1, fun i hi1 hi2 ↦ ?_⟩
    · rw [getD_push_arr, hus]
      by_cases hkj : k < j
      · rw [if_pos hkj]; exact husg k hkj a ha
      · rw [if_neg hkj, if_pos (by omega)]
        have : k = j := by omega
        subst this
        exact hU a ha
    · obtain ⟨k, hkn, hk1, hk2⟩ := exists_block hi2
      have hkj : j + 1 ≤ k := by
        by_contra hc
        have := S_mono sz (show k + 1 ≤ j + 1 by omega)
        omega
      have hTk := S_le_T sz (k + 1)
      have hsk := S_succ sz hkn
      rw [((hlf.2 i).1 k hkj hkn hk1 hk2), hcg i (by omega) hi2,
        valuesOnE_getD hsm.le u hUsize (Nat.pow_dvd_pow 2 (Nat.le_succ _) |>.trans (dvd_start h hkn))
          (by omega) (by omega),
        show base + S sz k + (i - S sz k) = base + i by omega, hnov, R_split h hjn, U_eq h hjn]
      rw [eval_add, eval_mul, digit_later h hjn hi1 hi2, eval_add, eval_mul, eval_C]
      unfold xp
      have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
      linear_combination ((nov 0 (ex sz j) (fq sz q j)).eval (ofK (point (base + i))) +
        lam sz base j * (Rp sz q (j + 1)).eval (ofK (point (base + i)))) * h2

/-! ## The back substitution -/

/-- **The back substitution's invariant**: the steps of the blocks from `j` on give `R_j`'s coefficients. -/
theorem back_inv (h : Hyp sz base q) (us : Array (Array E)) (hus : us.size = sz.length)
    (husg : ∀ k < sz.length, ∀ a < 2 ^ ex sz k, (us.getD k #[]).getD a 0 = ustar sz base q k a) :
    ∀ d ≤ sz.length,
      let r := ((((prefixStarts sz base).zip sz).zip us.toList).drop (sz.length - d)).foldr
        (fun x y ↦ backF y x) #[]
      r.size = T sz - S sz (sz.length - d) ∧ ∀ a < T sz - S sz (sz.length - d), r.getD a 0 = fq sz q (sz.length - d) a
  | 0, _ => by
    have hl : (((prefixStarts sz base).zip sz).zip us.toList).length = sz.length := by
      simp [List.length_zip, prefixStarts_eq, hus]
    simp only [Nat.sub_zero]
    rw [List.drop_of_length_le (by omega), S_length]
    exact ⟨by simp, fun a ha ↦ by omega⟩
  | d + 1, hd => by
    have ih := back_inv h us hus husg d (by omega)
    simp only at ih ⊢
    set j := sz.length - (d + 1) with hjdef
    have hjn : j < sz.length := by omega
    have hj1 : sz.length - d = j + 1 := by omega
    rw [hj1] at ih
    obtain ⟨hrs, hrg⟩ := ih
    have hl : j < (((prefixStarts sz base).zip sz).zip us.toList).length := by
      simp [List.length_zip, prefixStarts_eq, hus]; omega
    rw [List.drop_eq_getElem_cons hl, List.foldr_cons]
    have hget : (((prefixStarts sz base).zip sz).zip us.toList)[j] = ((base + S sz j, ex sz j), us.getD j #[]) := by
      rw [List.getElem_zip]
      congr 1
      · simp [blocks_eq]
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; simp
    rw [hget]
    set r := ((((prefixStarts sz base).zip sz).zip us.toList).drop (j + 1)).foldr (fun x y ↦ backF y x) #[]
    have hs1 := S_succ sz hjn
    have hT1 := S_le_T sz (j + 1)
    have htl := tail_lt h.desc hjn
    have hrfq : ∀ a, r.getD a 0 = fq sz q (j + 1) a := by
      intro a
      by_cases ha : a < T sz - S sz (j + 1)
      · exact hrg a ha
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none,
          fq_zero h (by omega)]
    have hb : backF r ((base + S sz j, ex sz j), us.getD j #[]) =
        (Array.ofFn (n := 2 ^ ex sz j) fun i ↦ (us.getD j #[]).getD i.val 0 + lam sz base j * r.getD i.val 0) ++ r :=
      rfl
    rw [hb]
    refine ⟨by rw [Array.size_append, Array.size_ofFn, hrs]; omega, fun a ha ↦ ?_⟩
    by_cases hlo : a < 2 ^ ex sz j
    · rw [getD_append_of_lt _ _ (by rw [Array.size_ofFn]; exact hlo), getD_ofFn _ hlo, husg j hjn a hlo, hrfq]
      unfold ustar
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [getD_append_of_ge _ _ (by rw [Array.size_ofFn]; omega), Array.size_ofFn, hrfq]
      unfold fq
      rw [hs1]
      congr 1
      omega

/-- **`interpolatePrefix` returns the coefficients** of the polynomial of degree below `T` through the values at
`ω_(base + i)`, `i < T`. -/
theorem interpolatePrefix_eq (h : Hyp sz base q) (values : Array E) (hv : values.size = T sz)
    (hval : ∀ i < T sz, values.getD i 0 = (nov 0 basisSize q).eval (xp base i)) :
    interpolatePrefix sz base values = Array.ofFn (n := T sz) fun a ↦ q a.val := by
  obtain ⟨hus, husg, -, -⟩ := fwd_inv h values hv hval sz.length le_rfl
  rw [interpolatePrefix_passes, List.foldl_reverse]
  have hb := back_inv h _ hus husg sz.length le_rfl
  simp only [Nat.sub_self, List.drop_zero, S_zero, Nat.sub_zero] at hb
  obtain ⟨hs, hg⟩ := hb
  apply Array.ext
  · rw [hs, Array.size_ofFn]
  · intro a h1 h2
    have := hg a (by rw [hs] at h1; exact h1)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at this
    rw [this, Array.getElem_ofFn]
    unfold fq
    rw [S_zero, zero_add]

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.interpolatePrefix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.interpolatePrefix_eq

/-- info: 'Pi1.Complete.Core.Quot.coefficientsE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.coefficientsE_eq
