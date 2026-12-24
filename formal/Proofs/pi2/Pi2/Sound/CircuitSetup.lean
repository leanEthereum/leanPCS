module

public import Pi2.Sound.Good
public import Base.Ntt.Basis
public import Base.Ntt.Transform

/-!
# The setup's words are `σ`'s

`Spec.Pi2.setupWords` (`prover.rs`, `Setup::new`) commits `σ`'s values on `V_m`, the points `ω_(σ(i))`, by their
novel-basis coefficients (`Spec.Membership.coefficients`) turned into `B` coefficients (`Spec.Pi2.subsetSums`). The
table's polynomial as π2's verifier reads it takes `σ`'s points on `V_m`:

* `bSum_subsetSumsF`: the `B` coefficients `b_k = Σ_(j ⊆ k) a_j` against the `B` basis `Π_l (k_l ? d_l : 1 + d_l)`
  are the novel coefficients `a` against the novel basis `Π_(bit l of j) d_l` (characteristic two), by the top
  variable;
* `valueAt_subsetSums`: the `B` coefficients of any `2^m` values on `V_m` take those values, by `Base.Ntt.Transform`'s
  transform (`values_getD_K`, `values_coefficients_K`) and its points being π2's (`membership_point_eq`); so
  (`valueAt_setupWords`) position `i`'s value of the setup's words is `ω_(σ(i))`;
* `sigmaPolyOf_eval_omega`: the setup's polynomial sends `ω_i` to `ω_(σ(i))`.
-/

@[expose] public section

namespace Pi2.Sound

open Finset Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Piop

/-! ## Subset sums, on sequences -/

/-- Layer `l` of `subsetSums` on a sequence: entry `p` with bit `l` set gains entry `p − 2^l`. -/
def ssLayer (l : ℕ) (a : ℕ → K) (p : ℕ) : K := if p.testBit l then a p + a (p - 2 ^ l) else a p

/-- `subsetSums` on a sequence: layers `0, …, m − 1`. -/
def ssF : ℕ → (ℕ → K) → ℕ → K
  | 0, a => a
  | m + 1, a => ssLayer m (ssF m a)

/-- The layers below `m` commute with a shift by a multiple of `2^m`. -/
theorem ssF_shift {m o : ℕ} (ho : 2 ^ m ∣ o) (a : ℕ → K) :
    ∀ l ≤ m, ∀ p, ssF l (fun q ↦ a (q + o)) p = ssF l a (p + o) := by
  intro l
  induction l with
  | zero => intro _ p; rfl
  | succ l ih =>
    intro hl p
    have hlo : 2 ^ (l + 1) ∣ o := (Nat.pow_dvd_pow 2 hl).trans ho
    have hbit : (p + o).testBit l = p.testBit l := by
      obtain ⟨q, rfl⟩ := hlo
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, show p + 2 ^ (l + 1) * q = p + 2 ^ l * (2 * q) by ring,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos l), Nat.add_mul_mod_self_left]
    show ssLayer l _ p = ssLayer l _ (p + o)
    unfold ssLayer
    rw [hbit]
    split
    · rename_i h
      have hp : 2 ^ l ≤ p := Nat.ge_two_pow_of_testBit h
      rw [ih (by omega) p, ih (by omega) (p - 2 ^ l), show p - 2 ^ l + o = p + o - 2 ^ l by omega]
    · exact ih (by omega) p

/-- The `B` basis on `m` digits. -/
def bBasis (m k : ℕ) (d : ℕ → K) : K := ∏ l ∈ range m, if k.testBit l then d l else 1 + d l

/-- The novel basis on `m` digits. -/
def nBasis (m j : ℕ) (d : ℕ → K) : K := ∏ l ∈ range m, if j.testBit l then d l else 1

theorem testBit_two_pow_add_self {m k : ℕ} (hk : k < 2 ^ m) : (2 ^ m + k).testBit m = true := by
  rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hk]; rfl

theorem testBit_two_pow_add_low {m k l : ℕ} (hl : l < m) : (2 ^ m + k).testBit l = k.testBit l :=
  Nat.testBit_two_pow_add_gt hl k

theorem basis_low {m k : ℕ} (hk : k < 2 ^ m) (f : ℕ → Bool → K) :
    ∏ l ∈ range (m + 1), f l (k.testBit l) = (∏ l ∈ range m, f l (k.testBit l)) * f m false := by
  rw [prod_range_succ, Nat.testBit_eq_false_of_lt hk]

theorem basis_high {m k : ℕ} (hk : k < 2 ^ m) (f : ℕ → Bool → K) :
    ∏ l ∈ range (m + 1), f l ((2 ^ m + k).testBit l) = (∏ l ∈ range m, f l (k.testBit l)) * f m true := by
  rw [prod_range_succ, testBit_two_pow_add_self hk]
  congr 1
  exact prod_congr rfl fun l hl ↦ by rw [testBit_two_pow_add_low (mem_range.mp hl)]

theorem sum_range_two_pow_succ (m : ℕ) (f : ℕ → K) :
    ∑ k ∈ range (2 ^ (m + 1)), f k = ∑ k ∈ range (2 ^ m), f k + ∑ k ∈ range (2 ^ m), f (2 ^ m + k) := by
  rw [pow_succ, mul_two, sum_range_add]

/-- **The `B` coefficients against the `B` basis are the novel coefficients against the novel basis.** -/
theorem bSum_subsetSumsF (d : ℕ → K) : ∀ (m : ℕ) (a : ℕ → K),
    ∑ k ∈ range (2 ^ m), ssF m a k * bBasis m k d = ∑ j ∈ range (2 ^ m), a j * nBasis m j d
  | 0, a => by simp [ssF, bBasis, nBasis]
  | m + 1, a => by
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    have ihl := bSum_subsetSumsF d m a
    have ihh := bSum_subsetSumsF d m (fun q ↦ a (q + 2 ^ m))
    rw [sum_range_two_pow_succ, sum_range_two_pow_succ]
    have elow : ∀ k ∈ range (2 ^ m), ssF (m + 1) a k * bBasis (m + 1) k d =
        ssF m a k * bBasis m k d * (1 + d m) := fun k hk ↦ by
      have hk := mem_range.mp hk
      show ssLayer m (ssF m a) k * _ = _
      unfold ssLayer bBasis
      rw [basis_low hk (fun l b ↦ if b = true then d l else 1 + d l), Nat.testBit_eq_false_of_lt hk]
      simp only [Bool.false_eq_true, ite_false, mul_assoc]
    have ehigh : ∀ k ∈ range (2 ^ m), ssF (m + 1) a (2 ^ m + k) * bBasis (m + 1) (2 ^ m + k) d =
        (ssF m (fun q ↦ a (q + 2 ^ m)) k + ssF m a k) * bBasis m k d * d m := fun k hk ↦ by
      have hk := mem_range.mp hk
      show ssLayer m (ssF m a) (2 ^ m + k) * _ = _
      unfold ssLayer bBasis
      rw [basis_high hk (fun l b ↦ if b = true then d l else 1 + d l), testBit_two_pow_add_self hk,
        ssF_shift (dvd_refl _) a m le_rfl k, show 2 ^ m + k - 2 ^ m = k by omega, add_comm k (2 ^ m)]
      simp only [ite_true, mul_assoc]
    have nlow : ∀ j ∈ range (2 ^ m), a j * nBasis (m + 1) j d = a j * nBasis m j d := fun j hj ↦ by
      unfold nBasis
      rw [basis_low (mem_range.mp hj) (fun l b ↦ if b = true then d l else 1)]
      simp
    have nhigh : ∀ j ∈ range (2 ^ m), a (2 ^ m + j) * nBasis (m + 1) (2 ^ m + j) d =
        a (j + 2 ^ m) * nBasis m j d * d m := fun j hj ↦ by
      unfold nBasis
      rw [basis_high (mem_range.mp hj) (fun l b ↦ if b = true then d l else 1), add_comm (2 ^ m) j]
      simp only [ite_true, mul_assoc]
    have key : ∑ x ∈ range (2 ^ m), (ssF m (fun q ↦ a (q + 2 ^ m)) x + ssF m a x) * bBasis m x d * d m =
        (∑ x ∈ range (2 ^ m), ssF m (fun q ↦ a (q + 2 ^ m)) x * bBasis m x d) * d m +
          (∑ x ∈ range (2 ^ m), ssF m a x * bBasis m x d) * d m := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    have key2 : ∑ x ∈ range (2 ^ m), a (x + 2 ^ m) * nBasis m x d * d m =
        (∑ x ∈ range (2 ^ m), a (x + 2 ^ m) * nBasis m x d) * d m := by rw [sum_mul]
    rw [sum_congr rfl elow, sum_congr rfl ehigh, sum_congr rfl nlow, sum_congr rfl nhigh, ← sum_mul, key, key2,
      ihh, ihl]
    linear_combination (∑ j ∈ range (2 ^ m), a j * nBasis m j d) * d m * h2

/-! ## Subset sums, on arrays -/

/-- In bounds, `getD` of `Array.ofFn f` is `f`. -/
theorem getD_ofFn {n : ℕ} (f : Fin n → K) {p : ℕ} (hp : p < n) : (Array.ofFn f).getD p 0 = f ⟨p, hp⟩ := by
  simp [Array.getD_eq_getD_getElem?, hp]

/-- **`subsetSums` is `ssF`** on the array's entries. -/
theorem subsetSums_getD (a : Array K) : ∀ (m p : ℕ), p < a.size →
    (subsetSums m a).getD p 0 = ssF m (fun q ↦ a.getD q 0) p := by
  have hsize : ∀ m, ((List.range m).foldl (fun a l ↦ Array.ofFn (n := a.size) fun p ↦
      if p.val.testBit l then a.getD p.val 0 + a.getD (p.val - 2 ^ l) 0 else a.getD p.val 0) a).size = a.size := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_ofFn, ih]
  intro m
  induction m with
  | zero => intro p _; rfl
  | succ m ih =>
    intro p hp
    unfold subsetSums at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hA : (List.range m).foldl _ a = A at ih hsize
    have hAs : A.size = a.size := by rw [← hA]; exact hsize m
    have hpA : p < A.size := by rw [hAs]; exact hp
    rw [getD_ofFn _ hpA]
    show _ = ssLayer m _ p
    unfold ssLayer
    by_cases hb : p.testBit m = true
    · simp only [hb, ↓reduceIte]
      rw [ih p hp, ih (p - 2 ^ m) (lt_of_le_of_lt (Nat.sub_le _ _) hp)]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih p hp

/-! ## The points -/

/-- The statement's basis `beta` is `betaExt`. -/
theorem beta_eq : Spec.Membership.beta = betaExt := by decide +kernel

/-- **Membership's points are π2's.** -/
theorem membership_point_eq (n : ℕ) : Spec.Membership.point n = point n := by
  unfold Spec.Membership.point point
  rw [show Spec.Membership.basisSize = extBasis from rfl]
  congr 1
  funext acc k
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq, Spec.Membership.betaAt, beta_eq, beta]

/-! ## The setup's words -/

/-- The setup's shape has `logN` variables. -/
theorem setupShape_n {c : Circuit} (h16 : minLogStack ≤ c.logN) : c.setupShape.n = c.logN := by
  show max c.logN minLogStack = c.logN
  exact max_eq_left h16

/-- **`B` coefficients of values on `V_m` take those values**: the subset sums of the novel coefficients of `2^m`
values `vals` (`Spec.Membership.coefficients`), read at `i < 2^m` (`valueAt`), give `vals[i]`. -/
theorem valueAt_subsetSums {m : ℕ} (h36 : m ≤ extBasis) (vals : Array K) (hv : vals.size = 2 ^ m) {i : ℕ}
    (hi : i < 2 ^ m) :
    valueAt m (subsetSums m (Spec.Membership.coefficients m 0 vals)).toList i = vals.getD i 0 := by
  set co := Spec.Membership.coefficients m 0 vals with hco
  have hcs : co.size = 2 ^ m := by rw [hco, Base.Ntt.coefficients_size, hv]
  have hB : Base.Ntt.CantorUpTo m := Base.Ntt.cantorUpTo h36
  -- The words are the subset sums of the novel coefficients.
  have hw : ∀ k < 2 ^ m, (subsetSums m co).toList.getD k 0 = ssF m (fun q ↦ co.getD q 0) k := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
    exact subsetSums_getD co m k (by rw [hcs]; exact hk)
  -- The digits of `ω_i`.
  set d : ℕ → K := fun l ↦ point (i >>> l) with hd
  have hval : valueAt m (subsetSums m co).toList i = ∑ j ∈ range (2 ^ m), co.getD j 0 * nBasis m j d := by
    rw [← bSum_subsetSumsF d m]
    unfold valueAt bBasis
    exact sum_congr rfl fun k hk ↦ by rw [hw k (mem_range.mp hk)]
  -- Membership's transform: the novel coefficients evaluate to the values.
  have hv' := Base.Ntt.values_getD_K hB h36 0 co hcs hi
  rw [hco, Base.Ntt.values_coefficients_K m 0 vals hv, ← hco] at hv'
  rw [hval, hv']
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  congr 1
  unfold Base.Ntt.X nBasis
  refine prod_congr rfl fun l hl ↦ ?_
  rw [zero_add, Base.Ntt.iterate_point hB h36 hi (mem_range.mp hl).le, membership_point_eq]
  simp only [d, Nat.shiftRight_eq_div_pow]

/-- **Position `i`'s value of the setup's words is `ω_(σ(i))`.** -/
theorem valueAt_setupWords (c : Circuit) (h16 : minLogStack ≤ c.logN) (h36 : c.logN ≤ extBasis) {i : ℕ}
    (hi : i < 2 ^ c.logN) : valueAt c.logN (setupWords c).toList i = point (c.sigma.getD i 0) := by
  -- The setup's words are the subset sums of the novel coefficients of `σ`'s points, below `2^logN`.
  have hw : ∀ k < 2 ^ c.logN, (setupWords c).toList.getD k 0 = (subsetSums c.logN (Spec.Membership.coefficients
      c.logN 0 (Array.ofFn (n := 2 ^ c.logN) fun j ↦ point (c.sigma.getD j.val 0)))).toList.getD k 0 := by
    intro k hk
    have hk' : k < 2 ^ c.setupShape.n := by rw [setupShape_n h16]; exact hk
    rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem hk', Option.getD_some,
      List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
    unfold setupWords
    simp only [Vector.getElem_ofFn]
  have hval : valueAt c.logN (setupWords c).toList i =
      valueAt c.logN (subsetSums c.logN (Spec.Membership.coefficients c.logN 0
        (Array.ofFn (n := 2 ^ c.logN) fun j ↦ point (c.sigma.getD j.val 0)))).toList i := by
    unfold valueAt
    exact sum_congr rfl fun k hk ↦ by rw [hw k (mem_range.mp hk)]
  rw [hval, valueAt_subsetSums h36 _ Array.size_ofFn hi, getD_ofFn _ hi]

/-- **The setup's polynomial sends `ω_i` to `ω_(σ(i))`** on `V_m`. -/
theorem sigmaPolyOf_eval_omega (inst : Instance) (h16 : minLogStack ≤ inst.circuit.logN)
    (h36 : inst.circuit.logN ≤ extBasis) {i : ℕ} (hi : i < 2 ^ inst.circuit.logN) :
    (sigmaPolyOf inst).eval (omega i) = omega (inst.circuit.sigma.getD i 0) := by
  have hi36 : i < 2 ^ extBasis := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) h36)
  rw [sigmaPolyOf, eval_mlePoly_omega _ _ hi36, valueAt_setupWords inst.circuit h16 h36 hi]
  rfl

end Pi2.Sound

/-- info: 'Pi2.Sound.valueAt_setupWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.valueAt_setupWords

/-- info: 'Pi2.Sound.sigmaPolyOf_eval_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.sigmaPolyOf_eval_omega

end
