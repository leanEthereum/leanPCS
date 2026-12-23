module

public import Pi2.Piop.Subspace

/-!
# The pairs' indicators

`crates/leanvm/rec/src/pi2/circuit.rs` (`coset_constants`, `vanishing`, `pair_constants`) and `pi2/verifier.rs`
(`Spec::of`, `normalised_constants`, `block_vanishing`): a pair (role `k` of an aligned block of `2^s` rows from
`firstRow`, rows of `2^r`) holds the positions `(firstRow + y) 2^r + k`, `y < 2^s` (`pairPos`), the coset
`ω_base + U_s` of `U_s = span(β_r, …, β_(r+s−1))`, `base = firstRow 2^r + k`. Given `CantorOK`:

* the subspace polynomial of `U_s` (`zU r s`) is `Π_(y < 2^s) (x + ω_(y 2^r))` (`zU_eq_prod`), its steps the Rust's
  `coset_constants` (`cosetConstants_map`), nonzero (`kappa_ne_zero`); `vanishing` is it (`kE_vanishing`); the
  normalised `Ẑ_s = Z_(U_s) / Π e_j` (`zHat`) is what `pair_constants` and `block_vanishing` compute
  (`kE_pairZ`, `blockVanishing_getD`); `Z_(V_m) = S^m`, the verifier's `w_m` (`zU_zero`);
* **the indicator** `I_p = Π e_j · Π_(j ∉ p, j < N) (X + ω_j)` (`indPoly`): of degree `≤ N − 2^s`, one on the pair's
  positions, zero on the other positions of `V_m`, and `I_p(t) = w_m(t) / Ẑ_s(t + ω_base)`, which the verifier
  evaluates as `w_m(t) / (Ẑ_s(t) + Ẑ_s(ω_base))` when `t` is off the coset (`indPoly_eval`, `zU_eq_zero_iff`).
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2 Polynomial

local notation "sq" => QuotientSecurity.sq

/-! ## Products over positions -/

theorem prod_range_list {M : Type} [CommMonoid M] (n : Nat) (f : Nat → M) :
    ∏ j ∈ Finset.range n, f j = ((List.range n).map f).prod := by
  show (Multiset.map f (Multiset.range n)).prod = _
  rw [Multiset.range, Multiset.map_coe, Multiset.prod_coe]

theorem prod_erase_zero {M : Type} [CommMonoid M] (n : Nat) (f : Nat → M) :
    ∏ j ∈ (Finset.range (n + 1)).erase 0, f j = ∏ j ∈ Finset.range n, f (j + 1) := by
  symm
  refine Finset.prod_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_range] at hj ⊢
    omega
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_range] at hj ⊢
    omega
  · intro j _
    simp
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_range] at hj
    omega
  · intro j _
    rfl

theorem tail_prod_range {M : Type} [CommMonoid M] (n : Nat) (f : Nat → M) :
    (((List.range (n + 1)).map f).tail).prod = ∏ j ∈ (Finset.range (n + 1)).erase 0, f j := by
  rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map, prod_erase_zero, prod_range_list]
  rfl

/-- **Reindexing by `⊕ a`**: `Π_(j ≠ a) f(a ⊕ j) = Π_(j ≠ 0) f(j)` over `[0, 2^n)`. -/
theorem prod_erase_xor {M : Type} [CommMonoid M] {n a : Nat} (ha : a < 2 ^ n) (f : Nat → M) :
    ∏ j ∈ (Finset.range (2 ^ n)).erase a, f (a ^^^ j) = ∏ j ∈ (Finset.range (2 ^ n)).erase 0, f j := by
  refine Finset.prod_nbij' (a ^^^ ·) (a ^^^ ·) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_range] at hj ⊢
    exact ⟨fun h ↦ hj.1 (Nat.xor_eq_zero_iff.mp h).symm, Nat.xor_lt_two_pow ha hj.2⟩
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_range] at hj ⊢
    refine ⟨fun h ↦ hj.1 ?_, Nat.xor_lt_two_pow ha hj.2⟩
    rw [← Nat.xor_xor_cancel_left a j, h, Nat.xor_self]
  · intro j _
    exact Nat.xor_xor_cancel_left a j
  · intro j _
    exact Nat.xor_xor_cancel_left a j
  · intro j _
    rfl

theorem mul_two_pow_xor (a b r : Nat) : (a ^^^ b) * 2 ^ r = a * 2 ^ r ^^^ b * 2 ^ r := by
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_xor_distrib]

/-! ## The block subspaces -/

/-- The vectors `β_r, …, β_(r+s−1)` in `E`. -/
def betaVecs (r s : Nat) : List E := (List.range s).map fun j ↦ kE (beta (r + j))

/-- **The steps of `U_s`**, `e_j = Z_(U_j)(β_(r+j))`. -/
def uSteps (r s : Nat) : List E := stepsOf (betaVecs r s)

/-- **`Z_(U_s)`**, the subspace polynomial of `U_s = span(β_r, …, β_(r+s−1))`. -/
def zU (r s : Nat) (x : E) : E := subZ (uSteps r s) x

/-- `Π_(j < s) e_j`, the normalisation. -/
def zNorm (r s : Nat) : E := (uSteps r s).prod

/-- **`Ẑ_s = Z_(U_s) / Π e_j`**, the normalised subspace polynomial the verifier evaluates. -/
def zHat (r s : Nat) (x : E) : E := zU r s x / zNorm r s

theorem betaVecs_succ (r s : Nat) : betaVecs r (s + 1) = betaVecs r s ++ [kE (beta (r + s))] := by
  simp [betaVecs, List.range_succ]

theorem uSteps_succ (r s : Nat) : uSteps r (s + 1) = uSteps r s ++ [zU r s (kE (beta (r + s)))] := by
  rw [uSteps, betaVecs_succ, stepsOf_append]
  rfl

theorem length_uSteps (r s : Nat) : (uSteps r s).length = s := by
  rw [uSteps, length_stepsOf, betaVecs, List.length_map, List.length_range]

theorem zU_add (r s : Nat) (x y : E) : zU r s (x + y) = zU r s x + zU r s y := subZ_add _ x y

theorem zHat_add (r s : Nat) (x y : E) : zHat r s (x + y) = zHat r s x + zHat r s y := by
  rw [zHat, zHat, zHat, zU_add, add_div]

theorem zU_zero_arg (r s : Nat) : zU r s 0 = 0 := subZ_zero _

/-- A prefix of the steps is the steps of the prefix. -/
theorem uSteps_prefix (r : Nat) {j count : Nat} (h : j ≤ count) : ∃ rest, uSteps r count = uSteps r j ++ rest := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨rest, hr⟩ := ih (by omega)
    refine ⟨rest ++ [zU r (j + d) (kE (beta (r + (j + d))))], ?_⟩
    rw [← Nat.add_assoc, uSteps_succ, hr, List.append_assoc]

theorem take_uSteps (r : Nat) {j count : Nat} (h : j ≤ count) : (uSteps r count).take j = uSteps r j := by
  obtain ⟨rest, hr⟩ := uSteps_prefix r h
  rw [hr, List.take_left' (length_uSteps r j)]

theorem getD_uSteps (r : Nat) {j count : Nat} (h : j < count) :
    (uSteps r count).getD j 0 = zU r j (kE (beta (r + j))) := by
  obtain ⟨rest, hr⟩ := uSteps_prefix r (show j + 1 ≤ count by omega)
  rw [hr, uSteps_succ, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right
    (by rw [length_uSteps]), length_uSteps, Nat.sub_self]
  rfl

theorem subZ_replicate_one (s : Nat) (x : E) : subZ (List.replicate s 1) x = sq^[s] x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.replicate_succ', subZ_append, ih, Function.iterate_succ_apply']
    show _ = _ * _ + _
    ring

section Cantor

variable (h : CantorOK)
include h

theorem omega_two_pow {l : Nat} (hl : l < extBasis) : omega (2 ^ l) = kE (beta l) := by
  rw [omega_eq h]
  exact Heap.omega_two_pow _ hl

theorem omega_ne_zero {a : Nat} (h0 : a ≠ 0) (ha : a < 2 ^ extBasis) : omega a ≠ 0 := fun h' ↦
  h0 (omega_injOn h ha (Nat.two_pow_pos _) (h'.trans omega_zero.symm))

/-- **The span of `β_r, …, β_(r+s−1)`** as the Rust lists it: `ω_(y 2^r)`, `y < 2^s`. -/
theorem spanList_betaVecs (r : Nat) : ∀ s, r + s ≤ extBasis →
    spanList (betaVecs r s) = (List.range (2 ^ s)).map fun y ↦ omega (y * 2 ^ r)
  | 0, _ => by simp [betaVecs, spanList_nil, omega_zero]
  | s + 1, hs => by
    rw [betaVecs_succ, spanList_append, spanList_betaVecs r s (by omega), pow_succ, mul_two, List.range_add,
      List.map_append, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro y hy
    have hy : y < 2 ^ s := List.mem_range.mp hy
    simp only [Function.comp]
    have hlt : y * 2 ^ r < 2 ^ (r + s) := by
      rw [pow_add, mul_comm (2 ^ r)]
      exact Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos _)
    have e : (2 ^ s + y) * 2 ^ r = 2 ^ (r + s) ^^^ y * 2 ^ r := by
      rw [add_mul, ← pow_add, add_comm s r]
      exact Heap.add_eq_xor_of_dvd (dvd_refl _) hlt
    rw [e, omega_xor h, omega_two_pow h (by omega), add_comm]

/-- **`Z_(U_s)` as a product** over the subspace. -/
theorem zU_eq_prod {r s : Nat} (hrs : r + s ≤ extBasis) (x : E) :
    zU r s x = ∏ y ∈ Finset.range (2 ^ s), (x + omega (y * 2 ^ r)) := by
  rw [zU, uSteps, subZ_stepsOf, spanList_betaVecs h r s hrs, List.map_map, prod_range_list]
  rfl

/-- **The normalisation is the product of the subspace's nonzero points.** -/
theorem zNorm_eq_prod {r s : Nat} (hrs : r + s ≤ extBasis) :
    zNorm r s = ∏ y ∈ (Finset.range (2 ^ s)).erase 0, omega (y * 2 ^ r) := by
  rw [zNorm, uSteps, ← prod_tail_spanList, spanList_betaVecs h r s hrs]
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ s = n + 1 := ⟨2 ^ s - 1, by have := Nat.two_pow_pos s; omega⟩
  rw [hn, tail_prod_range]

/-- **The steps are nonzero**: `e_s = Z_(U_s)(β_(r+s)) ≠ 0`. -/
theorem kappa_ne_zero {r s : Nat} (hrs : r + s < extBasis) : zU r s (kE (beta (r + s))) ≠ 0 := by
  rw [zU_eq_prod h (by omega), Finset.prod_ne_zero_iff]
  intro y hy
  have hy := Finset.mem_range.mp hy
  have hlt : y * 2 ^ r < 2 ^ (r + s) := by
    rw [pow_add, mul_comm (2 ^ r)]
    exact Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos _)
  have hb : 2 ^ (r + s) < 2 ^ extBasis := Nat.pow_lt_pow_right (by norm_num) hrs
  rw [← omega_two_pow h hrs, ← omega_xor h]
  refine omega_ne_zero h (fun h0 ↦ ?_) (Nat.xor_lt_two_pow (by omega) (by omega))
  rw [Nat.xor_eq_zero_iff] at h0
  omega

theorem zNorm_ne_zero {r : Nat} : ∀ s, r + s ≤ extBasis → zNorm r s ≠ 0
  | 0, _ => by simp [zNorm, uSteps, betaVecs, stepsOf_nil]
  | s + 1, hs => by
    rw [zNorm, uSteps_succ, List.prod_append, List.prod_singleton]
    exact mul_ne_zero (zNorm_ne_zero s (by omega)) (kappa_ne_zero h (by omega))

/-- **The Cantor subspace's steps are ones**: `Z_(V_m) = S^m` and `Z_(V_m)` normalised. -/
theorem uSteps_zero (m : Nat) (hm : m ≤ extBasis) : uSteps 0 m = List.replicate m 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [uSteps_succ, zU, ih (by omega), subZ_replicate_one, List.replicate_succ']
    congr 2
    rw [Nat.zero_add]
    show sq^[m] ((cantorBasis h).β m) = 1
    rw [QuotientSecurity.CantorBasis.iterate _ m m (by omega), ite_eq_left (le_refl m), Nat.sub_self]
    exact (cantorBasis h).zero

/-- **`Z_(V_m) = S^m`**, the verifier's `w_m`. -/
theorem zU_zero {m : Nat} (hm : m ≤ extBasis) (x : E) : zU 0 m x = sq^[m] x := by
  rw [zU, uSteps_zero h m hm, subZ_replicate_one]

theorem zNorm_zero {m : Nat} (hm : m ≤ extBasis) : zNorm 0 m = 1 := by
  rw [zNorm, uSteps_zero h m hm, List.prod_replicate, one_pow]

/-- `S^m(x) = Π_(j < 2^m) (x + ω_j)`. -/
theorem sq_iterate_eq_prod {m : Nat} (hm : m ≤ extBasis) (x : E) :
    sq^[m] x = ∏ j ∈ Finset.range (2 ^ m), (x + omega j) := by
  rw [← zU_zero h hm, zU_eq_prod h (by omega)]
  simp

end Cantor

/-! ## A pair's positions -/

/-- Position `y` of a pair: row `firstRow + y`, role `k`. -/
def pairPos (r fr k y : Nat) : Nat := (fr + y) * 2 ^ r + k

/-- **The pair's shape**, what `Circuit.validate` asks of a pair (rows of `2^r`, `N = 2^m`): its first row aligned
to its `2^s` rows, inside the `2^(m−r)` rows, its role in the row; `m ≤ 36` (validate asks `m + 3 ≤ 28`). -/
structure PairShape (m r s fr k : Nat) : Prop where
  aligned : 2 ^ s ∣ fr
  rows : fr + 2 ^ s ≤ 2 ^ (m - r)
  role : k < 2 ^ r
  width : r ≤ m
  small : m ≤ extBasis

/-- **Position `j` is the pair's**: `j = (firstRow + y) 2^r + k` for some `y < 2^s`. -/
def InPair (r s fr k j : Nat) : Prop := ∃ y < 2 ^ s, j = (fr + y) * 2 ^ r + k

instance (r s fr k j : Nat) : Decidable (InPair r s fr k j) :=
  inferInstanceAs (Decidable (∃ y < 2 ^ s, j = (fr + y) * 2 ^ r + k))

/-- The pair's first position. -/
def pairBase (r fr k : Nat) : Nat := fr * 2 ^ r + k

/-- **The pair's positions**. -/
def pairSet (r s fr k : Nat) : Finset Nat := (Finset.range (2 ^ s)).image (pairPos r fr k)

/-- The other positions of `V_m`. -/
def complSet (m r s fr k : Nat) : Finset Nat := (Finset.range (2 ^ m)).filter (· ∉ pairSet r s fr k)

section Shape

variable {m r s fr k : Nat} (hp : PairShape m r s fr k)
include hp

theorem PairShape.s_le : r + s ≤ m := by
  have h1 : 2 ^ s ≤ 2 ^ (m - r) := le_trans (Nat.le_add_left _ _) hp.rows
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
  have := hp.width
  omega

theorem PairShape.pairPos_eq {y : Nat} (hy : y < 2 ^ s) : pairPos r fr k y = pairBase r fr k ^^^ y * 2 ^ r := by
  have hs := hp.s_le
  have hk := hp.role
  have hrs : 2 ^ r ≤ 2 ^ (r + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hylt : y * 2 ^ r < 2 ^ (r + s) := by
    rw [pow_add, mul_comm (2 ^ r)]
    exact Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos _)
  have hfr : 2 ^ (r + s) ∣ fr * 2 ^ r := by
    rw [pow_add, mul_comm (2 ^ r)]
    exact Nat.mul_dvd_mul_right hp.aligned _
  have e1 : y * 2 ^ r + k = y * 2 ^ r ^^^ k := Heap.add_eq_xor_of_dvd (Nat.dvd_mul_left _ _) hk
  have e2 : fr * 2 ^ r + (y * 2 ^ r ^^^ k) = fr * 2 ^ r ^^^ (y * 2 ^ r ^^^ k) :=
    Heap.add_eq_xor_of_dvd hfr (Nat.xor_lt_two_pow hylt (by omega))
  have e3 : fr * 2 ^ r + k = fr * 2 ^ r ^^^ k := Heap.add_eq_xor_of_dvd (Nat.dvd_mul_left _ _) hk
  unfold pairPos pairBase
  rw [add_mul, Nat.add_assoc, e1, e2, e3, Nat.xor_assoc, Nat.xor_comm k, ← Nat.xor_assoc]

theorem PairShape.pairPos_lt {y : Nat} (hy : y < 2 ^ s) : pairPos r fr k y < 2 ^ m := by
  have hk := hp.role
  have hrows := hp.rows
  have hw := hp.width
  have : (fr + y + 1) * 2 ^ r ≤ 2 ^ (m - r) * 2 ^ r := Nat.mul_le_mul_right _ (by omega)
  rw [← pow_add, Nat.sub_add_cancel hw] at this
  unfold pairPos
  rw [add_mul, one_mul] at this
  omega

omit hp in
theorem pairPos_injective : Function.Injective (pairPos r fr k) := by
  intro a b hab
  unfold pairPos at hab
  have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos r) (Nat.add_right_cancel hab)
  omega

omit hp in
theorem card_pairSet : (pairSet r s fr k).card = 2 ^ s := by
  rw [pairSet, Finset.card_image_of_injective _ pairPos_injective, Finset.card_range]

theorem PairShape.pairSet_subset : pairSet r s fr k ⊆ Finset.range (2 ^ m) := by
  intro i hi
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (hp.pairPos_lt (Finset.mem_range.mp hy))

theorem PairShape.card_complSet : (complSet m r s fr k).card = 2 ^ m - 2 ^ s := by
  rw [complSet, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hp.pairSet_subset, card_pairSet, Finset.card_range]

omit hp in
theorem pairBase_mem : pairBase r fr k ∈ pairSet r s fr k := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos s), ?_⟩
  unfold pairPos pairBase
  rw [Nat.add_zero]

end Shape

/-! ## The indicator -/

/-- **A pair's indicator** `I_p = Π e_j · Π_(j ∉ p, j < N) (X + ω_j)`. -/
noncomputable def indPoly (m r s fr k : Nat) : E[X] :=
  C (zNorm r s) * ∏ j ∈ complSet m r s fr k, (X + C (omega j))

theorem natDegree_indPoly_le {m r s fr k : Nat} (hp : PairShape m r s fr k) :
    (indPoly m r s fr k).natDegree ≤ 2 ^ m - 2 ^ s := by
  unfold indPoly
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  rw [← hp.card_complSet, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun j _ ↦ (natDegree_X_add_C (omega j)).le

theorem indPoly_eval (m r s fr k : Nat) (x : E) :
    (indPoly m r s fr k).eval x = zNorm r s * ∏ j ∈ complSet m r s fr k, (x + omega j) := by
  simp [indPoly, eval_prod]

section Values

variable (h : CantorOK) {m r s fr k : Nat} (hp : PairShape m r s fr k)
include h hp

/-- The pair's positions as points: `ω_(pairPos y) = ω_base + ω_(y 2^r)`. -/
theorem omega_pairPos {y : Nat} (hy : y < 2 ^ s) : omega (pairPos r fr k y) = omega (pairBase r fr k) + omega (y * 2 ^ r) := by
  rw [hp.pairPos_eq hy, omega_xor h]

/-- `Π_(j ∈ p) (x + ω_j) = Z_(U_s)(x + ω_base)`. -/
theorem prod_pairSet (x : E) : ∏ j ∈ pairSet r s fr k, (x + omega j) = zU r s (x + omega (pairBase r fr k)) := by
  have hs := hp.s_le
  rw [pairSet, Finset.prod_image fun a _ b _ hab ↦ pairPos_injective hab, zU_eq_prod h (by have := hp.small; omega)]
  refine Finset.prod_congr rfl fun y hy ↦ ?_
  rw [omega_pairPos h hp (Finset.mem_range.mp hy), add_assoc]

/-- **`Z_(V_m)` splits** into the pair's coset and the rest. -/
theorem sq_iterate_split (x : E) :
    sq^[m] x = zU r s (x + omega (pairBase r fr k)) * ∏ j ∈ complSet m r s fr k, (x + omega j) := by
  rw [sq_iterate_eq_prod h hp.small, ← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 ^ m))
    (· ∈ pairSet r s fr k), Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hp.pairSet_subset,
    prod_pairSet h hp]
  rfl

omit h hp in
/-- **The indicator is zero off the pair** on `V_m`. -/
theorem indPoly_eval_not_mem {i : Nat} (hi : i < 2 ^ m) (hni : i ∉ pairSet r s fr k) :
    (indPoly m r s fr k).eval (omega i) = 0 := by
  rw [indPoly_eval, Finset.prod_eq_zero (i := i)
    (show i ∈ complSet m r s fr k from Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hni⟩)
    (CharTwo.add_self_eq_zero (omega i)), mul_zero]

/-- **The indicator is one on the pair.** -/
theorem indPoly_eval_mem {i : Nat} (hi : i ∈ pairSet r s fr k) : (indPoly m r s fr k).eval (omega i) = 1 := by
  have hs := hp.s_le
  have hsmall := hp.small
  obtain ⟨yi, hyi, rfl⟩ := Finset.mem_image.mp hi
  have hyi := Finset.mem_range.mp hyi
  set i := pairPos r fr k yi
  have hiN : i < 2 ^ m := hp.pairPos_lt hyi
  -- every other point of `V_m`: `Π_(j ≠ i) (ω_i + ω_j) = 1`
  have hA : ∏ j ∈ (Finset.range (2 ^ m)).erase i, (omega i + omega j) = 1 := by
    have e : ∀ j, omega i + omega j = omega (i ^^^ j) := fun j ↦ (omega_xor h i j).symm
    simp only [e]
    rw [prod_erase_xor hiN, ← zNorm_zero h hsmall, zNorm_eq_prod h (by omega)]
    simp
  -- the pair's other points: `Π_(j ∈ p, j ≠ i) (ω_i + ω_j) = Π e_j`
  have hB : ∏ j ∈ (pairSet r s fr k).erase i, (omega i + omega j) = zNorm r s := by
    rw [pairSet, ← Finset.image_erase pairPos_injective, Finset.prod_image fun a ha b hb hab ↦
      pairPos_injective hab, zNorm_eq_prod h (by omega), ← prod_erase_xor hyi]
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    have hy := Finset.mem_range.mp (Finset.mem_of_mem_erase hy)
    rw [omega_pairPos h hp hyi, omega_pairPos h hp hy, mul_two_pow_xor, omega_xor h]
    have h2 : ∀ a b c : E, a + b + (a + c) = b + c := fun a b c ↦ by
      have : (2 : E) = 0 := CharTwo.two_eq_zero
      linear_combination a * this
    exact h2 _ _ _
  have hsplit : ∏ j ∈ (Finset.range (2 ^ m)).erase i, (omega i + omega j) =
      (∏ j ∈ (pairSet r s fr k).erase i, (omega i + omega j)) *
        ∏ j ∈ complSet m r s fr k, (omega i + omega j) := by
    rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.range (2 ^ m)).erase i) (· ∈ pairSet r s fr k)]
    congr 1
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨⟨hji, _⟩, hj⟩; exact ⟨hji, hj⟩
      · rintro ⟨hji, hj⟩; exact ⟨⟨hji, Finset.mem_range.mp (hp.pairSet_subset hj)⟩, hj⟩
    · congr 1
      ext j
      simp only [complSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hj⟩, hjp⟩; exact ⟨hj, hjp⟩
      · rintro ⟨hj, hjp⟩
        refine ⟨⟨fun hji ↦ hjp ?_, hj⟩, hjp⟩
        rw [hji]
        exact hi
  rw [indPoly_eval, ← hB, ← hsplit, hA]

/-- **The indicator at `t`** off the pair's coset: `I_p(t) = w_m(t) / Ẑ_s(t + ω_base)`, `w_m = S^m`. -/
theorem indPoly_eval_t {t : E} (ht : zU r s (t + omega (pairBase r fr k)) ≠ 0) :
    (indPoly m r s fr k).eval t = sq^[m] t / zHat r s (t + omega (pairBase r fr k)) := by
  have hs := hp.s_le
  have hn := zNorm_ne_zero h s (show r + s ≤ extBasis by have := hp.small; omega)
  rw [indPoly_eval, sq_iterate_split h hp t, zHat]
  field_simp

/-- **The indicator times the pair's denominator is `w_m`**, at every `t`: `I_p(t) Ẑ_s(t + ω_base) = S^m(t)`. -/
theorem indPoly_eval_mul (t : E) :
    (indPoly m r s fr k).eval t * zHat r s (t + omega (pairBase r fr k)) = sq^[m] t := by
  have hs := hp.s_le
  have hn := zNorm_ne_zero h s (show r + s ≤ extBasis by have := hp.small; omega)
  rw [indPoly_eval, sq_iterate_split h hp t, zHat]
  field_simp

/-- **The indicator on `V_m`**: one on the pair's positions `(firstRow + y) 2^r + k`, `y < 2^s`, zero elsewhere. -/
theorem indPoly_eval_omega {i : Nat} (hi : i < 2 ^ m) :
    (indPoly m r s fr k).eval (omega i) = if InPair r s fr k i then 1 else 0 := by
  by_cases hm : InPair r s fr k i
  · rw [ite_eq_left hm]
    obtain ⟨y, hy, rfl⟩ := hm
    exact indPoly_eval_mem h hp (Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr hy, rfl⟩)
  · rw [ite_eq_right hm]
    refine indPoly_eval_not_mem hi fun hmem ↦ hm ?_
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hmem
    exact ⟨y, Finset.mem_range.mp hy, he.symm⟩

/-- **`t` is on the pair's coset** exactly when `Z_(U_s)(t + ω_base) = 0`. -/
theorem zU_eq_zero_iff (t : E) :
    zU r s (t + omega (pairBase r fr k)) = 0 ↔ ∃ y < 2 ^ s, t = omega (pairPos r fr k y) := by
  have hs := hp.s_le
  rw [← prod_pairSet h hp, pairSet, Finset.prod_image fun a _ b _ hab ↦ pairPos_injective hab,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨y, hy, h0⟩; exact ⟨y, hy, CharTwo.add_eq_zero.mp h0⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, CharTwo.add_self_eq_zero _⟩

end Values

/-- info: 'Pi2.Piop.indPoly_eval_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.indPoly_eval_mem

/-- info: 'Pi2.Piop.indPoly_eval_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.indPoly_eval_not_mem

/-- info: 'Pi2.Piop.indPoly_eval_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.indPoly_eval_t

/-- info: 'Pi2.Piop.indPoly_eval_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.indPoly_eval_mul

/-- info: 'Pi2.Piop.indPoly_eval_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.indPoly_eval_omega

/-- info: 'Pi2.Piop.natDegree_indPoly_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.natDegree_indPoly_le

end Pi2.Piop

end
