module

public import Pi2.Piop.Basic
public import Pi2.Piop.Fold

/-!
# π2's PIOP: the row's cells as multilinear evaluations

`crates/leanvm/rec/src/pi2/verifier.rs`: `W`'s claims evaluate the multilinear extension of `W`'s table; the row's
fold values are its cube `a_k = ĝ(k)` in the low `r` variables. Here `eqW r x k = Π_(l<r) (x_l if bit `l` of `k`,
else `1 + x_l`)` and `mleAt r a x = Σ_(k<2^r) eqW r x k · a_k`; and the verifier's three folds:

* `witnessByValues_value`: D8t's claim on `W` has value `foldAt r a ρ` (`Pi2.Piop.Fold`), its first `r`
  coordinates `ρ^(2^l)` (`witnessByValues_point`);
* `foldCells_eq`: the row's cells from the fold values are `mleAt r a (y(c))`, `y_l(c) = w_l + ω_(c >> l)`;
* `eqCells_eq`: `p̂_c = root · Π_(l<r) (1 + y_l(c) + ρ_l)`, which is `root · eq(y(c), ρ)` (`eq_coord`);
* `sum_eqW_mul_eqW`: `Σ_k eq(k, a) eq(k, b) = Π_l (1 + a_l + b_l)` (characteristic two).
-/

@[expose] public section

namespace Pi2.Piop

open Finset LeanVM.Parameters Spec.Pi2

section Generic

variable {F : Type} [Field F]

/-- **The weight of cube vertex `k`** at `x`: `Π_(l<r) (x_l if bit `l` of `k`, else `1 + x_l`)`. -/
def eqW (r : ℕ) (x : ℕ → F) (k : ℕ) : F := ∏ l ∈ range r, if k.testBit l then x l else 1 + x l

/-- **The multilinear extension** of `a` on the cube of `r` variables, at `x`. -/
def mleAt (r : ℕ) (a : ℕ → F) (x : ℕ → F) : F := ∑ k ∈ range (2 ^ r), eqW r x k * a k

/-- The fold weights are the weights at `(ρ, ρ², ρ⁴, …)`. -/
theorem eqPow_eq_eqW (r : ℕ) (ρ : F) (k : ℕ) : eqPow r ρ k = eqW r (fun l ↦ ρ ^ (2 ^ l)) k := rfl

/-- `W`'s fold value is the multilinear extension at `(ρ, ρ², ρ⁴, …)`. -/
theorem foldAt_eq_mleAt (r : ℕ) (a : ℕ → F) (ρ : F) : foldAt r a ρ = mleAt r a (fun l ↦ ρ ^ (2 ^ l)) := rfl

theorem eqW_congr (r : ℕ) {x y : ℕ → F} (h : ∀ l < r, x l = y l) (k : ℕ) : eqW r x k = eqW r y k :=
  prod_congr rfl fun l hl ↦ by rw [h l (mem_range.mp hl)]

theorem mleAt_congr_x (r : ℕ) (a : ℕ → F) {x y : ℕ → F} (h : ∀ l < r, x l = y l) : mleAt r a x = mleAt r a y :=
  sum_congr rfl fun k _ ↦ by rw [eqW_congr r h]

theorem mleAt_congr (r : ℕ) {a b : ℕ → F} (h : ∀ k < 2 ^ r, a k = b k) (x : ℕ → F) : mleAt r a x = mleAt r b x :=
  sum_congr rfl fun k hk ↦ by rw [h k (mem_range.mp hk)]

theorem eqW_succ_low (r : ℕ) (x : ℕ → F) {k : ℕ} (hk : k < 2 ^ r) : eqW (r + 1) x k = eqW r x k * (1 + x r) := by
  unfold eqW
  rw [prod_range_succ, Nat.testBit_eq_false_of_lt hk]
  rfl

theorem eqW_succ_high (r : ℕ) (x : ℕ → F) {k : ℕ} (hk : k < 2 ^ r) :
    eqW (r + 1) x (2 ^ r + k) = eqW r x k * x r := by
  unfold eqW
  rw [prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hk]
  simp only [Bool.not_false, ite_true]
  congr 1
  exact prod_congr rfl fun l hl ↦ by rw [Nat.testBit_two_pow_add_gt (mem_range.mp hl)]

/-- **The top variable folded first**: `mle_(r+1)(a)(x) = mle_r((1 + x_r) a_j + x_r a_(2^r + j))(x)`. -/
theorem mleAt_succ (r : ℕ) (a : ℕ → F) (x : ℕ → F) :
    mleAt (r + 1) a x = mleAt r (fun j ↦ (1 + x r) * a j + x r * a (2 ^ r + j)) x := by
  unfold mleAt
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [eqW_succ_low r x (mem_range.mp hk), eqW_succ_high r x (mem_range.mp hk)]
  ring

theorem mleAt_zero (a : ℕ → F) (x : ℕ → F) : mleAt 0 a x = a 0 := by simp [mleAt, eqW]

variable [CharP F 2]

/-- `eq` on one coordinate: `a b + (1 + a)(1 + b) = 1 + a + b`. -/
theorem eq_coord (a b : F) : a * b + (1 + a) * (1 + b) = 1 + a + b := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination (a * b) * h2

/-- **The cube identity**: `Σ_(k<2^r) eq(k, a) eq(k, b) = Π_(l<r) (1 + a_l + b_l)`. -/
theorem sum_eqW_mul_eqW (r : ℕ) (a b : ℕ → F) :
    ∑ k ∈ range (2 ^ r), eqW r a k * eqW r b k = ∏ l ∈ range r, (1 + a l + b l) := by
  induction r with
  | zero => simp [eqW]
  | succ r ih =>
    rw [pow_succ, mul_two, sum_range_add, prod_range_succ, ← ih, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [eqW_succ_low r a (mem_range.mp hk), eqW_succ_low r b (mem_range.mp hk),
      eqW_succ_high r a (mem_range.mp hk), eqW_succ_high r b (mem_range.mp hk), ← eq_coord]
    ring

end Generic

/-! ## The verifier's folds -/

/-- `at!` of an array built from a list over `range n`. -/
theorem at!_map_range (n : ℕ) (g : ℕ → E) {j : ℕ} (hj : j < n) : at! ((List.range n).map g).toArray j = g j := by
  simp [at!, Array.getD_eq_getD_getElem?, hj]

/-- **One step of the verifier's folds**: `a_j + x (a_j + a_(j+half))`, the top variable at `x`. -/
def foldStep (x : E) (half : ℕ) (f : Array E) : Array E :=
  ((List.range half).map fun j ↦ at! f j + x * (at! f j + at! f (j + half))).toArray

theorem foldStep_at (x : E) (half : ℕ) (f : Array E) {j : ℕ} (hj : j < half) :
    at! (foldStep x half f) j = (1 + x) * at! f j + x * at! f (half + j) := by
  rw [foldStep, at!_map_range _ _ hj, Nat.add_comm j]
  ring

/-- **The top-down fold** of `a` at `x` (variables `r − 1, …, 0`), as `witnessByValues` runs it. -/
theorem foldl_foldStep (x : ℕ → E) (r : ℕ) (a : Array E) :
    at! ((List.range r).reverse.foldl (fun f l ↦ foldStep (x l) (2 ^ l) f) a) 0 = mleAt r (at! a) x := by
  induction r generalizing a with
  | zero => simp [mleAt_zero]
  | succ r ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons, ih,
      mleAt_succ]
    exact mleAt_congr r (fun k hk ↦ foldStep_at _ _ _ hk) x

/-- `ρ`'s squares as `witnessByValues` makes them. -/
theorem rhoSquares_eq (rho : E) (n : ℕ) :
    (List.range n).foldl (fun (out : Array E) _ ↦ out.push (let x := out.back!; x * x)) #[rho] =
      ((List.range (n + 1)).map fun l ↦ rho ^ (2 ^ l)).toArray := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, show List.range (n + 1 + 1) = List.range (n + 1) ++ [n + 1] from
      List.range_succ, List.map_append, List.map_singleton, ← List.push_toArray]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 1
    rw [Array.back!, getElem!_pos _ _ (by simp)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, List.size_toArray, List.length_map,
      List.length_range, Nat.add_sub_cancel]
    rw [pow_succ, pow_mul, sq]

theorem rhos_at (rho : E) (r : ℕ) {l : ℕ} (hl : l < r) :
    at! (((List.range r).foldl (fun (out : Array E) _ ↦ out.push (let x := out.back!; x * x)) #[rho]).take r) l =
      rho ^ (2 ^ l) := by
  rw [rhoSquares_eq]
  simp [at!, Array.getD_eq_getD_getElem?, hl]

/-- **D8t's claim on `W`: its value** is `foldAt r a ρ`. -/
theorem witnessByValues_value (a : Array E) (rho : E) (w : Array E) (r mm : ℕ) :
    (witnessByValues a rho w r mm).2 = foldAt r (at! a) rho := by
  set R := ((List.range r).foldl (fun (out : Array E) _ ↦ out.push (let x := out.back!; x * x)) #[rho]).take r
  have h := foldl_foldStep (fun l ↦ at! R l) r a
  rw [foldAt_eq_mleAt, ← mleAt_congr_x r _ fun l hl ↦ rhos_at rho r hl, ← h]
  rfl

/-- **D8t's claim on `W`: its first `r` coordinates** are `ρ, ρ², …, ρ^(2^(r−1))`. -/
theorem witnessByValues_point (a : Array E) (rho : E) (w : Array E) (r mm : ℕ) :
    (witnessByValues a rho w r mm).1.take r = (List.range r).map fun l ↦ rho ^ (2 ^ l) := by
  unfold witnessByValues padded
  dsimp only
  rw [rhoSquares_eq, List.append_assoc, List.take_append_of_le_length (by simp)]
  simp only [Array.take_eq_extract, List.extract_toArray, List.extract_eq_take_drop, tsub_zero, List.drop_zero,
    List.take_take, min_self]
  rw [List.range_succ, List.map_append, List.map_singleton, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]

end Pi2.Piop

end
