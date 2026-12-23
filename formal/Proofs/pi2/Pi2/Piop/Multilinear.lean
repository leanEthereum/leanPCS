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

/-- **The low variables first**: the multilinear extension of a table over `r + s` variables is the one over the low
`r` of the fold values `k ↦ mle_s(h ↦ A_(k + 2^r h))(x_r, …)` — `W`'s claims read the row's fold values
`a_k = ĝ(k)` so. -/
theorem mleAt_split (r : ℕ) (A : ℕ → F) (z : ℕ → F) :
    ∀ s, mleAt (r + s) A z = mleAt r (fun k ↦ mleAt s (fun h ↦ A (k + 2 ^ r * h)) (fun l ↦ z (r + l))) z
  | 0 => by simp only [Nat.add_zero, mleAt_zero, mul_zero, Nat.add_zero]
  | s + 1 => by
    rw [← Nat.add_assoc, mleAt_succ, mleAt_split r _ z s]
    refine mleAt_congr r (fun k _ ↦ ?_) z
    rw [mleAt_succ]
    refine mleAt_congr s (fun h _ ↦ ?_) _
    rw [pow_add, show 2 ^ r * 2 ^ s + (k + 2 ^ r * h) = k + 2 ^ r * (2 ^ s + h) by ring]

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

/-! ## The layers of `foldCells` and `eqCells` -/

/-- A list whose entries each give two: entry `2K + b` is child `b` of entry `K`. -/
theorem flatMap_two_getD {α : Type} (G : α × ℕ → List α) (hG : ∀ x, (G x).length = 2) (d : α) :
    ∀ (L : List α) (n K b : ℕ), K < L.length → b < 2 →
      ((L.zipIdx n).flatMap G).getD (2 * K + b) d = (G (L.getD K d, n + K)).getD b d
  | [], _, _, _, hK, _ => absurd hK (by simp)
  | x :: L, n, K, b, hK, hb => by
    rw [List.zipIdx_cons, List.flatMap_cons]
    rcases K with _ | K
    · rw [List.getD_append _ _ _ _ (by rw [hG]; omega)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by rw [hG]; omega), hG,
        show 2 * (K + 1) + b - 2 = 2 * K + b by omega, flatMap_two_getD G hG d L (n + 1) K b (by simpa using hK) hb]
      simp [Nat.add_assoc, Nat.add_comm 1 K]

theorem flatMap_two_length {α : Type} (G : α × ℕ → List α) (hG : ∀ x, (G x).length = 2) :
    ∀ (L : List α) (n : ℕ), ((L.zipIdx n).flatMap G).length = 2 * L.length
  | [], _ => rfl
  | x :: L, n => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, hG, flatMap_two_length G hG L (n + 1)]
    simp; ring

/-- `ω_(2K + 1) = ω_(2K) + 1`: the odd child's coordinate. -/
theorem omega_two_mul_add_one (h : CantorOK) (K : ℕ) : omega (2 * K + 1) = omega (2 * K) + 1 := by
  rw [Heap.add_eq_xor_of_dvd (r := 1) (by simp) (by norm_num), omega_xor h, omega_eq h 1,
    Heap.omega_one _ (by decide)]

theorem omega_shift (h : CantorOK) (g r : ℕ) :
    omega (g >>> r) = omega (2 * (g >>> (r + 1))) + (if (g >>> r) % 2 = 0 then 0 else 1) := by
  have hg : g >>> r = 2 * (g >>> (r + 1)) + (g >>> r) % 2 := by rw [Nat.shiftRight_succ]; omega
  split
  · rename_i h0; rw [add_zero]; congr 1; omega
  · rename_i h1
    rw [← omega_two_mul_add_one h]; congr 1; omega

/-- **The row's cells from the fold values** (`foldCells`, layer by layer): with the layers below `L`, entry `g`
of the last layer is the multilinear extension of entry `g >> r` of `L` at `y_l = w_l + ω_(g >> l)`. -/
theorem foldCells_layers (h : CantorOK) (w : Array E) :
    ∀ (r : ℕ) (L : List (Array E)),
      ((List.range r).reverse.foldl (fun (layer : List (Array E)) l ↦
          let half := 2 ^ l
          layer.zipIdx.flatMap fun (parent, k) ↦
            let z := at! w l + kE (point (2 * k))
            let d := (List.range half).map fun j ↦ at! parent j + at! parent (j + half)
            let even := (List.range half).map fun j ↦ at! parent j + z * d.getD j 0
            let odd := (List.range half).map fun j ↦ even.getD j 0 + d.getD j 0
            [even.toArray, odd.toArray]) L).length = L.length * 2 ^ r ∧
      ∀ g < L.length * 2 ^ r,
        at! (((List.range r).reverse.foldl (fun (layer : List (Array E)) l ↦
          let half := 2 ^ l
          layer.zipIdx.flatMap fun (parent, k) ↦
            let z := at! w l + kE (point (2 * k))
            let d := (List.range half).map fun j ↦ at! parent j + at! parent (j + half)
            let even := (List.range half).map fun j ↦ at! parent j + z * d.getD j 0
            let odd := (List.range half).map fun j ↦ even.getD j 0 + d.getD j 0
            [even.toArray, odd.toArray]) L).getD g default) 0 =
          mleAt r (at! (L.getD (g >>> r) default)) (fun l ↦ at! w l + omega (g >>> l)) := by
  intro r
  induction r with
  | zero => intro L; simp [mleAt_zero]
  | succ r ih =>
    intro L
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
    have hG : ∀ x : Array E × ℕ, ((fun (x : Array E × ℕ) ↦ match x with
        | (parent, k) =>
          let z := at! w r + kE (point (2 * k))
          let d := (List.range (2 ^ r)).map fun j ↦ at! parent j + at! parent (j + 2 ^ r)
          let even := (List.range (2 ^ r)).map fun j ↦ at! parent j + z * d.getD j 0
          let odd := (List.range (2 ^ r)).map fun j ↦ even.getD j 0 + d.getD j 0
          [even.toArray, odd.toArray]) x).length = 2 := fun _ ↦ rfl
    obtain ⟨hlen, hval⟩ := ih (List.flatMap _ (L.zipIdx))
    rw [flatMap_two_length _ hG] at hlen hval
    refine ⟨by rw [hlen, pow_succ]; ring, fun g hg ↦ ?_⟩
    have hK : g >>> (r + 1) < L.length := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hg)
    have hgr : g >>> r = 2 * (g >>> (r + 1)) + (g >>> r) % 2 := by rw [Nat.shiftRight_succ]; omega
    rw [hval g (by rw [pow_succ] at hg; linarith), hgr, flatMap_two_getD _ hG _ L 0 _ _ hK (Nat.mod_lt _ (by norm_num)),
      mleAt_succ]
    refine mleAt_congr r (fun j hj ↦ ?_) _
    rw [zero_add, omega_shift h g r]
    rcases Nat.mod_two_eq_zero_or_one (g >>> r) with hb | hb
    · simp only [hb, ite_true, add_zero]
      simp [at!, Array.getD_eq_getD_getElem?, hj, omega, Nat.add_comm j]
      ring
    · simp only [hb, show (1 : ℕ) ≠ 0 by decide, ite_false]
      simp [at!, Array.getD_eq_getD_getElem?, hj, omega, Nat.add_comm j]
      ring

theorem at!_map_toArray (L : List (Array E)) {c : ℕ} (hc : c < L.length) :
    at! ((L.map fun v ↦ at! v 0).toArray) c = at! (L.getD c default) 0 := by
  simp [at!, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hc]

/-- **The row's cells from the fold values** (`foldCells`): cell `c < 2^r` is `mleAt r a (y(c))`,
`y_l(c) = w_l + ω_(c >> l)`. -/
theorem foldCells_eq (h : CantorOK) (w a : Array E) (r : ℕ) {c : ℕ} (hc : c < 2 ^ r) :
    at! (foldCells w a r) c = mleAt r (at! a) (fun l ↦ at! w l + omega (c >>> l)) := by
  obtain ⟨hlen, hval⟩ := foldCells_layers h w r [a]
  have hc' : c < [a].length * 2 ^ r := by simpa using hc
  have hsh : c >>> r = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hc
  have hv := hval c hc'
  rw [hsh] at hv
  simp only [List.getD_cons_zero] at hv
  simp only [List.length_singleton, one_mul] at hlen
  unfold foldCells
  dsimp only
  rw [at!_map_toArray _ (by rw [hlen]; exact hc)]
  exact hv

/-- **`p̂` layer by layer** (`eqCells`): entry `g` of the last layer is entry `g >> n` of `L` times
`Π_(l<n) (1 + w_l + ρ_l + ω_(g >> l))`. -/
theorem eqCells_layers (h : CantorOK) (w : Array E) (rho : List E) :
    ∀ (n : ℕ) (L : List E),
      ((List.range n).reverse.foldl (fun (layer : List E) l ↦
          layer.zipIdx.flatMap fun (parent, k) ↦
            let f := 1 + at! w l + rho.getD l 0 + kE (point (2 * k))
            let even := parent * f
            [even, even + parent]) L).length = L.length * 2 ^ n ∧
      ∀ g < L.length * 2 ^ n,
        ((List.range n).reverse.foldl (fun (layer : List E) l ↦
          layer.zipIdx.flatMap fun (parent, k) ↦
            let f := 1 + at! w l + rho.getD l 0 + kE (point (2 * k))
            let even := parent * f
            [even, even + parent]) L).getD g 0 =
          L.getD (g >>> n) 0 * ∏ l ∈ range n, (1 + at! w l + rho.getD l 0 + omega (g >>> l)) := by
  intro n
  induction n with
  | zero => intro L; simp
  | succ n ih =>
    intro L
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
    have hG : ∀ x : E × ℕ, ((fun (x : E × ℕ) ↦ match x with
        | (parent, k) =>
          let f := 1 + at! w n + rho.getD n 0 + kE (point (2 * k))
          let even := parent * f
          [even, even + parent]) x).length = 2 := fun _ ↦ rfl
    obtain ⟨hlen, hval⟩ := ih (List.flatMap _ (L.zipIdx))
    rw [flatMap_two_length _ hG] at hlen hval
    refine ⟨by rw [hlen, pow_succ]; ring, fun g hg ↦ ?_⟩
    have hK : g >>> (n + 1) < L.length := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hg)
    have hgr : g >>> n = 2 * (g >>> (n + 1)) + (g >>> n) % 2 := by rw [Nat.shiftRight_succ]; omega
    have key : (List.flatMap (fun (x : E × ℕ) ↦ match x with
        | (parent, k) =>
          let f := 1 + at! w n + rho.getD n 0 + kE (point (2 * k))
          let even := parent * f
          [even, even + parent]) L.zipIdx).getD (2 * (g >>> (n + 1)) + (g >>> n) % 2) 0 =
        L.getD (g >>> (n + 1)) 0 *
          (1 + at! w n + rho.getD n 0 + omega (2 * (g >>> (n + 1)) + (g >>> n) % 2)) := by
      rw [flatMap_two_getD _ hG _ L 0 _ _ hK (Nat.mod_lt _ (by norm_num)), zero_add]
      rcases Nat.mod_two_eq_zero_or_one (g >>> n) with hb | hb
      · rw [hb]; simp [omega]
      · rw [hb, omega_two_mul_add_one h]; simp [omega]; ring
    rw [← hgr] at key
    rw [hval g (by rw [pow_succ] at hg; linarith), key, prod_range_succ]
    ring

/-- **`p̂ = eqCells w ρ g`**: cell `c < 2^|ρ|` is `g · Π_(l<|ρ|) (1 + y_l(c) + ρ_l)`, `y_l(c) = w_l + ω_(c >> l)`:
`g · eq(y(c), ρ)` (`sum_eqW_mul_eqW`). -/
theorem eqCells_eq (h : CantorOK) (w : Array E) (rho : List E) (root : E) {c : ℕ} (hc : c < 2 ^ rho.length) :
    at! (eqCells w rho root) c = root * ∏ l ∈ range rho.length, (1 + (at! w l + omega (c >>> l)) + rho.getD l 0) := by
  obtain ⟨hlen, hval⟩ := eqCells_layers h w rho rho.length [root]
  have hc' : c < [root].length * 2 ^ rho.length := by simpa using hc
  have hsh : c >>> rho.length = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hc
  have hv := hval c hc'
  rw [hsh] at hv
  simp only [List.length_singleton, one_mul] at hlen
  unfold eqCells
  rw [show ∀ (L : List E), at! L.toArray c = L.getD c 0 from fun L ↦ by
    simp [at!, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]]
  rw [hv]
  simp only [List.getD_cons_zero]
  congr 1
  exact prod_congr rfl fun l _ ↦ by ring

/-- info: 'Pi2.Piop.witnessByValues_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.witnessByValues_value

/-- info: 'Pi2.Piop.witnessByValues_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.witnessByValues_point

/-- info: 'Pi2.Piop.foldCells_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.foldCells_eq

/-- info: 'Pi2.Piop.eqCells_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.eqCells_eq

/-- info: 'Pi2.Piop.sum_eqW_mul_eqW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.sum_eqW_mul_eqW

/-- info: 'Pi2.Piop.mleAt_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.mleAt_split

end Pi2.Piop

end
