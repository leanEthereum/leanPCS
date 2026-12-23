-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-B). Built on leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) tables
-- (`LeanVM/Protocol/Whir/Complete/{Tables,Opening,Encoding}.lean`, `EndToEnd/Complete/Gkr.lean`).
import V5zCore.View
import LeanVM.Protocol.EndToEnd.Complete.Gkr

/-!
# The lane rounds vanish when the claims' lines do: `vanish_of_lines`

`ZK_PLAIN_WHIR.md` §3, "A sufficient form of (sum)", for the view of `V5zCore.View` (mumbai's own `roundC0`,
`roundC2`, `foldAll`, `basisTable`, `stackTable`).

For a claim point `w` (an out-of-domain point `c.z k` or the claim point `P`) its **lane line points** are
`R w j` (`j = 0 … 6`): the in-lane coordinates of `w`, the lane coordinates `0 … j−1` at the challenges
`α 0 … α (j−1)` and the others those of `w` (`R w 0 = w`, `R w 6` has the lanes at `α`). In WHIR's variable order
(lanes first: `whirPt`) it is `linePt c w j = α_{<j} ++ (whirPt w)_{≥ j}`.

Round `i`'s polynomial at `X` is `Σ_w γ_w eq(w_{≤ i}, (α_{<i}, X)) φ_w(α_{<i}, X, w_{>i})`, `φ_w` the table's
polynomial with the in-lane coordinates at `w`'s; `φ_w` is affine on the line, zero at `X = w_i` (`R w i`) and at
`X = α_i` (`R w (i+1)`), so it vanishes on the line when `α_i ≠ w_i`; then the round polynomial is zero, so are its
two scalars (`roundC0`, `roundC2`).

* `eval_eq_multilinearEval_stack`: `t.eval q` is the extension of the stack table at `whirPt q`.
* `roundAt_eq_zero_of_lines` (list form), `vanish_of_lines_list`, and **`vanish_of_lines`** (the points `R w j` as
  table points, the sixth line point from `f₁ = 0`).
-/

namespace V5zCore.PlainView

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Complete
open Finset

noncomputable section

/-! ## Extensions of `E`-tables -/

/-- The extension at `r ++ s` is the fold at `r`'s extension at `s`. -/
theorem me_append (t r s : List E) :
    multilinearEval t (r ++ s) = multilinearEval (foldAll t r) s := by
  rw [multilinearEval_eq_foldAll, multilinearEval_eq_foldAll, foldAll_append]

/-- Entry `x` of the fold at `r` is the extension at `r ++ x`. -/
theorem getD_foldAll_eq (t r : List E) (m x : ℕ) (ht : t.length = 2 ^ (r.length + m)) (hx : x < 2 ^ m) :
    (foldAll t r).getD x 0 = multilinearEval t (r ++ boolPoint m x) := by
  rw [me_append, multilinearEval_boolPoint (length_foldAll r t m ht) hx]

/-- A sum against the equality kernel is the extension. -/
theorem sum_eq_multilinearEval (u s : List E) (m : ℕ) (hu : u.length = 2 ^ m) (hs : s.length = m) :
    ∑ x ∈ range (2 ^ m), eqEval s (boolPoint m x) * u.getD x 0 = multilinearEval u s := by
  rw [multilinearEval_eq_sum m u s hu hs]
  exact sum_congr rfl fun x _ ↦ by rw [eqEval_comm]; ring

/-- A fold at `X` is affine in `X`. -/
theorem foldPairs_line (X : E) : ∀ t : List E,
    foldPairs X t = axpy X (foldPairs 0 t) (axpy 1 (foldPairs 0 t) (foldPairs 1 t))
  | a :: b :: t => by
    have ih := foldPairs_line X t
    simp only [axpy] at ih ⊢
    simp only [foldPairs, List.zipWith_cons_cons]
    rw [← ih]
    congr 1
    linear_combination (-(a * X)) * two_eq_zero_E
  | [] => by simp [foldPairs, axpy]
  | [_] => by simp [foldPairs, axpy]

/-- **The extension is affine in its first coordinate.** -/
theorem me_cons_line (t s : List E) (X : E) :
    multilinearEval t (X :: s) =
      multilinearEval t (0 :: s) + X * (multilinearEval t (0 :: s) + multilinearEval t (1 :: s)) := by
  have h01 : (foldPairs 0 t).length = (foldPairs 1 t).length := by rw [length_foldPairs, length_foldPairs]
  rw [multilinearEval_cons, foldPairs_line X t, multilinearEval_axpy _ _ _ _
      (by rw [length_axpy _ _ _ h01]),
    multilinearEval_axpy _ _ _ _ h01, ← multilinearEval_cons, ← multilinearEval_cons, one_mul]

/-- An affine function zero at two distinct points is zero. -/
theorem me_cons_eq_zero (t s : List E) {x₁ x₂ : E} (hx : x₁ ≠ x₂)
    (h₁ : multilinearEval t (x₁ :: s) = 0) (h₂ : multilinearEval t (x₂ :: s) = 0) (X : E) :
    multilinearEval t (X :: s) = 0 := by
  rw [me_cons_line] at h₁ h₂ ⊢
  set A := multilinearEval t (0 :: s)
  set C := A + multilinearEval t (1 :: s)
  have hC : C = 0 := by
    have : (x₁ - x₂) * C = 0 := by linear_combination h₁ - h₂
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hx)
  have hA : A = 0 := by rw [hC, mul_zero, add_zero] at h₁; exact h₁
  rw [hA, hC]; ring

/-! ## The round's scalars from its polynomial -/

/-- An element of `E` off `0` and `1`. -/
theorem exists_ne_zero_one : ∃ t : E, t ≠ 0 ∧ t ≠ 1 := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset E) ⊆ {0, 1} := fun t _ ↦ by
    by_cases h0 : t = 0
    · simp [h0]
    · simp [h t h0]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ, card_E] at this
  have h2 : ({0, 1} : Finset E).card ≤ 2 := Finset.card_le_two
  omega

/-- **A round polynomial that vanishes everywhere has zero scalars.** -/
theorem roundC_eq_zero_of_dot (W g : List E) (hl : W.length = g.length) (he : Even W.length)
    (h : ∀ X : E, dot (foldPairs X W) (foldPairs X g) = 0) : roundC0 W g = 0 ∧ roundC2 W g = 0 := by
  have hX : ∀ X : E, roundC0 W g + (dot W g + roundC2 W g) * X + roundC2 W g * X ^ 2 = 0 := fun X ↦ by
    have := polyEval_roundQuad X W g hl he
    rw [h X, roundQuad, polyEval_three, sumE_eq, List.sum_singleton] at this
    exact this
  have h0 := hX 0
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  have h1 := hX 1
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_one
  have ht := hX t
  have hc2 : roundC2 W g * (t * (1 + t)) = 0 := by
    linear_combination ht - t * h1 + (t - 1) * h0 + (t * roundC2 W g) * two_eq_zero_E
  have h1t : (1 + t) ≠ 0 := fun h' ↦ ht1 (by linear_combination h' - two_eq_zero_E)
  refine ⟨h0, ?_⟩
  rcases mul_eq_zero.mp hc2 with h' | h'
  · exact h'
  · exact absurd h' (mul_ne_zero ht0 h1t)

/-! ## Claim points in WHIR's order -/

/-- A table point in WHIR's variable order: the six lane coordinates, then the in-lane ones. -/
def whirPt {n : ℕ} (w : Fin n → E) : List E := (List.ofFn w).drop (n - 6) ++ (List.ofFn w).take (n - 6)

@[simp] theorem length_whirPt {n : ℕ} (w : Fin n → E) : (whirPt w).length = n := by
  simp [whirPt]

/-- Rotating back. -/
theorem rot_whirPt {n : ℕ} (hn : 6 ≤ n) (w : Fin n → E) :
    (whirPt w).drop laneBits ++ (whirPt w).take laneBits = List.ofFn w := by
  have hl : ((List.ofFn w).drop (n - 6)).length = laneBits := by
    simp only [List.length_drop, List.length_ofFn, laneBits]; omega
  rw [whirPt, List.drop_left' hl, List.take_left' hl, List.take_append_drop]

/-- **Lane line point `j`** of a claim point `w`, in WHIR's order: `α_{<j}`, then `w`'s coordinates from `j`. -/
def linePt {n m nq : ℕ} (c : OpenCoins n m nq) (w : Fin n → E) (j : ℕ) : List E :=
  (List.ofFn c.α).take j ++ (whirPt w).drop j

/-- `w` is one of the opening's claim points: an out-of-domain point or the claim point. -/
def IsClaimPt {n m nq : ℕ} (c : OpenCoins n m nq) (P w : Fin n → E) : Prop := w = P ∨ ∃ k, w = c.z k

/-! ## The stack table's extension -/

theorem toColumn_getD_lt {n : ℕ} (t : Table n) (i : ℕ) (hi : i < 2 ^ n) :
    t.toColumn.values.getD i 0 = t ⟨i, hi⟩ := by
  simp [Table.toColumn, CompPoly.CMlPolynomialEval.mk, Vector.getD, hi]

/-- **The table's polynomial is the stack table's extension** at the point in WHIR's order. -/
theorem eval_eq_multilinearEval_stack {n : ℕ} (hn : 6 ≤ n) (t : Table n) (q : Fin n → E) :
    t.eval q = multilinearEval (stack₀ t) (whirPt q) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = laneBits + d := ⟨n - 6, by simp [laneBits]; omega⟩
  have hd : laneBits + d - laneBits = d := by omega
  rw [stack₀, multilinearEval_eq_sum (laneBits + d) _ _ (length_stackTable _ _) (length_whirPt q)]
  have hrot := sum_rotIndex laneBits d
    (fun x ↦ ofK (t.toColumn.values.getD x 0) * eqEval (boolPoint (d + laneBits) x) (List.ofFn q))
  rw [Nat.add_comm d laneBits] at hrot
  have hsum : ∑ i ∈ range (2 ^ (laneBits + d)), (stackTable (laneBits + d) t.toColumn).getD i 0 *
      eqEval (boolPoint (laneBits + d) i) (whirPt q) =
      ∑ i ∈ range (2 ^ (laneBits + d)), ofK (t.toColumn.values.getD (rotIndex laneBits d i) 0) *
        eqEval (boolPoint (laneBits + d) (rotIndex laneBits d i)) (List.ofFn q) := by
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 2 ^ (laneBits + d) := mem_range.mp hi
    have hb := boolPoint_rotIndex laneBits d i hi'
    rw [Nat.add_comm d laneBits] at hb
    simp only [stackTable, hd]
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range, hb,
      ← rot_whirPt hn q, eqEval_rotate _ _ _ (by rw [length_boolPoint, length_whirPt])]
  rw [hsum, hrot, Table.eval, Finset.sum_range]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [toColumn_getD_lt t x.val x.isLt, eqEval_comm]
  ring

/-! ## The lane rounds -/

/-- The batched basis summed against a table: the claims' sums, batched. -/
theorem sum_dot_map (S : Finset ℕ) (f : ℕ → List E) (v : ℕ → E) :
    ∀ (scales : List E) (claims : List StackClaim),
      ∑ x ∈ S, dot scales (claims.map fun cl ↦ cl.1 (f x)) * v x =
        dot scales (claims.map fun cl ↦ ∑ x ∈ S, cl.1 (f x) * v x)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: scales, cl :: claims => by
    simp only [List.map_cons, dot_cons]
    rw [← sum_dot_map S f v scales claims, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring

theorem dot_map_eq_zero (g : StackClaim → E) :
    ∀ (scales : List E) (claims : List StackClaim), (∀ cl ∈ claims, g cl = 0) →
      dot scales (claims.map g) = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: scales, cl :: claims, h => by
    simp only [List.map_cons, dot_cons]
    rw [h cl (by simp), dot_map_eq_zero g scales claims fun cl' hcl' ↦ h cl' (by simp [hcl'])]
    ring

/-- The opening's stack claims are the equality kernels of its claim points. -/
theorem mem_stackClaims {n m nq : ℕ} {c : OpenCoins n m nq} {P : Fin n → E} {cl : StackClaim}
    (h : cl ∈ stackClaims c P) : ∃ w, IsClaimPt c P w ∧ cl.1 = eqEval (List.ofFn w) := by
  simp only [stackClaims, List.mem_append, List.mem_ofFn, List.mem_singleton] at h
  rcases h with ⟨k, rfl⟩ | rfl
  · exact ⟨c.z k, Or.inr ⟨k, rfl⟩, rfl⟩
  · exact ⟨P, Or.inl rfl, rfl⟩

/-- **Round `i`'s polynomial vanishes** when every claim point's lines vanish (list form). -/
theorem round_dot_eq_zero {n m nq : ℕ} (hn : 6 ≤ n) (c : OpenCoins n m nq) (P : Fin n → E) (Δ : Table n)
    (i : ℕ) (hi : i < 6)
    (hR : ∀ w, IsClaimPt c P w → ∀ j ≤ 6, multilinearEval (stack₀ Δ) (linePt c w j) = 0)
    (hα : ∀ w, IsClaimPt c P w → ∀ b : Fin 6, c.α b ≠ (whirPt w).getD b 0) (X : E) :
    dot (foldPairs X (foldAll (weight₀ c P) (foldsUpTo c i)))
      (foldPairs X (foldAll (stack₀ Δ) (foldsUpTo c i))) = 0 := by
  set a := (List.ofFn c.α).take i with ha
  have hfu : foldsUpTo c i = a := rfl
  have hal : a.length = i := by simp [ha]; omega
  set r := a ++ [X] with hr
  have hrl : r.length = i + 1 := by simp [hr, hal]
  rw [hfu, ← foldAll_concat, ← foldAll_concat, ← hr]
  set M := n - (i + 1)
  have hW : (weight₀ c P).length = 2 ^ (r.length + M) := by
    rw [weight₀, basisTable, length_tableOf, hrl]; congr 1; omega
  have hg : (stack₀ Δ).length = 2 ^ (r.length + M) := by
    rw [stack₀, length_stackTable, hrl]; congr 1; omega
  rw [dot_eq_sum _ _ (by rw [length_foldAll r _ M hW, length_foldAll r _ M hg]),
    length_foldAll r _ M hW]
  have hml : ∀ cl ∈ stackClaims c P, IsMultilinearFn n cl.1 := fun cl hcl ↦ by
    obtain ⟨w, -, hw⟩ := mem_stackClaims hcl
    rw [hw]
    simpa using isMultilinearFn_eqEval (List.ofFn w)
  have hterm : ∀ x ∈ range (2 ^ M),
      (foldAll (weight₀ c P) r).getD x 0 * (foldAll (stack₀ Δ) r).getD x 0 =
        dot (powers c.lam (m + 1)) ((stackClaims c P).map fun cl ↦
          cl.1 ((r ++ boolPoint M x).drop laneBits ++ (r ++ boolPoint M x).take laneBits)) *
          (foldAll (stack₀ Δ) r).getD x 0 := fun x hx ↦ by
    rw [getD_foldAll_eq _ r M x hW (mem_range.mp hx), weight₀,
      multilinearEval_basisTable (by simpa [laneBits] using hn) _ _ hml _
        (by simp [hrl, length_boolPoint]; omega)]
    rfl
  rw [sum_congr rfl hterm, sum_dot_map]
  refine dot_map_eq_zero _ _ _ fun cl hcl ↦ ?_
  obtain ⟨w, hw, hcl1⟩ := mem_stackClaims hcl
  simp only [hcl1]
  have hwl : (whirPt w).length = n := length_whirPt w
  -- the claim's kernel splits at the folded coordinates
  have hsplit : ∀ x ∈ range (2 ^ M),
      eqEval (List.ofFn w) ((r ++ boolPoint M x).drop laneBits ++ (r ++ boolPoint M x).take laneBits) *
        (foldAll (stack₀ Δ) r).getD x 0 =
      eqEval ((whirPt w).take (i + 1)) r *
        (eqEval ((whirPt w).drop (i + 1)) (boolPoint M x) * (foldAll (stack₀ Δ) r).getD x 0) := fun x _ ↦ by
    rw [← rot_whirPt hn w, eqEval_rotate _ _ _ (by simp [hrl, length_boolPoint]; omega),
      ← List.take_append_drop (i + 1) (whirPt w),
      eqEval_append _ _ _ _ (by simp [hrl]; omega), List.take_append_drop]
    ring
  rw [sum_congr rfl hsplit, ← mul_sum,
    sum_eq_multilinearEval _ _ M (length_foldAll r _ M hg) (by simp; omega), ← me_append]
  -- the extension on the lane line vanishes
  have hline : multilinearEval (stack₀ Δ) (r ++ (whirPt w).drop (i + 1)) = 0 := by
    rw [hr, List.append_assoc, List.singleton_append, me_append]
    have hi6 : i < (whirPt w).length := by omega
    refine me_cons_eq_zero _ _ (x₁ := (whirPt w)[i]) (x₂ := c.α ⟨i, hi⟩) ?_ ?_ ?_ X
    · intro h
      refine hα w hw ⟨i, hi⟩ ?_
      show c.α ⟨i, hi⟩ = (whirPt w).getD i 0
      rw [List.getD_eq_getElem _ _ hi6, h]
    · rw [← me_append, List.cons_getElem_drop_succ]
      exact hR w hw i hi.le
    · rw [← me_append]
      have := hR w hw (i + 1) hi
      rw [linePt, List.take_add_one, List.getElem?_ofFn] at this
      simpa [ha, List.append_assoc, hi] using this
  rw [hline, mul_zero]

/-- **The lane rounds vanish** (list form): every claim point's line points are zeros of the table. -/
theorem roundAt_eq_zero_of_lines {n m nq : ℕ} (hn : 6 ≤ n) (c : OpenCoins n m nq) (P : Fin n → E)
    (Δ : Table n)
    (hR : ∀ w, IsClaimPt c P w → ∀ j ≤ 6, multilinearEval (stack₀ Δ) (linePt c w j) = 0)
    (hα : ∀ w, IsClaimPt c P w → ∀ b : Fin 6, c.α b ≠ (whirPt w).getD b 0) (i : Fin 6) :
    roundAt c P Δ i = (0, 0) := by
  have hil : (foldsUpTo c i).length = i := by simp [foldsUpTo]
  have hW : (weight₀ c P).length = 2 ^ ((foldsUpTo c i).length + (n - i)) := by
    rw [weight₀, basisTable, length_tableOf, hil]; congr 1; omega
  have hg : (stack₀ Δ).length = 2 ^ ((foldsUpTo c i).length + (n - i)) := by
    rw [stack₀, length_stackTable, hil]; congr 1; omega
  have hl := length_foldAll _ _ _ hW
  have hl' := length_foldAll _ _ _ hg
  obtain ⟨h0, h2⟩ := roundC_eq_zero_of_dot _ _ (by rw [hl, hl'])
    (by rw [hl]; exact (Nat.even_pow.mpr ⟨even_two, by omega⟩))
    (round_dot_eq_zero hn c P Δ i i.isLt hR hα)
  simp only [roundAt, h0, h2]

/-! ## The view -/

/-- The sixth line point from `f₁ = 0`. -/
theorem line6_of_f₁ {n m nq : ℕ} (hn : 6 ≤ n) (c : OpenCoins n m nq) (P : Fin n → E) (Δ : Table n)
    (hf : (view c P Δ).f₁ = 0) (w : Fin n → E) :
    multilinearEval (stack₀ Δ) (linePt c w 6) = 0 := by
  have hα : (List.ofFn c.α).length = 6 := by simp
  have hg : (stack₀ Δ).length = 2 ^ ((List.ofFn c.α).length + (n - 6)) := by
    rw [stack₀, length_stackTable, hα]; congr 1; omega
  rw [linePt, List.take_of_length_le hα.le, me_append,
    multilinearEval_eq_sum (n - 6) _ _ (length_foldAll _ _ _ hg) (by simp)]
  refine sum_eq_zero fun x hx ↦ ?_
  have := congrFun hf ⟨x, mem_range.mp hx⟩
  simp only [view, fold₁] at this
  rw [this]
  exact zero_mul _


/-! ## The line points as table points -/

/-- **Lane line point `j`** of the claim point `w` as a table point (`R w j`): the lane coordinates `d + b`
(`d = n − 6`) at `α b` for `b < j`, every other coordinate `w`'s. -/
def linePoint {n m nq : ℕ} (c : OpenCoins n m nq) (w : Fin n → E) (j : ℕ) : Fin n → E := fun k ↦
  if h : n - 6 ≤ k.val ∧ k.val - (n - 6) < j then c.α ⟨k.val - (n - 6), by have := k.isLt; omega⟩
  else w k

theorem whirPt_getD {n : ℕ} (hn : 6 ≤ n) (w : Fin n → E) (b : Fin 6) :
    (whirPt w).getD b 0 = w ⟨n - 6 + b, by omega⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [whirPt, List.getElem_append, List.length_drop, List.length_ofFn, List.getElem_drop,
    List.getElem_ofFn]
  split_ifs with h
  · rfl
  · omega

/-- The table point `R w j` in WHIR's order is `linePt c w j`. -/
theorem whirPt_linePoint {n m nq : ℕ} (hn : 6 ≤ n) (c : OpenCoins n m nq) (w : Fin n → E) {j : ℕ}
    (hj : j ≤ 6) : whirPt (linePoint c w j) = linePt c w j := by
  apply List.ext_getElem
  · simp [linePt]; omega
  · intro e h₁ h₂
    simp only [whirPt, linePt, List.getElem_append, List.length_drop, List.length_take, List.length_ofFn,
      List.getElem_drop, List.getElem_take, List.getElem_ofFn, linePoint]
    have hl := h₁
    simp only [length_whirPt] at hl
    split_ifs <;> first
      | rfl
      | omega
      | exact congrArg c.α (Fin.ext (by first | omega | (dsimp only <;> omega)))
      | exact congrArg w (Fin.ext (by first | omega | (dsimp only; omega)))

/-- **`vanish_of_lines`, list form.** -/
theorem vanish_of_lines_list {n m nq : ℕ} (hn : 6 ≤ n) (c : OpenCoins n m nq) (P : Fin n → E) (Δ : Table n)
    (hR : ∀ w, IsClaimPt c P w → ∀ j < 6, multilinearEval (stack₀ Δ) (linePt c w j) = 0)
    (hf : (view c P Δ).f₁ = 0)
    (hα : ∀ w, IsClaimPt c P w → ∀ b : Fin 6, c.α b ≠ (whirPt w).getD b 0) :
    (∀ i, (view c P Δ).rounds i = (0, 0)) ∧ (∀ k, (view c P Δ).answers k = 0) ∧ (view c P Δ).value = 0 := by
  have hR' : ∀ w, IsClaimPt c P w → ∀ j ≤ 6, multilinearEval (stack₀ Δ) (linePt c w j) = 0 :=
    fun w hw j hj ↦ by
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact hR w hw j hj
      · exact line6_of_f₁ hn c P Δ hf w
  have h0 : ∀ w, IsClaimPt c P w → Δ.eval w = 0 := fun w hw ↦ by
    rw [eval_eq_multilinearEval_stack hn]
    simpa [linePt] using hR w hw 0 (by norm_num)
  refine ⟨fun i ↦ roundAt_eq_zero_of_lines hn c P Δ hR' hα i, fun k ↦ h0 _ (Or.inr ⟨k, rfl⟩),
    h0 _ (Or.inl rfl)⟩

/-- **`vanish_of_lines`** (`ZK_PLAIN_WHIR.md` §3, "A sufficient form of (sum)"): if the table `Δ` vanishes at
every claim point's lane line points `R w 0 … R w 5` (`R w 0 = w`: the answers and the value), `f₁` is zero (it
gives `R w 6`), and every lane challenge differs from the claim points' lane coordinate (`α b ≠ w (d + b)`), then
the six lane rounds, the answers and the value of the view are zero. -/
theorem vanish_of_lines {n m nq : ℕ} (hn : 6 ≤ n) (c : OpenCoins n m nq) (P : Fin n → E) (Δ : Table n)
    (hR : ∀ w, IsClaimPt c P w → ∀ j < 6, Δ.eval (linePoint c w j) = 0)
    (hf : (view c P Δ).f₁ = 0)
    (hα : ∀ w, IsClaimPt c P w → ∀ b : Fin 6, c.α b ≠ w ⟨n - 6 + b, by omega⟩) :
    (∀ i, (view c P Δ).rounds i = (0, 0)) ∧ (∀ k, (view c P Δ).answers k = 0) ∧ (view c P Δ).value = 0 :=
  vanish_of_lines_list hn c P Δ
    (fun w hw j hj ↦ by
      rw [← whirPt_linePoint hn c w hj.le, ← eval_eq_multilinearEval_stack hn]
      exact hR w hw j hj)
    hf (fun w hw b ↦ by rw [whirPt_getD hn]; exact hα w hw b)

/-- `vanish_of_lines` with the rounds and the answers as the view module's zeros. -/
theorem vanish_of_lines' {n m nq : ℕ} (hn : 6 ≤ n) (c : OpenCoins n m nq) (P : Fin n → E) (Δ : Table n)
    (hR : ∀ w, IsClaimPt c P w → ∀ j < 6, Δ.eval (linePoint c w j) = 0)
    (hf : (view c P Δ).f₁ = 0)
    (hα : ∀ w, IsClaimPt c P w → ∀ b : Fin 6, c.α b ≠ w ⟨n - 6 + b, by omega⟩) :
    (view c P Δ).rounds = 0 ∧ (view c P Δ).answers = 0 ∧ (view c P Δ).value = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := vanish_of_lines hn c P Δ hR hf hα
  exact ⟨funext h₁, funext h₂, h₃⟩

end

end V5zCore.PlainView
