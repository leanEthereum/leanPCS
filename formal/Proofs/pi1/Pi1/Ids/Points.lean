-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniSound/UniSound/Ids/Cantor.lean and `Leaf.lean` (`cantorE`, `pointE_eq_omega`, `iterate_pointE`,
-- `eval_digitP_pointE`, `pointE_zero`, `colPoly_eval_pointE`, `colPoly_eval_congr`, `digitP_eval_sq`,
-- `digitP_eval_add_one`, `digitP_eval_one`), on `Spec.Pi1`'s basis (`crates/leanvm/univariate/src/domain.rs`) through
-- `Membership.Claims.Ntt`'s Cantor facts.
module

public import Pi1.Ids.ZbNe
public import Pi1.Stack.Basis
public import Base.Heap.Cantor

@[expose] public section

/-!
# The verifier's points, digits and columns on the Cantor subspaces

The verifier's basis `β_0 … β_31` (`Spec.Pi1.beta`) is a Cantor basis (`β_0 = 1`, `s(β_{k+1}) = β_k`), so:

* `cantorN n`: its first `n ≤ 32` vectors in `E` (`QuotientSecurity.CantorBasis`); `pointE_eq_omega`: the verifier's
  `pointE i` is `Heap.omega` of it for `i < 2^n`;
* `eval_digitP_pointE`: `w_l(ω_i) = ω_{i >> l}`; `pointE_zero`, `pointE_one`, `pointE_xor`;
* **`colPoly_eval_pointE`**: a one-limb column's polynomial at the digits of `ω_x` is `ofK` of its basis-`B` value
  (`Pi1.Stack.basisValue`, what `kvColumn` reads) at `x`.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Finset Polynomial

theorem ofK_zero' : ofK (0 : K) = 0 := map_zero (algebraMap K E)

theorem ofK_sum' {ι : Type} (s : Finset ι) (f : ι → K) : ofK (∑ i ∈ s, f i) = ∑ i ∈ s, ofK (f i) :=
  map_sum (algebraMap K E) f s

theorem ofK_prod' {ι : Type} (s : Finset ι) (f : ι → K) : ofK (∏ i ∈ s, f i) = ∏ i ∈ s, ofK (f i) :=
  map_prod (algebraMap K E) f s

theorem ofK_sq (a : K) : QuotientSecurity.sq (ofK a) = ofK (QuotientSecurity.sq a) := by
  simp only [QuotientSecurity.sq, ofK_add, ofK_mul]

/-! ## The basis -/

theorem cantor32 : Membership.Claims.Ntt.CantorUpTo 32 :=
  Membership.Claims.Ntt.cantorUpTo (by unfold Spec.Membership.basisSize; omega)

theorem beta_zero : Spec.Pi1.beta.getD 0 0 = 1 := by
  have e : Spec.Pi1.beta.getD 0 0 = Spec.Membership.betaAt 0 := Pi1.Stack.beta_agree ⟨0, by norm_num⟩
  rw [e]
  exact cantor32.1

theorem beta_succ (k : ℕ) (hk : k + 1 < 32) :
    QuotientSecurity.sq (Spec.Pi1.beta.getD (k + 1) 0) = Spec.Pi1.beta.getD k 0 := by
  have e1 : Spec.Pi1.beta.getD (k + 1) 0 = Spec.Membership.betaAt (k + 1) := Pi1.Stack.beta_agree ⟨k + 1, hk⟩
  have e2 : Spec.Pi1.beta.getD k 0 = Spec.Membership.betaAt k := Pi1.Stack.beta_agree ⟨k, by omega⟩
  rw [e1, e2]
  exact cantor32.2 k hk

/-- **The verifier's Cantor basis in `E`**, its first `n ≤ 32` vectors. -/
def cantorN (n : ℕ) (hn : n ≤ 32) : QuotientSecurity.CantorBasis E n where
  β k := ofK (Spec.Pi1.beta.getD k 0)
  zero := by rw [beta_zero]; exact ofK_one
  succ k hk := by rw [ofK_sq, beta_succ k (by omega)]

theorem foldl_ite_add {M : Type} [AddCommMonoid M] (f : ℕ → M) (p : ℕ → Bool) : ∀ n : ℕ,
    (List.range n).foldl (fun acc k ↦ if p k then acc + f k else acc) 0 =
      ∑ k ∈ range n, if p k then f k else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_ite_add f p n, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> simp

theorem point_eq_sum (i : ℕ) :
    Spec.Pi1.point i = ∑ k ∈ range 32, if i.testBit k then Spec.Pi1.beta.getD k 0 else 0 :=
  foldl_ite_add (fun k ↦ Spec.Pi1.beta.getD k 0) (fun k ↦ i.testBit k) 32

/-- **The verifier's points are the Cantor basis's**: `pointE i = ω_i` for `i < 2^n`. -/
theorem pointE_eq_omega {n : ℕ} (hn : n ≤ 32) {i : ℕ} (hi : i < 2 ^ n) :
    pointE i = Heap.omega (cantorN n hn) i := by
  unfold pointE Heap.omega
  rw [point_eq_sum, ofK_sum', show range 32 = range (n + (32 - n)) by congr 1; omega, Finset.sum_range_add]
  have hz : ∑ k ∈ range (32 - n), ofK (if i.testBit (n + k) then Spec.Pi1.beta.getD (n + k) 0 else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp [cantorN]

theorem shiftRight_lt_of {a l m : ℕ} (ha : a < 2 ^ m) : a >>> l < 2 ^ m :=
  lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) ha

theorem pointE_zero : pointE 0 = 0 := by
  rw [pointE_eq_omega (n := 32) le_rfl (by norm_num), Heap.omega_zero]

theorem pointE_one : pointE 1 = 1 := by
  rw [pointE_eq_omega (n := 32) le_rfl (by norm_num), Heap.omega_one _ (by norm_num)]

theorem pointE_xor {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : pointE (a ^^^ b) = pointE a + pointE b := by
  rw [pointE_eq_omega le_rfl (Nat.xor_lt_two_pow ha hb), pointE_eq_omega le_rfl ha, pointE_eq_omega le_rfl hb,
    Heap.omega_xor]

theorem sqE_eq_sq : sqE = (QuotientSecurity.sq : E → E) := rfl

/-- **The digits at the points**: `w_l(ω_i) = ω_{i >> l}`, `i < 2^32`. -/
theorem eval_digitP_pointE (l : ℕ) {i : ℕ} (hi : i < 2 ^ 32) : (digitP l).eval (pointE i) = pointE (i >>> l) := by
  rw [eval_digitP, sqE_eq_sq, pointE_eq_omega le_rfl hi, Heap.sq_iterate_omega _ l hi,
    ← pointE_eq_omega le_rfl (shiftRight_lt_of hi)]

/-- `w_l` at `ω_i`, `i < 2^l`, vanishes. -/
theorem eval_digitP_pointE_low {l i : ℕ} (hl : l ≤ 32) (hi : i < 2 ^ l) : (digitP l).eval (pointE i) = 0 := by
  rw [eval_digitP_pointE l (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) hl)), Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt hi, pointE_zero]

/-! ## Moved points -/

theorem getD_map_range (f : ℕ → E) {n l : ℕ} (hl : l < n) : ((List.range n).map f).getD l 0 = f l := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

/-- **A column's claim depends only on its point's values.** -/
theorem colPoly_eval_congr (L : StackLayout) (C : Stk) (col : Column) (P P' : ℕ → Polynomial E) (x y : E)
    (h : ∀ l, (P l).eval x = (P' l).eval y) : (colPoly L C col P).eval x = (colPoly L C col P').eval y := by
  unfold colPoly
  rw [eval_listSum, eval_listSum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun b _ ↦ ?_)
  simp only [Function.comp_apply, Polynomial.eval_mul, eval_C]
  refine congrArg (limbScale b.1 * ·) ?_
  rw [eval_mlP _ _ _ x ((List.range b.2.1).map fun l ↦ (P l).eval x)
      (fun l hl ↦ (getD_map_range (fun l ↦ (P l).eval x) hl).symm),
    eval_mlP _ _ _ y ((List.range b.2.1).map fun l ↦ (P l).eval x)
      (fun l hl ↦ by rw [getD_map_range (fun l ↦ (P l).eval x) hl, h l])]

theorem sq_iterate_one (l : ℕ) : QuotientSecurity.sq^[l] (1 : E) = if l = 0 then 1 else 0 := by
  rcases l with _ | l
  · rfl
  · rw [Function.iterate_succ_apply, Heap.sq_one', QuotientSecurity.sq_iterate_zero]
    simp

theorem digitP_eval_sq (l : ℕ) (x : E) : (digitP l).eval (QuotientSecurity.sq x) = (digitP (l + 1)).eval x := by
  rw [eval_digitP, eval_digitP, Function.iterate_succ_apply]
  rfl

theorem sq_iterate_add (l : ℕ) (x y : E) :
    QuotientSecurity.sq^[l] (x + y) = QuotientSecurity.sq^[l] x + QuotientSecurity.sq^[l] y := by
  induction l generalizing x y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      QuotientSecurity.sq_add, ih]

theorem digitP_eval_add_one (l : ℕ) (x : E) :
    (digitP l).eval (x + 1) = (if l = 0 then digitP 0 + 1 else digitP l).eval x := by
  rw [eval_digitP, sqE_eq_sq, sq_iterate_add, sq_iterate_one]
  split_ifs with hl
  · subst hl; simp [digitP]
  · rw [add_zero, eval_digitP]; rfl

theorem digitP_eval_one (l : ℕ) : (digitP l).eval (1 : E) = (if l = 0 then (1 : Polynomial E) else 0).eval 0 := by
  rw [eval_digitP, sqE_eq_sq, sq_iterate_one]
  split_ifs <;> simp

/-! ## Columns at the points -/

/-- `eq(pt, i)` in `K`: `Π_l (pt_l if i_l else 1 + pt_l)`. -/
def cubeEqK (pt : List K) (n i : ℕ) : K :=
  ∏ l ∈ range n, if i.testBit l then pt.getD l 0 else 1 + pt.getD l 0

theorem sum_range_two_mul_K (m : ℕ) (f : ℕ → K) :
    ∑ i ∈ range (2 * m), f i = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

theorem testBit_two_mul_add (i b k : ℕ) (hb : b < 2) : (2 * i + b).testBit (k + 1) = i.testBit k := by
  rw [Nat.testBit_succ]
  congr 1
  omega

theorem testBit_two_mul_add_zero (i b : ℕ) (hb : b < 2) : (2 * i + b).testBit 0 = decide (b = 1) := by
  rw [Nat.testBit_zero]
  rcases b with _ | _ | b
  · simp [Nat.mul_mod_right]
  · simp [Nat.add_mod]
  · omega

theorem cubeEqK_cons (r : K) (pt : List K) (n i b : ℕ) (hb : b < 2) :
    cubeEqK (r :: pt) (n + 1) (2 * i + b) = (if b = 1 then r else 1 + r) * cubeEqK pt n i := by
  unfold cubeEqK
  rw [Finset.prod_range_succ']
  have h1 : ∀ k ∈ range n, (if (2 * i + b).testBit (k + 1) then (r :: pt).getD (k + 1) 0
      else 1 + (r :: pt).getD (k + 1) 0) = if i.testBit k then pt.getD k 0 else 1 + pt.getD k 0 :=
    fun k _ ↦ by simp only [List.getD_cons_succ, testBit_two_mul_add i b k hb]
  have h0 : (if (2 * i + b).testBit 0 then (r :: pt).getD 0 0 else 1 + (r :: pt).getD 0 0) =
      if b = 1 then r else 1 + r := by
    simp only [List.getD_cons_zero, testBit_two_mul_add_zero i b hb, decide_eq_true_eq]
  rw [Finset.prod_congr rfl h1, h0]
  ring

/-- **`mleK` is the claim's sum**: on a table of `2^|pt|` entries, `Σ_i eq(pt, i) table_i`. -/
theorem mleK_eq_sum : ∀ (pt : List K) (table : Array K), table.size = 2 ^ pt.length →
    Pi1.Stack.mleK table pt = ∑ i ∈ range (2 ^ pt.length), cubeEqK pt pt.length i * table.getD i 0
  | [], table, hs => by
    simp [Pi1.Stack.mleK, cubeEqK]
  | r :: pt, table, hs => by
    have hm : Pi1.Stack.mleK table (r :: pt) = Pi1.Stack.mleK (Array.ofFn (n := table.size / 2) fun i ↦
        table.getD (2 * i.val) 0 + r * (table.getD (2 * i.val) 0 + table.getD (2 * i.val + 1) 0)) pt := rfl
    have hs' : (Array.ofFn (n := table.size / 2) fun i ↦
        table.getD (2 * i.val) 0 + r * (table.getD (2 * i.val) 0 + table.getD (2 * i.val + 1) 0)).size =
          2 ^ pt.length := by
      rw [Array.size_ofFn, hs, List.length_cons, pow_succ]; omega
    rw [hm, mleK_eq_sum pt _ hs', List.length_cons, pow_succ, mul_comm (2 ^ pt.length) 2, sum_range_two_mul_K]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hlt : i < table.size / 2 := by rw [hs, List.length_cons, pow_succ]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [hlt, dite_true, Option.getD_some]
    rw [show 2 * i = 2 * i + 0 by rfl, cubeEqK_cons r pt pt.length i 0 (by norm_num),
      cubeEqK_cons r pt pt.length i 1 (by norm_num)]
    simp only [ite_true, show (0 : ℕ) ≠ 1 by norm_num, ite_false, add_zero]
    ring

theorem one_add_ite (a : E) (b : Bool) : 1 + a + (if b then 1 else 0) = if b then a else 1 + a := by
  cases b
  · simp
  · simp only [ite_true]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]

theorem ofK_cubeEqK (pt : List K) (n i : ℕ) : ofK (cubeEqK pt n i) = cubeEq (pt.map ofK) n i := by
  unfold cubeEqK cubeEq
  rw [ofK_prod']
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [one_add_ite]
  have : (pt.map ofK).getD l 0 = ofK (pt.getD l 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases pt[l]? <;> simp
  rw [this]
  split_ifs <;> simp [ofK_add]

/-- **A one-limb column's polynomial at `ω_x`** is `ofK` of its basis-`B` value there, the block inside the stack. -/
theorem colPoly_eval_pointE (L : StackLayout) (C : Stk) (col : Column) (v off x : ℕ)
    (hl : L.limbs col = [(0, v, off)]) (hin : off + 2 ^ v ≤ 2 ^ L.vars) (hv : v ≤ 32) (hx : x < 2 ^ v) :
    (colPoly L C col digitP).eval (pointE x) =
      ofK (Pi1.Stack.basisValue (Array.ofFn (n := 2 ^ v) fun i ↦ C (off + i.val)) v x) := by
  have hx32 : x < 2 ^ 32 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hv)
  unfold colPoly
  rw [hl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [limbScale, ite_true, map_one, one_mul]
  rw [eval_mlP _ v digitP (pointE x) (((List.range v).map fun l ↦ Spec.Pi1.point (x >>> l)).map ofK) (fun l hl ↦ by
    rw [eval_digitP_pointE l hx32, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hl]
    rfl)]
  unfold Pi1.Stack.basisValue
  rw [mleK_eq_sum _ _ (by simp), ofK_sum']
  simp only [List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [ofK_mul, ofK_cubeEqK]
  congr 1
  unfold stE
  simp only [show off + i < 2 ^ L.vars by omega, ↓reduceIte]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hi]

end Pi1.Ids

end

/-- info: 'Pi1.Ids.colPoly_eval_pointE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.colPoly_eval_pointE

/-- info: 'Pi1.Ids.eval_digitP_pointE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.eval_digitP_pointE
