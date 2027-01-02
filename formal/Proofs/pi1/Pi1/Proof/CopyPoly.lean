module

public import Pi1.Proof.Parts.Front
public import Pi1.Proof.Stack
public import Pi1.Proof.Subspace
public import Pi1.Proof.Tags

/-!
# Columns on the subspaces `V_v`

A column read at the digits `w_0(z), …, w_(v−1)(z)` is a polynomial in `z` of degree below `2^v` (`polyLt_rowValue`),
and `w_v` vanishes exactly on the tags of `V_v` (`digitAt_eq_zero_iff`). So `Pi1.Proof.sum_div_add_eq` gives a
column's pulls at `z` (`sum_div_tag`), and the sum of a column over `V_v` is the sum of its words (`sum_limbs_tag`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Polynomial
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## Digits and tags -/

theorem digitAt_eq_eval (z : E) (j : ℕ) : digitAt z j = (Pi1.Ids.digitP j).eval z := by
  rw [Pi1.Ids.eval_digitP]
  induction j with
  | zero => rfl
  | succ j ih => rw [digitAt, ih, Function.iterate_succ_apply', QuotientSecurity.sq, pow_two]

/-- `w_j(ω_i) = ω_(i >> j)`. -/
theorem digitAt_tag {i : ℕ} (hi : i < 2 ^ 36) (j : ℕ) : digitAt (ofK (tag i)) j = ofK (tag (i >>> j)) := by
  rw [digitAt_eq_eval, Pi1.Ids.eval_digitP, ofK_tag, ofK_tag]
  exact Base.Heap.sq_iterate_omega _ j hi

theorem ofK_tag_one : ofK (tag 1) = 1 := by
  rw [ofK_tag, Base.Heap.omega_one _ (by unfold Spec.Pi2.extBasis; omega)]

/-- The tags are distinct below `2^36`. -/
theorem ofK_tag_inj {a b : ℕ} (ha : a < 2 ^ 36) (hb : b < 2 ^ 36) (h : ofK (tag a) = ofK (tag b)) : a = b := by
  rw [ofK_tag, ofK_tag] at h
  exact Base.Heap.omega_injOn _ ha hb h

/-- `ω_(o + i) = ω_o + ω_i` at an offset `o` aligned to `2^v > i`. -/
theorem ofK_tag_add {o i v : ℕ} (ho : 2 ^ v ∣ o) (hi : i < 2 ^ v) :
    ofK (tag (o + i)) = ofK (tag o) + ofK (tag i) := by
  rw [ofK_tag, ofK_tag, ofK_tag, Base.Heap.add_eq_xor_of_dvd ho hi, Base.Heap.omega_xor]

/-- **`w_v` vanishes exactly on `V_v`.** -/
theorem digitAt_eq_zero_iff {v : ℕ} (hv : v ≤ 36) (z : E) : digitAt z v = 0 ↔ ∃ i < 2 ^ v, z = ofK (tag i) := by
  rw [digitAt_eq_eval, ← prod_tag_eq_digitP v hv, eval_prod, prod_eq_zero_iff]
  simp only [mem_range, eval_add, eval_X, eval_C, CharTwo.add_eq_zero]

/-- The digits of `ω_(2^m + y)` are those of `ω_y + ω_(2^m)` below `m`, then `1`. -/
theorem digits_tag_high {m y : ℕ} (hm : m < 36) (hy : y < 2 ^ m) :
    (List.range (m + 1)).map (digitAt (ofK (tag (2 ^ m + y)))) =
      (List.range m).map (digitAt (ofK (tag y) + ofK (tag (2 ^ m)))) ++ [1] := by
  have hlt : 2 ^ m + y < 2 ^ 36 := by
    have := Nat.pow_le_pow_right two_pos (show m + 1 ≤ 36 by omega); rw [pow_succ] at this; omega
  rw [List.range_succ, List.map_append, List.map_singleton, digitAt_tag hlt, Nat.shiftRight_eq_div_pow,
    Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt hy, ofK_tag_one, ofK_tag_add (dvd_refl _) hy, add_comm]

/-- The digits of `ω_x`, `x < 2^m`, are its digits below `m`, then `0`. -/
theorem digits_tag_low {m x : ℕ} (hm : m < 36) (hx : x < 2 ^ m) :
    (List.range (m + 1)).map (digitAt (ofK (tag x))) = (List.range m).map (digitAt (ofK (tag x))) ++ [0] := by
  rw [List.range_succ, List.map_append, List.map_singleton, (digitAt_eq_zero_iff hm.le _).mpr ⟨x, hx, rfl⟩]

/-! ## Polynomials of bounded degree -/

/-- `g` is a polynomial of degree below `n`. -/
def PolyLt (n : ℕ) (g : E → E) : Prop := ∃ f : E[X], f.natDegree < n ∧ ∀ z, f.eval z = g z

theorem PolyLt.add {n : ℕ} {f g : E → E} (hf : PolyLt n f) (hg : PolyLt n g) : PolyLt n fun z ↦ f z + g z := by
  obtain ⟨p, hp, hpf⟩ := hf
  obtain ⟨q, hq, hqg⟩ := hg
  exact ⟨p + q, (natDegree_add_le _ _).trans_lt (max_lt hp hq), fun z ↦ by rw [eval_add, hpf, hqg]⟩

theorem PolyLt.const_mul {n : ℕ} {f : E → E} (a : E) (hf : PolyLt n f) : PolyLt n fun z ↦ a * f z := by
  obtain ⟨p, hp, hpf⟩ := hf
  exact ⟨C a * p, (natDegree_C_mul_le _ _).trans_lt hp, fun z ↦ by rw [eval_mul, eval_C, hpf]⟩

theorem PolyLt.const {n : ℕ} (hn : 0 < n) (a : E) : PolyLt n fun _ ↦ a :=
  ⟨C a, by rwa [natDegree_C], fun _ ↦ eval_C⟩

theorem PolyLt.list_sum {ι : Type} {n : ℕ} (hn : 0 < n) (g : ι → E → E) :
    ∀ l : List ι, (∀ a ∈ l, PolyLt n (g a)) → PolyLt n fun z ↦ (l.map fun a ↦ g a z).sum
  | [], _ => by simpa only [List.map_nil, List.sum_nil] using PolyLt.const hn 0
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (list_sum hn g l fun b hb ↦ h b (List.mem_cons_of_mem a hb))

/-- A table read at the digits of `z` is `mlP` at `z`. -/
theorem eval_mlP_digitP (w : ℕ → E) (v : ℕ) (z : E) :
    (Pi1.Ids.mlP w v Pi1.Ids.digitP).eval z = rowValue w ((List.range v).map (digitAt z)) := by
  have h := cubeEq_eq_eqAt ((List.range v).map (digitAt z))
  rw [List.length_map, List.length_range] at h
  rw [Pi1.Ids.eval_mlP _ _ _ z ((List.range v).map (digitAt z))
    fun l hl ↦ by rw [Base.getD_map_range _ _ hl, digitAt_eq_eval], rowValue, List.length_map, List.length_range]
  exact sum_congr rfl fun x _ ↦ by rw [h]

theorem natDegree_mlP_digitP_lt (w : ℕ → E) (v : ℕ) : (Pi1.Ids.mlP w v Pi1.Ids.digitP).natDegree < 2 ^ v :=
  (Pi1.Ids.natDegree_mlP_le _ _ _).trans_lt
    ((sum_le_sum fun l _ ↦ Pi1.Ids.natDegree_digitP l).trans_lt (Pi1.Ids.sum_two_pow_lt v))

/-- **A table read at the digits below `v`** is a polynomial of degree below `2^v`. -/
theorem polyLt_rowValue (w : ℕ → E) (v : ℕ) : PolyLt (2 ^ v) fun z ↦ rowValue w ((List.range v).map (digitAt z)) :=
  ⟨_, natDegree_mlP_digitP_lt w v, eval_mlP_digitP w v⟩

/-- A last coordinate `0` reads the first half of a table. -/
theorem rowValue_append_zero (w : ℕ → E) (p : List E) : rowValue w (p ++ [0]) = rowValue w p := by
  have h0 : eqAt [0] 0 = 1 := by simp [eqAt_eq_prod]
  have h1 : eqAt [0] 1 = 0 := by simp [eqAt_eq_prod]
  rw [rowValue, rowValue, List.length_append, List.length_singleton, pow_succ, sum_range_mul, sum_range_succ,
    sum_range_one]
  refine Eq.trans (congrArg₂ (· + ·) (sum_congr rfl fun r hr ↦ ?_) (sum_eq_zero fun r hr ↦ ?_)) (add_zero _)
  · rw [eqAt_append p [0] (mem_range.mp hr), h0, mul_one, mul_zero, add_zero]
  · rw [eqAt_append p [0] (mem_range.mp hr), h1, mul_zero, zero_mul]

/-! ## Sums over `V_v` -/

theorem injOn_tag {v : ℕ} (hv : v ≤ 36) : Set.InjOn (fun i ↦ ofK (tag i)) (range (2 ^ v)) := fun _ ha _ hb h ↦
  ofK_tag_inj ((mem_range.mp ha).trans_le (Nat.pow_le_pow_right two_pos hv))
    ((mem_range.mp hb).trans_le (Nat.pow_le_pow_right two_pos hv)) h

theorem prod_image_tag {v : ℕ} (hv : v ≤ 36) :
    ∏ y ∈ (range (2 ^ v)).image (fun i ↦ ofK (tag i)), (X + C y) = Pi1.Ids.digitP v := by
  rw [prod_image (injOn_tag hv), prod_tag_eq_digitP v hv]

theorem derivative_image_tag {v : ℕ} (hv : v ≤ 36) : ∀ x ∈ (range (2 ^ v)).image (fun i ↦ ofK (tag i)),
    (derivative (∏ y ∈ (range (2 ^ v)).image (fun i ↦ ofK (tag i)), (X + C y))).eval x = 1 := fun _ _ ↦ by
  rw [prod_image_tag hv, Pi1.Ids.derivative_digitP, eval_one]

theorem card_image_tag {v : ℕ} (hv : v ≤ 36) : ((range (2 ^ v)).image fun i ↦ ofK (tag i)).card = 2 ^ v := by
  rw [card_image_of_injOn (injOn_tag hv), card_range]

/-- The pulls' sum on `V_v` is `Σ_(i<2^v) g(ω_i) / (z + ω_i) = g(z) / w_v(z)` for `z ∉ V_v`. -/
theorem sum_div_tag {v : ℕ} (hv : v ≤ 36) {g : E → E} (hg : PolyLt (2 ^ v) g) {z : E} (hz : digitAt z v ≠ 0) :
    ∑ i ∈ range (2 ^ v), g (ofK (tag i)) / (z + ofK (tag i)) = g z / digitAt z v := by
  obtain ⟨f, hf, hfg⟩ := hg
  have hzV : z ∉ (range (2 ^ v)).image fun i ↦ ofK (tag i) := fun h ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hz ((digitAt_eq_zero_iff hv _).mpr ⟨i, mem_range.mp hi, rfl⟩)
  have h := sum_div_add_eq _ f (by rwa [card_image_tag hv]) (derivative_image_tag hv) hzV
  rw [prod_image_tag hv, ← digitAt_eq_eval, sum_image (injOn_tag hv)] at h
  simpa only [hfg] using h

/-- The basis polynomial of row `x`, `Π_(l<v) (w_l or 1 + w_l)`, is monic of degree `2^v − 1`. -/
theorem coeff_prod_bFac (v x : ℕ) :
    (∏ l ∈ range v, Pi1.Ids.bFac (x.testBit l) (Pi1.Ids.digitP l)).coeff (2 ^ v - 1) = 1 := by
  have hmonic : ∀ l, (Pi1.Ids.digitP l).Monic ∧ (Pi1.Ids.digitP l).natDegree = 2 ^ l := fun l ↦ by
    rw [digitP_eq_digitPoly]; exact Pi2.Piop.digitPoly_monic l
  have hfac : ∀ l ∈ range v, (Pi1.Ids.bFac (x.testBit l) (Pi1.Ids.digitP l)).Monic ∧
      (Pi1.Ids.bFac (x.testBit l) (Pi1.Ids.digitP l)).natDegree = 2 ^ l := fun l _ ↦ by
    obtain ⟨hm, hd⟩ := hmonic l
    cases x.testBit l
    · have hlt : (1 : E[X]).natDegree < (Pi1.Ids.digitP l).natDegree := by rw [natDegree_one, hd]; positivity
      show (1 + Pi1.Ids.digitP l).Monic ∧ (1 + Pi1.Ids.digitP l).natDegree = 2 ^ l
      exact ⟨hm.add_of_right (degree_lt_degree hlt), by rw [natDegree_add_eq_right_of_natDegree_lt hlt, hd]⟩
    · exact ⟨hm, hd⟩
  have hsum : ∀ n, ∑ l ∈ range n, 2 ^ l + 1 = 2 ^ n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, pow_succ]; omega
  have hdeg := natDegree_prod_of_monic (range v) _ fun l hl ↦ (hfac l hl).1
  rw [sum_congr rfl fun l hl ↦ (hfac l hl).2, show ∑ l ∈ range v, 2 ^ l = 2 ^ v - 1 by have := hsum v; omega] at hdeg
  rw [← hdeg]
  exact (monic_prod_of_monic _ _ fun l hl ↦ (hfac l hl).1).coeff_natDegree

/-- **A table's sum over `V_v`** read at the digits is the sum of its first `2^v` words. -/
theorem sum_rowValue_tag {v : ℕ} (hv : v ≤ 36) (w : ℕ → E) :
    ∑ i ∈ range (2 ^ v), rowValue w ((List.range v).map (digitAt (ofK (tag i)))) = ∑ x ∈ range (2 ^ v), w x := by
  have h := sum_eval_eq_coeff _ _ (by rw [card_image_tag hv]; exact natDegree_mlP_digitP_lt w v)
    (derivative_image_tag hv)
  rw [sum_image (injOn_tag hv), card_image_tag hv] at h
  simp only [eval_mlP_digitP] at h
  rw [h, Pi1.Ids.mlP, finsetSum_coeff]
  exact sum_congr rfl fun x _ ↦ by rw [coeff_C_mul, coeff_prod_bFac, mul_one]

/-! ## Limbs -/

/-- Limbs whose columns have `v` variables are a polynomial of degree below `2^v`. -/
theorem polyLt_limbsAt (S : ℕ → ℕ → E) {v : ℕ} {limbs : Limbs} (h : ∀ c ∈ limbs, c.vars = v) :
    PolyLt (2 ^ v) (limbsAt S limbs) := by
  have hmem : ∀ cj ∈ limbs.zipIdx, cj.1.vars = v := fun cj hcj ↦ h _ (List.fst_mem_of_mem_zipIdx hcj)
  unfold limbsAt
  refine PolyLt.list_sum (by positivity) _ _ fun cj hcj ↦ ?_
  obtain ⟨c, j⟩ := cj
  rw [← hmem _ hcj]
  exact (polyLt_rowValue (fun i ↦ S c.stack (c.offset + i)) c.vars).const_mul (yPowers.getD j 0)

/-- **Limbs summed over `V_v`** are the limbs' sums of words. -/
theorem sum_limbs_tag (S : ℕ → ℕ → E) {v : ℕ} (hv : v ≤ 36) {limbs : Limbs} (h : ∀ c ∈ limbs, c.vars = v) :
    ∑ i ∈ range (2 ^ v), limbsAt S limbs (ofK (tag i)) = limbsSum S limbs := by
  have hmem : ∀ cj ∈ limbs.zipIdx, cj.1.vars = v := fun cj hcj ↦ h _ (List.fst_mem_of_mem_zipIdx hcj)
  unfold limbsAt limbsSum
  generalize limbs.zipIdx = l at hmem
  induction l with
  | nil => simp
  | cons cj l ih =>
    obtain ⟨c, j⟩ := cj
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [ih fun cj hcj ↦ hmem cj (List.mem_cons_of_mem _ hcj), ← mul_sum]
    congr 1
    have hc : c.vars = v := hmem _ List.mem_cons_self
    simp only [polyAt, columnAt, wordsSum, hc]
    exact congrArg _ (sum_rowValue_tag hv _)

end Pi1.Proof

end
