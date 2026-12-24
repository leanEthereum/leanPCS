-- New here: `shiftedCube` is the multilinear at the shifted cube (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.On

/-!
# `shiftedCube`

**`shiftedCube_getD`**: entry `i < 2^e` of `shiftedCube v δ e` (`|v| = 2^r`, `e ≤ r`) is the multilinear of `v` (least
significant variable first) at `bits(i) + δ`: the top `r − e` variables folded at `δ` (`foldTop_spec`), then each low
variable shifted (`shift_spec`).
-/

@[expose] public section

open Finset

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Base.Novel (getD_ofFn)

/-- **The multilinear of `v` on `n` variables at `pt`** (least significant variable first). -/
def mleE (v : ℕ → E) (n : ℕ) (pt : ℕ → E) : E :=
  ∑ k ∈ range (2 ^ n), v k * ∏ l ∈ range n, (if k.testBit l then pt l else 1 + pt l)

theorem two_eq_zero_E : (2 : E) = 0 := CharTwo.two_eq_zero

/-! ## The top folds -/

/-- The top fold's step (`shiftedCube`'s first fold). -/
def topStep (delta : Array K) (e : ℕ) (cur : Array E) (l : ℕ) : Array E :=
  let d := ofK (delta.getD (e + l) 0)
  let half := cur.size / 2
  Array.ofFn (n := half) fun a ↦
    let (lo, hi) := (cur.getD a.val 0, cur.getD (a.val + half) 0)
    lo + d * (lo + hi)

/-- **The top folds**: from `2^(e+n)` entries, `2^e` entries, entry `a` the multilinear in the top `n` variables at
`δ_(e+j)`. -/
theorem foldTop_spec (delta : Array K) (e : ℕ) : ∀ (n : ℕ) (init : Array E), init.size = 2 ^ (e + n) →
    ((List.range n).reverse.foldl (topStep delta e) init).size = 2 ^ e ∧
    ∀ a < 2 ^ e, ((List.range n).reverse.foldl (topStep delta e) init).getD a 0 =
      ∑ b ∈ range (2 ^ n), init.getD (a + 2 ^ e * b) 0 *
        ∏ j ∈ range n, (if b.testBit j then ofK (delta.getD (e + j) 0) else 1 + ofK (delta.getD (e + j) 0))
  | 0, init, h => by
    refine ⟨by simpa using h, fun a _ ↦ by simp⟩
  | n + 1, init, h => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
    have hs1 : (topStep delta e init n).size = 2 ^ (e + n) := by
      unfold topStep; rw [Array.size_ofFn, h, show e + (n + 1) = (e + n) + 1 by omega, pow_succ]; omega
    obtain ⟨hs, hg⟩ := foldTop_spec delta e n _ hs1
    refine ⟨hs, fun a ha ↦ ?_⟩
    rw [hg a ha]
    have hhalf : init.size / 2 = 2 ^ (e + n) := by rw [h, show e + (n + 1) = (e + n) + 1 by omega, pow_succ]; omega
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
    rw [hpow, Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' := Finset.mem_range.mp hb
    have hab : a + 2 ^ e * b < 2 ^ (e + n) := by
      calc a + 2 ^ e * b < 2 ^ e + 2 ^ e * b := by omega
        _ = 2 ^ e * (b + 1) := by ring
        _ ≤ 2 ^ e * 2 ^ n := Nat.mul_le_mul_left _ hb'
        _ = 2 ^ (e + n) := by rw [pow_add]
    unfold topStep
    simp only
    rw [getD_ofFn _ (show a + 2 ^ e * b < init.size / 2 by rw [hhalf]; exact hab)]
    simp only [hhalf]
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hlo : ∀ j ∈ range n, (if (2 ^ n + b).testBit j then ofK (delta.getD (e + j) 0) else 1 + ofK (delta.getD (e + j) 0)) =
        (if b.testBit j then ofK (delta.getD (e + j) 0) else 1 + ofK (delta.getD (e + j) 0)) := by
      intro j hj
      rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hj)]
    rw [Finset.prod_congr rfl hlo, Nat.testBit_eq_false_of_lt hb', Nat.testBit_two_pow_add_eq,
      Nat.testBit_eq_false_of_lt hb']
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [show a + 2 ^ e * (2 ^ n + b) = a + 2 ^ e * b + 2 ^ (e + n) by rw [pow_add]; ring]
    set P := ∏ j ∈ range n, (if b.testBit j then ofK (delta.getD (e + j) 0) else 1 + ofK (delta.getD (e + j) 0))
    set d := ofK (delta.getD (e + n) 0)
    set lo := init.getD (a + 2 ^ e * b) 0
    set hi := init.getD (a + 2 ^ e * b + 2 ^ (e + n)) 0
    ring

/-! ## The shifted cube -/

/-- The shift's step (`shiftedCube`'s second fold). -/
def shiftStep (delta : Array K) (cur : Array E) (l : ℕ) : Array E :=
  let d := ofK (delta.getD l 0)
  let half := 2 ^ l
  Array.ofFn (n := cur.size) fun k ↦
    let base := k.val - k.val % (2 * half) + k.val % half
    let (lo, hi) := (cur.getD base 0, cur.getD (base + half) 0)
    if k.val % (2 * half) < half then lo + d * (lo + hi) else hi + d * (lo + hi)

/-- The shifted coordinate `bit_j(k) + δ_j`. -/
def qsh (delta : Array K) (j k : ℕ) : E := (if k.testBit j then 1 else 0) + ofK (delta.getD j 0)

theorem testBit_low {l j m c : ℕ} (hc : c < 2 ^ l) (hj : j < l) : (c + 2 ^ l * m).testBit j = c.testBit j := by
  rw [add_comm, Nat.testBit_two_pow_mul_add m hc j, ite_eq_left hj]

/-- **A sum over `l + 1` bits, split at its top bit**: the terms with bit `l` clear, at block `2h`, weighted by
`1 + q_l`, plus those with it set, at block `2h + 1`, weighted by `q_l`. -/
theorem sum_split_top (folded : Array E) (q : ℕ → E) (l h : ℕ) :
    ∑ c ∈ range (2 ^ (l + 1)), folded.getD (c + 2 ^ (l + 1) * h) 0 *
        ∏ j ∈ range (l + 1), (if c.testBit j then q j else 1 + q j) =
      (1 + q l) * ∑ c ∈ range (2 ^ l), folded.getD (c + 2 ^ l * (2 * h)) 0 *
          ∏ j ∈ range l, (if c.testBit j then q j else 1 + q j) +
        q l * ∑ c ∈ range (2 ^ l), folded.getD (c + 2 ^ l * (2 * h + 1)) 0 *
          ∏ j ∈ range l, (if c.testBit j then q j else 1 + q j) := by
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
  have hs1 : ∀ c ∈ range (2 ^ l), folded.getD (c + (2 ^ l + 2 ^ l) * h) 0 *
      ∏ j ∈ range (l + 1), (if c.testBit j then q j else 1 + q j) =
      (1 + q l) * (folded.getD (c + 2 ^ l * (2 * h)) 0 * ∏ j ∈ range l, (if c.testBit j then q j else 1 + q j)) := by
    intro c hc
    rw [Finset.prod_range_succ, Nat.testBit_eq_false_of_lt (Finset.mem_range.mp hc),
      show c + (2 ^ l + 2 ^ l) * h = c + 2 ^ l * (2 * h) by ring]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  have hs2 : ∀ c ∈ range (2 ^ l), folded.getD (2 ^ l + c + (2 ^ l + 2 ^ l) * h) 0 *
      ∏ j ∈ range (l + 1), (if (2 ^ l + c).testBit j then q j else 1 + q j) =
      q l * (folded.getD (c + 2 ^ l * (2 * h + 1)) 0 * ∏ j ∈ range l, (if c.testBit j then q j else 1 + q j)) := by
    intro c hc
    have hc' := Finset.mem_range.mp hc
    rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hc',
      show 2 ^ l + c + (2 ^ l + 2 ^ l) * h = c + 2 ^ l * (2 * h + 1) by ring]
    have hlow : ∏ j ∈ range l, (if (2 ^ l + c).testBit j then q j else 1 + q j) =
        ∏ j ∈ range l, (if c.testBit j then q j else 1 + q j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hj)]
    rw [hlow]
    simp only [Bool.not_false, ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl hs1, Finset.sum_congr rfl hs2]

/-- **One shift step interpolates at the shifted coordinate**: the entry at `k` of the pair `lo, hi` (bit `l` of `k`
clear or set) is `(1 + q_l(k)) lo + q_l(k) hi`. -/
theorem shiftEntry_eq (delta : Array K) (l k : ℕ) (lo hi : E) :
    (if k % (2 * 2 ^ l) < 2 ^ l then lo + ofK (delta.getD l 0) * (lo + hi)
      else hi + ofK (delta.getD l 0) * (lo + hi)) = (1 + qsh delta l k) * lo + qsh delta l k * hi := by
  have hmod2 : k % (2 * 2 ^ l) = k % 2 ^ l + 2 ^ l * (k / 2 ^ l % 2) := by
    rw [show 2 * 2 ^ l = 2 ^ l * 2 by ring, Nat.mod_mul]
  have hc0lt : k % 2 ^ l < 2 ^ l := Nat.mod_lt _ (by positivity)
  have hbit : k.testBit l = decide (k / 2 ^ l % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  unfold qsh
  by_cases hb : k / 2 ^ l % 2 = 1
  · have hb1 : k.testBit l = true := by rw [hbit]; simp [hb]
    have hcond : ¬ (k % (2 * 2 ^ l) < 2 ^ l) := by rw [hmod2, hb]; omega
    rw [ite_eq_right hcond, hb1]
    simp only [↓reduceIte]
    linear_combination (-lo) * two_eq_zero_E
  · have hb0 : k.testBit l = false := by rw [hbit]; simp [hb]
    have hcond : k % (2 * 2 ^ l) < 2 ^ l := by rw [hmod2, show k / 2 ^ l % 2 = 0 by omega]; omega
    rw [ite_eq_left hcond, hb0]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    ring

/-- **The shift's invariant** after the low `l` variables. -/
theorem shift_spec (delta : Array K) (folded : Array E) {e : ℕ} (hsz : folded.size = 2 ^ e) :
    ∀ l ≤ e, ((List.range l).foldl (shiftStep delta) folded).size = 2 ^ e ∧
      ∀ k < 2 ^ e, ((List.range l).foldl (shiftStep delta) folded).getD k 0 =
        ∑ c ∈ range (2 ^ l), folded.getD (c + 2 ^ l * (k / 2 ^ l)) 0 *
          ∏ j ∈ range l, (if c.testBit j then qsh delta j k else 1 + qsh delta j k)
  | 0, _ => ⟨hsz, fun k _ ↦ by simp⟩
  | l + 1, hl => by
    obtain ⟨hs, hg⟩ := shift_spec delta folded hsz l (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl (shiftStep delta) folded (List.range l) = cur at hs hg ⊢
    refine ⟨by unfold shiftStep; rw [Array.size_ofFn, hs], fun k hk ↦ ?_⟩
    unfold shiftStep
    simp only
    rw [getD_ofFn _ (by rw [hs]; exact hk)]
    -- `k = c0 + 2^l (b0 + 2 h)`.
    have hpl : 0 < 2 ^ l := by positivity
    have hc0lt : k % 2 ^ l < 2 ^ l := Nat.mod_lt _ hpl
    have hkl : k / 2 ^ l = k / 2 ^ l % 2 + 2 * (k / 2 ^ (l + 1)) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have hkd : k = k % 2 ^ l + 2 ^ l * (k / 2 ^ l) := by have := Nat.div_add_mod k (2 ^ l); omega
    have hmod2 : k % (2 * 2 ^ l) = k % 2 ^ l + 2 ^ l * (k / 2 ^ l % 2) := by
      rw [show 2 * 2 ^ l = 2 ^ l * 2 by ring, Nat.mod_mul]
    have hbase : k - k % (2 * 2 ^ l) + k % 2 ^ l = k % 2 ^ l + 2 ^ l * (2 * (k / 2 ^ (l + 1))) := by
      have e1 : 2 ^ l * (k / 2 ^ l) = 2 ^ l * (k / 2 ^ l % 2) + 2 ^ l * (2 * (k / 2 ^ (l + 1))) := by
        conv_lhs => rw [hkl]
        ring
      omega
    have hh1 : k / 2 ^ (l + 1) < 2 ^ (e - (l + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show e - (l + 1) + (l + 1) = e by omega]; exact hk
    have hhlt : 2 ^ l * (2 * (k / 2 ^ (l + 1)) + 2) ≤ 2 ^ e := by
      calc 2 ^ l * (2 * (k / 2 ^ (l + 1)) + 2) = 2 ^ (l + 1) * (k / 2 ^ (l + 1) + 1) := by ring
        _ ≤ 2 ^ (l + 1) * 2 ^ (e - (l + 1)) := Nat.mul_le_mul_left _ hh1
        _ = 2 ^ e := by rw [← pow_add]; congr 1; omega
    set c0 := k % 2 ^ l
    set h := k / 2 ^ (l + 1)
    have hq : ∀ (m : ℕ), ∀ j < l, qsh delta j (c0 + 2 ^ l * m) = qsh delta j k := by
      intro m j hj
      unfold qsh
      rw [testBit_low hc0lt hj]
      conv_rhs => rw [hkd]
      rw [testBit_low hc0lt hj]
    have hlo := hg (c0 + 2 ^ l * (2 * h)) (by nlinarith)
    have hhi := hg (c0 + 2 ^ l * (2 * h) + 2 ^ l) (by nlinarith)
    rw [show c0 + 2 ^ l * (2 * h) + 2 ^ l = c0 + 2 ^ l * (2 * h + 1) by ring] at hhi
    have hd1 : (c0 + 2 ^ l * (2 * h)) / 2 ^ l = 2 * h := by
      rw [Nat.add_mul_div_left _ _ hpl, Nat.div_eq_of_lt hc0lt, zero_add]
    have hd2 : (c0 + 2 ^ l * (2 * h + 1)) / 2 ^ l = 2 * h + 1 := by
      rw [Nat.add_mul_div_left _ _ hpl, Nat.div_eq_of_lt hc0lt, zero_add]
    rw [hd1] at hlo
    rw [hd2] at hhi
    rw [hbase, show c0 + 2 ^ l * (2 * h) + 2 ^ l = c0 + 2 ^ l * (2 * h + 1) by ring, hlo, hhi]
    have hP : ∀ (m : ℕ) (c : ℕ), ∏ j ∈ range l, (if c.testBit j then qsh delta j (c0 + 2 ^ l * m) else
        1 + qsh delta j (c0 + 2 ^ l * m)) = ∏ j ∈ range l, (if c.testBit j then qsh delta j k else 1 + qsh delta j k) :=
      fun m c ↦ Finset.prod_congr rfl fun j hj ↦ by rw [hq m j (Finset.mem_range.mp hj)]
    simp only [hP]
    rw [sum_split_top]
    exact shiftEntry_eq delta l k _ _

theorem log2Ceil_pow (r : ℕ) : Spec.Pi1.log2Ceil (2 ^ r) = r := by
  have h1 := le_pow_log2Ceil (2 ^ r)
  have h2 := log2Ceil_le (le_refl (2 ^ r))
  have : r ≤ Spec.Pi1.log2Ceil (2 ^ r) := (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  omega

theorem shiftedCube_eq (values : Array E) (delta : Array K) (e : ℕ) :
    shiftedCube values delta e = (List.range e).foldl (shiftStep delta)
      ((List.range (Spec.Pi1.log2Ceil values.size - e)).reverse.foldl (topStep delta e) values) := rfl

/-- **`shiftedCube`'s entries**: entry `i < 2^e` is the multilinear of the `2^r` values at `bits(i) + δ`. -/
theorem shiftedCube_getD {values : Array E} {r e : ℕ} (hv : values.size = 2 ^ r) (he : e ≤ r) (delta : Array K)
    {i : ℕ} (hi : i < 2 ^ e) :
    (shiftedCube values delta e).getD i 0 = mleE (fun k ↦ values.getD k 0) r (fun j ↦ qsh delta j i) := by
  rw [shiftedCube_eq, hv, log2Ceil_pow]
  obtain ⟨hfs, hfg⟩ := foldTop_spec delta e (r - e) values (by rw [hv, Nat.add_sub_cancel' he])
  obtain ⟨-, hsg⟩ := shift_spec delta _ hfs e le_rfl
  rw [hsg i hi, Nat.div_eq_of_lt hi, mul_zero]
  unfold mleE
  have hsplit : 2 ^ r = 2 ^ e * 2 ^ (r - e) := by rw [← pow_add, Nat.add_sub_cancel' he]
  rw [hsplit, sum_range_mul_blocks _ (2 ^ e) (2 ^ (r - e)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' := Finset.mem_range.mp hc
  rw [add_zero, hfg c hc', Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb' := Finset.mem_range.mp hb
  rw [show r = e + (r - e) by omega, Finset.prod_range_add]
  have hlow : ∀ j ∈ range e, (if (c + 2 ^ e * b).testBit j then qsh delta j i else 1 + qsh delta j i) =
      (if c.testBit j then qsh delta j i else 1 + qsh delta j i) := fun j hj ↦ by
    rw [testBit_low hc' (Finset.mem_range.mp hj)]
  have hhigh : ∀ j ∈ range (r - e), (if (c + 2 ^ e * b).testBit (e + j) then qsh delta (e + j) i
      else 1 + qsh delta (e + j) i) =
      (if b.testBit j then ofK (delta.getD (e + j) 0) else 1 + ofK (delta.getD (e + j) 0)) := fun j _ ↦ by
    rw [add_comm c, Nat.testBit_two_pow_mul_add b hc']
    simp only [show ¬ (e + j < e) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    unfold qsh
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp
  rw [Finset.prod_congr rfl hlow, Finset.prod_congr rfl hhigh, show e + (r - e) - e = r - e by omega]
  ring

/-- **The multilinear at a boolean point** is the entry. -/
theorem mleE_bits (v : ℕ → E) (n : ℕ) {i : ℕ} (hi : i < 2 ^ n) :
    mleE v n (fun j ↦ if i.testBit j then 1 else 0) = v i := by
  unfold mleE
  rw [Finset.sum_eq_single i]
  · rw [Finset.prod_eq_one, mul_one]
    intro j _
    rcases hb : i.testBit j with _ | _ <;> simp [hb]
  · intro k hk hne
    obtain ⟨j, hj⟩ : ∃ j < n, k.testBit j ≠ i.testBit j := by
      by_contra hc
      push Not at hc
      apply hne
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hjn : j < n
      · exact hc j hjn
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk)
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj.1), mul_zero]
    cases hk' : k.testBit j <;> cases hi' : i.testBit j <;> simp_all [CharTwo.add_self_eq_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.shiftedCube_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.shiftedCube_getD

/-- info: 'Pi1.Complete.Core.Quot.mleE_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.mleE_bits
