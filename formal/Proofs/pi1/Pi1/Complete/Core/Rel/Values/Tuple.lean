-- New here: the bytecode tuple's relation at `t` holds on the honest setup.
module

public import Pi1.Complete.Core.Rel.Values.Main
public import Pi1.Stack.SetupValue

/-!
# The bytecode tuple's relation at `t`

The setup's tuple block interleaves the sixteen slots (word `s + 16 k` the `k`-th basis-`B` coefficient of slot `s`,
`Pi1.Stack.setupBlock_tuple`), so its multilinear at `α ++ w` (`α` of four coordinates) is
`Σ_s eq(α, s) · slot_s(w)` (`mleE_split`, `fold_low`), each slot's multilinear the prover's `slotAt s`. Slot `2` is
zero (`tupleSlot`), so this is the prover's pull fingerprint less its known part: **`tuple_holds`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Core.Values

open LeanVM.Parameters Finset Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Stack

/-! ## The equality table -/

/-- One step of `eqTableE`. -/
def eqStep (acc : Array E) (x : E) : Array E :=
  Array.ofFn (n := 2 * acc.size) fun k ↦
    if k.val < acc.size then acc.getD k.val 0 * (1 + x) else acc.getD (k.val - acc.size) 0 * x

theorem eqTableE_eq (r : List E) : eqTableE r = r.foldl eqStep #[1] := rfl

theorem size_foldl_eqStep : ∀ (r : List E) (acc : Array E), (r.foldl eqStep acc).size = 2 ^ r.length * acc.size
  | [], acc => by simp
  | x :: r, acc => by
    rw [List.foldl_cons, size_foldl_eqStep r, eqStep, Array.size_ofFn, List.length_cons, pow_succ]
    ring

/-- **The equality table's entries**: `Π_l (bit l of s ? r_l : 1 + r_l)`. -/
theorem eqTableE_getD (r : List E) : ∀ s, s < 2 ^ r.length →
    (eqTableE r).getD s 0 = ∏ l ∈ range r.length, (if s.testBit l then r.getD l 0 else 1 + r.getD l 0) := by
  induction r using List.reverseRecOn with
  | nil => intro s hs; simp at hs; subst hs; simp [eqTableE]
  | append_singleton r x ih =>
    intro s hs
    have hsz : (eqTableE r).size = 2 ^ r.length := by
      rw [eqTableE_eq, size_foldl_eqStep]; simp
    rw [eqTableE_eq, List.foldl_append, List.foldl_cons, List.foldl_nil, ← eqTableE_eq, List.length_append,
      List.length_singleton, Finset.prod_range_succ]
    have hs2 : s < 2 ^ r.length * 2 := by simpa [pow_succ] using hs
    have hs' : s < 2 * (eqTableE r).size := by rw [hsz]; omega
    simp only [eqStep, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hs', ↓reduceDIte, Option.getD_some]
    have hlast : (r ++ [x]).getD r.length 0 = x := by simp [List.getD_eq_getElem?_getD]
    have hinit : ∀ l ∈ range r.length, (r ++ [x]).getD l 0 = r.getD l 0 := fun l hl ↦ by
      have := Finset.mem_range.mp hl
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left this]
    rw [hlast, Finset.prod_congr rfl fun l hl ↦ by rw [hinit l hl]]
    by_cases hlt : s < (eqTableE r).size
    · simp only [hlt, ↓reduceIte]
      have hb : s.testBit r.length = false := Nat.testBit_eq_false_of_lt (by rwa [hsz] at hlt)
      rw [hb, ← Array.getD_eq_getD_getElem?, ih s (by rwa [hsz] at hlt)]
      simp
    · simp only [hlt, ↓reduceIte]
      have hge : 2 ^ r.length ≤ s := by rw [hsz] at hlt; omega
      have hb : s.testBit r.length = true := by
        have h1 := Nat.testBit_two_pow_add_eq (s - 2 ^ r.length) r.length
        rw [show 2 ^ r.length + (s - 2 ^ r.length) = s by omega] at h1
        rw [h1, Nat.testBit_eq_false_of_lt (by omega)]
        rfl
      have hlo : ∀ l ∈ range r.length, (s - 2 ^ r.length).testBit l = s.testBit l := fun l hl ↦ by
        have hl' := Finset.mem_range.mp hl
        have := Nat.testBit_two_pow_add_gt (show l < r.length from hl') (s - 2 ^ r.length)
        rw [show 2 ^ r.length + (s - 2 ^ r.length) = s by omega] at this
        exact this.symm
      rw [hb, hsz, ← Array.getD_eq_getD_getElem?, ih (s - 2 ^ r.length) (by omega)]
      simp only [↓reduceIte]
      rw [Finset.prod_congr rfl fun l hl ↦ by rw [hlo l hl]]

/-! ## The low variables folded -/

/-- **Folding the low variables** `p` of a table of `2^(|p| + n)` entries: entry `k` is
`Σ_(s < 2^|p|) eq(p, s) c_(s + 2^|p| k)`. -/
theorem fold_low : ∀ (p : List E) (n : Nat) (c : Array E), c.size = 2 ^ (p.length + n) →
    ∀ k < 2 ^ n, (p.foldl foldE c).getD k 0 =
      ∑ s ∈ range (2 ^ p.length),
        (∏ l ∈ range p.length, (if s.testBit l then p.getD l 0 else 1 + p.getD l 0)) *
          c.getD (s + 2 ^ p.length * k) 0
  | [], n, c, hc, k, hk => by simp
  | a :: p, n, c, hc, k, hk => by
    have hs : (foldE c a).size = 2 ^ (p.length + n) := by
      rw [foldE, Array.size_ofFn, hc, List.length_cons, show p.length + 1 + n = (p.length + n) + 1 by ring,
        pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [List.foldl_cons, fold_low p n (foldE c a) hs k hk, List.length_cons, pow_succ, mul_comm (2 ^ p.length) 2,
      sum_range_two_mulE]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 2 ^ p.length := Finset.mem_range.mp hi
    have hidx : i + 2 ^ p.length * k < (foldE c a).size := by
      rw [hs, pow_add]
      calc i + 2 ^ p.length * k < 2 ^ p.length + 2 ^ p.length * k := by omega
        _ = 2 ^ p.length * (k + 1) := by ring
        _ ≤ 2 ^ p.length * 2 ^ n := Nat.mul_le_mul_left _ hk
    have hg : (foldE c a).getD (i + 2 ^ p.length * k) 0 =
        c.getD (2 * (i + 2 ^ p.length * k)) 0 +
          a * (c.getD (2 * (i + 2 ^ p.length * k)) 0 + c.getD (2 * (i + 2 ^ p.length * k) + 1) 0) := by
      have hidx' : i + 2 ^ p.length * k < c.size / 2 := by simpa [foldE] using hidx
      simp [foldE, Array.getD_eq_getD_getElem?, hidx']
    rw [Finset.prod_range_succ', Finset.prod_range_succ', hg]
    have h0 : (2 * i).testBit 0 = false := by simp [Nat.testBit_zero]
    have h1 : (2 * i + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    have e0 : 2 * i + 2 * 2 ^ p.length * k = 2 * (i + 2 ^ p.length * k) := by ring
    have e1 : 2 * i + 1 + 2 * 2 ^ p.length * k = 2 * (i + 2 ^ p.length * k) + 1 := by ring
    simp only [testBit_two_mul, testBit_two_mul_add_one, h0, h1, List.getD_cons_succ, List.getD_cons_zero,
      Bool.false_eq_true, ↓reduceIte, e0, e1]
    ring

/-- `mleE` of a table is linear: a combination of tables' multilinears. -/
theorem mleE_combo (pts : List E) (m : Nat) (wts : Nat → E) (cs : Nat → Array E)
    (hcs : ∀ s < m, (cs s).size = 2 ^ pts.length) :
    mleE (Array.ofFn (n := 2 ^ pts.length) fun k ↦ ∑ s ∈ range m, wts s * (cs s).getD k.val 0) pts =
      ∑ s ∈ range m, wts s * mleE (cs s) pts := by
  rw [mleE_eq _ _ (Array.size_ofFn ..)]
  have hR : ∑ s ∈ range m, wts s * mleE (cs s) pts = ∑ s ∈ range m, ∑ k ∈ range (2 ^ pts.length),
      wts s * ((cs s).getD k 0 *
        ∏ l ∈ range pts.length, (if k.testBit l then pts.getD l 0 else 1 + pts.getD l 0)) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [mleE_eq pts (cs s) (hcs s (Finset.mem_range.mp hs)), Finset.mul_sum]
  rw [hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < 2 ^ pts.length := Finset.mem_range.mp hk
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk', ↓reduceDIte, Option.getD_some]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

end Pi1.Complete.Core.Values

end

/-- info: 'Pi1.Complete.Core.Values.eqTableE_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.eqTableE_getD

/-- info: 'Pi1.Complete.Core.Values.fold_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.fold_low

/-- info: 'Pi1.Complete.Core.Values.mleE_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.mleE_combo
