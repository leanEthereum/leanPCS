-- New here: a used block's leaf numerator is its leaf quotient's coefficients times `w_r` (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Used.Leaf

/-!
# A used block's leaf quotient, exact on its own coefficients

R5's `leafQuotOf_honest` gives `leafNumOf = nov q · w_r` for some `q` zero from the count on; its pieces say more: the
quotient's coefficients are `q`'s, on `T = Σ 2^e ≥ count` of them (`getD_ofFn_prefix`). **`leafNum_exact`**:
`leafNumOf = nov (Q_b's coefficients) · w_r`, with `Q_b` holding and fitting.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover Spec.KeccakVm Pi1.Complete.Core.Quot
open Membership.Completeness.Novel (nov)

/-- **The coefficients of a prefix quotient** of count below `2^32` read back as `q`, `q` zero from the count on. -/
theorem getD_ofFn_prefix (q : ℕ → E) {count g : ℕ} (hq : ∀ a, count ≤ a → q a = 0) (hc : count < 2 ^ 32)
    (hg : g ≤ 30) : (fun a ↦ (Array.ofFn (n := T (prefixSizes count g)) fun a ↦ q a.val).getD a 0) = q := by
  have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  have hpg : 2 ^ g ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hg
  have hU : units count g ≤ units count g * 2 ^ g := Nat.le_mul_of_pos_right _ hp
  have hUle := units_le count g
  have hcle := count_le_units count g
  generalize units count g * 2 ^ g = X at hU hUle hcle
  have hu : units count g < 2 ^ 64 := by
    have : max count 1 ≤ count + 1 := by omega
    omega
  have hT := T_prefixSizes hu
  have hcT : count ≤ T (prefixSizes count g) := by
    rw [hT]; exact count_le_units count g
  funext a
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split_ifs with ha
  · rfl
  · exact (hq a (by omega)).symm

/-- A numerator exact on `q`, its quotient's coefficients `q`'s: exact on the quotient's coefficients. -/
theorem exact_of_novel {N : E[X]} {qq : Spec.Pi1.Prover.Quot} {q : ℕ → E} {count g r : ℕ}
    (hq0 : ∀ a, count ≤ a → q a = 0) (hc : count < 2 ^ 32) (hg : g ≤ 30) (hN : N = nov 0 basisSize q * digitPoly r)
    (hnov : qq.novel = Array.ofFn (n := T (prefixSizes count g)) fun a ↦ q a.val) :
    N = nov 0 basisSize (fun a ↦ qq.novel.getD a 0) * digitPoly r := by
  rw [hnov, getD_ofFn_prefix q hq0 hc hg]
  exact hN

/-- **A used block's leaf numerator is its leaf quotient's coefficients times `w_r`.** -/
theorem leafNum_exact {trace : Trace} {program : Spec.KeccakVm.Program} {weights : Array E} {beta : E}
    {heap : Array E} (hv : trace.shape.validate = true) (hH : HeapProof.HeapFacts trace program weights beta heap)
    {b : Spec.Pi1.Block} (hb : b ∈ trace.shape.heap.blocks) (hl : b.leaves ≠ .unused) (hr2 : 2 ≤ b.r)
    (hr25 : b.r ≤ 25)
    (hrows : ∀ t, b.leaves = .table t →
      2 ^ (b.r - 1) < trace.shape.tableRows.getD t 0 ∧ trace.shape.tableRows.getD t 0 ≤ 2 ^ b.r) :
    leafNumOf trace program heap weights beta b =
      nov 0 basisSize (fun a ↦ (leafQuotOf trace program heap weights beta b).novel.getD a 0) * digitPoly b.r := by
  obtain ⟨hr, ht⟩ := block_r hv hb hl
  have h25 : 2 ^ b.r ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) hr25
  unfold leafQuotOf leafNumOf
  cases hk : b.leaves with
  | memory =>
    have hr' : b.r = trace.shape.logMemory := by rw [hr, hk]; rfl
    obtain ⟨q, hq0, hN, hnov, -, -⟩ := memoryLeafQuotient_honest hH hb hk hr' (by omega) (by omega)
    have h := exact_of_novel hq0 (by rw [← hr']; omega) (by omega) hN hnov
    simp only [hr']
    exact h
  | bytecode =>
    have hr' : b.r = trace.shape.logBytecode := by rw [hr, hk]; rfl
    obtain ⟨q, hq0, hN, hnov, -, -⟩ := bytecodeLeafQuotient_honest hH hb hk hr' (by omega) (by omega)
    have h := exact_of_novel hq0 (by rw [← hr']; omega) (by omega) hN hnov
    simp only [hr']
    exact h
  | table t =>
    have hr' : b.r = trace.shape.heights.getD t 0 := by rw [hr, hk]; rfl
    have htn := ht t hk
    have hrw := hrows t hk
    rw [hr'] at hrw
    have hcnt := tableLeafCount_le htn (show trace.shape.heights.getD t 0 ≤ 25 by omega)
    obtain ⟨q, hq0, hN, hnov, -, -⟩ := tableLeafQuotient_honest hH hb hk hr' (by omega) (by omega) hrw
      (tables_pull_ne htn) hcnt
    have hpow : 1 ≤ 2 ^ trace.shape.heights.getD t 0 := Nat.one_le_two_pow
    have h := exact_of_novel hq0 (by omega) (by omega) hN hnov
    simp only [hr', tableNovel_getD trace htn]
    exact h
  | unused => exact absurd hk hl

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.leafNum_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.leafNum_exact
