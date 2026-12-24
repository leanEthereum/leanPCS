-- New here: the structured terminal on the honest prover's tables (`TermEq`).
module

public import Pi1.Complete.Core.Flock.Term.Rows
public import KeccakVmProofs.KeccakFlock.TerminalMain
public import KeccakVmProofs.KeccakFlock.TerminalFront

/-!
# The structured terminal is the column marginal folded against the slices

For every skip challenge, zerocheck point (of at least `14` coordinates), `α` and lincheck challenges, against every
table of `2^17` entries folded at them, the verifier's structured terminal (`KeccakFlock.Terminal.structuredTerminal`)
is the honest prover's column marginal (`columnMarginal α (rowWeights …)`) folded at them against it
(`termEq_len`): the terminal is the block's bilinear form (`KeccakFlock.Core.structuredTerminal_eq_bilinear`), the
prover's rows are the block's (`rows_perm`), its row weights the terminal's (`rowWeights_getD`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Finset

/-! ## The weights -/

theorem lagrange_getD (p : E) (s : ℕ) (hs : s < 8) :
    (lagrange 8 p).getD s 0 = (UniStatement.Flock.lagrangeWeights 8 p).getD s 0 := by
  rw [FlockSound.Uni.tx_lagrangeWeights_getD hs]
  unfold lagrange
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hs, dite_true, Option.getD_some]
  rw [show Spec.Pi1.windowDenominator 8 = UniStatement.Flock.windowDenominator 8 from rfl]
  have hphi : ∀ j, Spec.Pi1.phi j = UniStatement.Flock.phi j := fun _ ↦ rfl
  simp only [hphi]
  interval_cases s <;> simp [List.range_succ, Finset.prod_range_succ] <;> ring

/-- **The prover's row weights are the terminal's** (`eRow`), at a skip challenge and a point of at least `3`
coordinates. -/
theorem rowWeights_getD (zSkip : E) (chi : List E) (hchi : 3 ≤ chi.length) (s : ℕ) (hs : s < 2 ^ 17) :
    (rowWeights zSkip chi).getD s 0 =
      KeccakFlock.Terminal.eRow (some zSkip) (chi.take (packing - 3))
        ((chi.drop (packing - 3)).take (Keccak.logSize - packing)) s := by
  have hp : packing - 3 = 3 := rfl
  have hrl : (chi.take (packing - 3)).length = 3 := by rw [hp, List.length_take]; omega
  unfold rowWeights KeccakFlock.Terminal.eRow
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [show s < 2 ^ Keccak.logSize from hs, dite_true, Option.getD_some]
  rw [KeccakFlock.Core.rowLowWeights_eq, KeccakFlock.Core.getD_flatMap_mul _ (by simp [KeccakFlock.Core.lagOf, hrl,
    FlockSound.Uni.lagrangeWeights_length])]
  simp only [KeccakFlock.Core.lagOf, hrl, show 2 ^ (6 - 3) = 8 from rfl, FlockSound.Uni.lagrangeWeights_length,
    Array.getElem!_eq_getD, Pi1.Flock.default_E, eqTable_eq, KeccakFlock.Core.toArray_getD]
  rw [show s % 64 % 8 = s % 8 by omega, show s % 64 / 8 = s / 8 % 8 by omega, ← lagrange_getD zSkip (s % 8) (by omega),
    FlockSound.Uni.toList_getD, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getD_eq_getD_getElem?]
  ring

/-! ## Sizes and sums -/

theorem marginalN_size (N : ℕ) (alpha : E) (e : Array E) : (marginalN N alpha e).size = N := by
  rw [marginalN_eq_fold, Array.size_modify,
    (foldl_entries (fun b a ↦ b.modify a fun x ↦ x + alpha * alpha * e[a]!)
      (fun a c ↦ if a = c then alpha * alpha * e[a]! else 0) (fun _ _ ↦ Array.size_modify)
      (fun b a c hc ↦ getD_modify_add b a c _ hc) _ _).1,
    (foldl_entries (rowStep alpha e) (fun a c ↦ e[a]! * colCount (rowA a) c + alpha * e[a]! * colCount (rowB a) c)
      (rowStep_size alpha e) (rowStep_getD alpha e) _ _).1]
  simp

/-- **The lincheck's last sum, column by column**: the marginal folded against the table folded, at `new`, is
`Σ_c w_c M_c`, `w_c = s_(c mod 64) eq(new.reverse, c / 64)` (`wCol`) the column weights of the folded table `s`. -/
theorem linSum_folds (new : List E) (hnew : new.length = 11) (M v : Array E) (hM : M.size = 2 ^ 17) :
    linSum (new.foldl foldTop M) (new.foldl foldTop v) =
      ∑ c ∈ range (2 ^ 17), KeccakFlock.Terminal.wCol new.reverse (new.foldl foldTop v).toList c * M.getD c 0 := by
  have hsz : (new.foldl foldTop M).size = 64 := by rw [foldTops_size, hM, hnew]; rfl
  unfold linSum
  rw [hsz, show (2 : ℕ) ^ 17 = 2 ^ (6 + 11) from rfl, sum_range_two_pow_add 6 11, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [foldTops_getD new 6 M (by rw [hM, hnew]) i (by simpa using hi'), hnew, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' := Finset.mem_range.mp hw
  unfold KeccakFlock.Terminal.wCol
  rw [FlockSound.Uni.toList_getD, show (i + 2 ^ 6 * w) % 64 = i by omega, show (i + 2 ^ 6 * w) / 64 = w by omega,
    FlockSound.Uni.eqKernel_getD _ (by rw [List.length_reverse, hnew]; exact hw'), List.length_reverse, hnew]
  ring

/-- A list's columns, weighed and summed over the columns. -/
theorem sum_colCount (N : ℕ) (W : ℕ → E) : ∀ (L : List ℕ), (∀ x ∈ L, x < N) →
    ∑ c ∈ range N, W c * colCount L c = (L.map W).sum
  | [], _ => by simp [colCount]
  | a :: L, h => by
    have hL := sum_colCount N W L fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have hc : ∀ c, colCount (a :: L) c = (if a = c then 1 else 0) + colCount L c := fun c ↦ by
      simp [colCount]
    simp only [hc, mul_add, Finset.sum_add_distrib, hL, List.map_cons, List.sum_cons, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, h a List.mem_cons_self, ↓reduceIte]

/-- A prover's row's columns are positions of the block. -/
theorem rowA_lt (s : ℕ) (hs : s < 2 ^ 17) : ∀ x ∈ rowA s, x < 2 ^ 17 := fun x hx ↦ by
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp ((rows_perm s hs).1.mem_iff.mp hx)
  exact p.isLt

theorem rowB_lt (s : ℕ) (hs : s < 2 ^ 17) : ∀ x ∈ rowB s, x < 2 ^ 17 := fun x hx ↦ by
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp ((rows_perm s hs).2.mem_iff.mp hx)
  exact p.isLt

/-- **The marginal side**: `Σ_c W_c M_c` is the rows' sums of `W` weighed by `e`, plus `α²`'s and `α³`'s terms. -/
theorem sum_marginal (alpha : E) (e : Array E) (W : ℕ → E) :
    ∑ c ∈ range (2 ^ 17), W c * (marginalN (2 ^ 17) alpha e).getD c 0 =
      ∑ s ∈ range (2 ^ 17), e[s]! * (((rowA s).map W).sum + alpha * ((rowB s).map W).sum) +
        alpha * alpha * ∑ c ∈ range (2 ^ 17), W c * e[c]! + alpha * alpha * alpha * W 64 := by
  have hk : Keccak.constantColumn = 64 := rfl
  rw [Finset.sum_congr rfl fun c hc ↦ by rw [marginalN_getD _ _ _ c (Finset.mem_range.mp hc), hk]]
  have hsplit : ∀ c, W c * ((∑ s ∈ range (2 ^ 17), (e[s]! * colCount (rowA s) c + alpha * e[s]! * colCount (rowB s) c) +
      alpha * alpha * e[c]! + if 64 = c then alpha * alpha * alpha else 0)) =
      (∑ s ∈ range (2 ^ 17), (e[s]! * (W c * colCount (rowA s) c) + alpha * e[s]! * (W c * colCount (rowB s) c))) +
        alpha * alpha * (W c * e[c]!) + (if 64 = c then alpha * alpha * alpha * W c else 0) := fun c ↦ by
    have h : ∀ s, W c * (e[s]! * colCount (rowA s) c + alpha * e[s]! * colCount (rowB s) c) =
        e[s]! * (W c * colCount (rowA s) c) + alpha * e[s]! * (W c * colCount (rowB s) c) := fun s ↦ by ring
    rw [mul_add, mul_add, Finset.mul_sum, Finset.sum_congr rfl fun s _ ↦ h s]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun c _ ↦ hsplit c, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm,
    ← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by norm_num))]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun s hs ↦ ?_) rfl) rfl
  have hs' := Finset.mem_range.mp hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_colCount (2 ^ 17) W (rowA s) (rowA_lt s hs'),
    sum_colCount (2 ^ 17) W (rowB s) (rowB_lt s hs')]
  ring

end Pi1.Complete.FlockCore

end
