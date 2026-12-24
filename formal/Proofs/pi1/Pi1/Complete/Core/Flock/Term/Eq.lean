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

/-- `marginalN N` has size `N`. -/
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

/-- The indices of `rowB s` are below `2^17`. -/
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

/-- **The block's bilinear form, row by row**, the rows as the prover's (`rows_perm`). -/
theorem bilinear_rows (zSkip : Option E) (rowLow chiIn chiInPrime sl : List E) (alpha : E) :
    KeccakFlock.Terminal.bilinear zSkip rowLow chiIn chiInPrime sl alpha =
      ∑ k ∈ range (2 ^ 17), KeccakFlock.Terminal.eRow zSkip rowLow chiIn k *
        (((rowA k).map (KeccakFlock.Terminal.wCol chiInPrime sl)).sum +
          alpha * ((rowB k).map (KeccakFlock.Terminal.wCol chiInPrime sl)).sum) := by
  set W := KeccakFlock.Terminal.wCol chiInPrime sl
  have hrow : ∀ k : KeccakFlock.Pos, ∑ j : KeccakFlock.Pos, KeccakFlock.Terminal.eRow zSkip rowLow chiIn k *
      ((if KeccakFlock.matA k j then W j else 0) + alpha * (if KeccakFlock.matB k j then W j else 0)) =
      KeccakFlock.Terminal.eRow zSkip rowLow chiIn k * (((rowA k).map W).sum + alpha * ((rowB k).map W).sum) := by
    intro k
    have hk : k.val < 2 ^ 17 := k.isLt
    have hA := (rows_perm k.val hk).1
    have hB := (rows_perm k.val hk).2
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold KeccakFlock.matA KeccakFlock.matB
    rw [KeccakFlock.sum_ite_xorMem (KeccakFlock.row k).1 (fun j ↦ W j.val),
      KeccakFlock.sum_ite_xorMem (KeccakFlock.row k).2 (fun j ↦ W j.val),
      (hA.map W).sum_eq, (hB.map W).sum_eq, List.map_map, List.map_map]
    rfl
  unfold KeccakFlock.Terminal.bilinear
  rw [Finset.sum_congr rfl fun k _ ↦ hrow k]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ KeccakFlock.Terminal.eRow zSkip rowLow chiIn k *
    (((rowA k).map W).sum + alpha * ((rowB k).map W).sum)) (2 ^ 17)

/-- `dot` as a sum. -/
theorem dot_eq_sum : ∀ (l r : List E) (acc : E), l.length = r.length →
    (l.zip r).foldl (fun acc (x, y) ↦ acc + x * y) acc =
      acc + ∑ i ∈ range l.length, l.getD i 0 * r.getD i 0
  | [], _, acc, _ => by simp
  | a :: l, [], acc, h => by simp at h
  | a :: l, b :: r, acc, h => by
    rw [List.zip_cons_cons, List.foldl_cons, dot_eq_sum l r _ (by simpa using h), List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- **Two `eq_kernel`s' inner product** is `eq_eval`. -/
theorem sum_eqKernel_mul (a b : List E) (n : ℕ) (ha : a.length = n) (hb : b.length = n) :
    ∑ w ∈ range (2 ^ n), (UniStatement.eqKernel a).getD w 0 * (UniStatement.eqKernel b).getD w 0 =
      UniStatement.eqEval a b := by
  rw [Finset.sum_congr rfl fun w hw ↦ by
    rw [FlockSound.Uni.eqKernel_getD a (by rw [ha]; exact Finset.mem_range.mp hw),
      FlockSound.Uni.eqKernel_getD b (by rw [hb]; exact Finset.mem_range.mp hw), ha, hb],
    FlockSound.Uni.sum_range_eq_sum_cube n]
  simp only [FlockSound.Uni.cubeEq_cubeFin]
  rw [FlockSound.sum_eqP_mul_eqP, FlockSound.Uni.eqEval_eq a b ha hb]

/-- **The `C = I` claim's term**: the column weights against the row weights. -/
theorem sum_wCol_rowWeights (zSkip : E) (chi cp sl : List E) (hchi : 14 ≤ chi.length) (hcp : cp.length = 11)
    (hsl : sl.length = 64) :
    ∑ c ∈ range (2 ^ 17), KeccakFlock.Terminal.wCol cp sl c * (rowWeights zSkip chi)[c]! =
      UniStatement.eqEval ((chi.drop (packing - 3)).take (Keccak.logSize - packing)) cp *
        UniStatement.dot (UniStatement.Flock.rowLowWeights (some zSkip) (chi.take (packing - 3))).2 sl := by
  set ci := (chi.drop (packing - 3)).take (Keccak.logSize - packing)
  set rlw := (UniStatement.Flock.rowLowWeights (some zSkip) (chi.take (packing - 3))).2
  have hci : ci.length = 11 := by simp [ci, packing, Keccak.logSize]; omega
  have hrl : (chi.take (packing - 3)).length = 3 := by simp [packing]; omega
  have hrlw : rlw.length = 64 :=
    KeccakFlock.Core.rowLowWeights_length (by rw [hrl]; omega) (fun h ↦ by cases h)
  rw [show (2 : ℕ) ^ 17 = 2 ^ (6 + 11) from rfl, sum_range_two_pow_add 6 11]
  have hterm : ∀ o ∈ range (2 ^ 11), ∑ i ∈ range (2 ^ 6),
      KeccakFlock.Terminal.wCol cp sl (i + 2 ^ 6 * o) * (rowWeights zSkip chi)[i + 2 ^ 6 * o]! =
      (UniStatement.eqKernel ci).getD o 0 * (UniStatement.eqKernel cp).getD o 0 *
        ∑ i ∈ range 64, rlw.getD i 0 * sl.getD i 0 := by
    intro o ho
    have ho' := Finset.mem_range.mp ho
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [Array.getElem!_eq_getD, Pi1.Flock.default_E, rowWeights_getD zSkip chi (by omega) _ (by omega)]
    unfold KeccakFlock.Terminal.wCol KeccakFlock.Terminal.eRow
    rw [show (i + 2 ^ 6 * o) % 64 = i by omega, show (i + 2 ^ 6 * o) / 64 = o by omega]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_eqKernel_mul ci cp 11 hci hcp, UniStatement.dot,
    dot_eq_sum _ _ _ (by rw [hrlw, hsl]), hrlw, zero_add]

/-! ## `TermEq` -/

/-- **The structured terminal on the honest prover's tables** (`TermEq` at a zerocheck point of at least `14`
coordinates): the verifier's structured terminal against the slices is the prover's column marginal folded at the
lincheck's challenges against the table folded at them. -/
theorem termEq_len (zSkip alpha : E) (chi new : List E) (v : Array E) (hchi : 14 ≤ chi.length)
    (hnew : new.length = Keccak.logSize - packing) (hv : v.size = 2 ^ Keccak.logSize) :
    KeccakFlock.Terminal.structuredTerminal (some zSkip) (chi.take (packing - 3))
        ((chi.drop (packing - 3)).take (Keccak.logSize - packing)) new.reverse (new.foldl foldTop v).toList alpha =
      linSum (new.foldl foldTop (columnMarginal alpha (rowWeights zSkip chi))) (new.foldl foldTop v) := by
  have hn : new.length = 11 := hnew
  set sl := (new.foldl foldTop v).toList with hsldef
  have hrl : (chi.take (packing - 3)).length = 3 := by simp [packing]; omega
  have hci : ((chi.drop (packing - 3)).take (Keccak.logSize - packing)).length = 11 := by
    simp [packing, Keccak.logSize]; omega
  have hcp : new.reverse.length = 11 := by rw [List.length_reverse, hn]
  have hsl : sl.length = 64 := by
    rw [hsldef, Array.length_toList, foldTops_size, hv, hn]; rfl
  rw [KeccakFlock.Core.structuredTerminal_eq_bilinear _ _ _ _ _ _ (by omega) (fun h ↦ by cases h) hci hcp,
    columnMarginal_eq, linSum_folds new hn _ v (by rw [marginalN_size]; rfl),
    show (2 : ℕ) ^ Keccak.logSize = 2 ^ 17 from rfl, sum_marginal, bilinear_rows,
    sum_wCol_rowWeights zSkip chi new.reverse sl hchi hcp hsl, KeccakFlock.Core.eqEval_constantBits _ hcp]
  have hW64 : KeccakFlock.Terminal.wCol new.reverse sl 64 = sl.getD 0 0 * (UniStatement.eqKernel new.reverse).getD 1 0 :=
    rfl
  have hrows : ∀ s ∈ range (2 ^ 17), KeccakFlock.Terminal.eRow (some zSkip) (chi.take (packing - 3))
      ((chi.drop (packing - 3)).take (Keccak.logSize - packing)) s *
        (((rowA s).map (KeccakFlock.Terminal.wCol new.reverse sl)).sum +
          alpha * ((rowB s).map (KeccakFlock.Terminal.wCol new.reverse sl)).sum) =
      (rowWeights zSkip chi)[s]! * (((rowA s).map (KeccakFlock.Terminal.wCol new.reverse sl)).sum +
          alpha * ((rowB s).map (KeccakFlock.Terminal.wCol new.reverse sl)).sum) := fun s hs ↦ by
    rw [Array.getElem!_eq_getD, Pi1.Flock.default_E, rowWeights_getD zSkip chi (by omega) s (Finset.mem_range.mp hs)]
  rw [Finset.sum_congr rfl hrows, hW64]
  ring

/-- **`TermEq` at zerocheck points of at least `14` coordinates** (the honest run's are `14 + κ`), proved
(`termEqL_holds`). -/
def TermEqL : Prop :=
  ∀ (zSkip alpha : E) (chi new : List E) (v : Array E), 14 ≤ chi.length → new.length = Keccak.logSize - packing →
    v.size = 2 ^ Keccak.logSize →
    KeccakFlock.Terminal.structuredTerminal (some zSkip) (chi.take (packing - 3))
        ((chi.drop (packing - 3)).take (Keccak.logSize - packing)) new.reverse (new.foldl foldTop v).toList alpha =
      linSum (new.foldl foldTop (columnMarginal alpha (rowWeights zSkip chi))) (new.foldl foldTop v)

/-- `TermEqL` holds. -/
theorem termEqL_holds : TermEqL := fun zSkip alpha chi new v hchi hnew hv ↦ termEq_len zSkip alpha chi new v hchi hnew hv

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.termEq_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.termEq_len

/-- info: 'Pi1.Complete.FlockCore.termEqL_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.termEqL_holds
