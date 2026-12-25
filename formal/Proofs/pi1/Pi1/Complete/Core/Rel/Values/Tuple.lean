-- New here: the bytecode tuple's relation at `t` holds on the honest setup; the main relations and `C2`'s values.
module

public import Pi1.Complete.Core.Rel.Values.Main
public import Pi1.Stack.Basis
public import Pi1.Complete.Core.Rel.Heap.Layout

/-!
# The bytecode tuple's relation at `t`

The setup's tuple block interleaves the sixteen slots (word `s + 16 k` the `k`-th basis-`B` coefficient of slot `s`,
`Pi1.Stack.setupBlock_tuple`), so its multilinear at `α ++ w` (`α` of four coordinates) is
`Σ_s eq(α, s) · slot_s(w)` (`mleE_append`, `fold_low`), each slot's multilinear the prover's `slotAt s`. Slot `2` is
zero (`tupleSlot`), so this is the prover's pull fingerprint less its known part: **`tuple_holds`**.

With it every main relation but the constraint relation holds (**`mainRels_holds'`**), and `C2`'s values read back
as `heapRelationsE` states them: the heap's (**`heapValue_rel`**) and the constraint quotient's chunks'
(**`constraintChunks_rel`**).
-/

@[expose] public section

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
  | nil => intro s hs; simp only [List.length_nil, pow_zero, Order.lt_one_iff] at hs; subst hs; simp [eqTableE]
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

theorem size_foldl_foldE : ∀ (p : List E) (c : Array E), (p.foldl foldE c).size = c.size / 2 ^ p.length
  | [], c => by simp
  | a :: p, c => by
    rw [List.foldl_cons, size_foldl_foldE p, foldE, Array.size_ofFn, List.length_cons, pow_succ,
      Nat.div_div_eq_div_mul, mul_comm]

/-! ## The setup's tuple block -/

section Setup

variable (shape : Shape) (hlm : shape.logMemory ≤ shape.logBytecode + 4)
include hlm

/-- The setup's layout: the bytecode tuple, then the address column. -/
theorem setupLayout_gen : StackLayout.new (setupColumns shape) =
    ⟨max (log2Ceil (max (0 + 2 ^ (shape.logBytecode + 4) + 2 ^ shape.logMemory) 2)) minVariables,
      [(.bytecodeTuple, 0, shape.logBytecode + 4, 0), (.address, 0, shape.logMemory, 0 + 2 ^ (shape.logBytecode + 4))]⟩ :=
  stackLayout_two _ _ hlm

/-- The setup's bytecode tuple is one limb at offset `0`. -/
theorem setup_tupleLimbs : (StackLayout.new (setupColumns shape)).limbs .bytecodeTuple =
    [(0, shape.logBytecode + 4, 0)] := by
  rw [setupLayout_gen shape hlm]
  rfl

/-- The setup's address column is one limb after the bytecode tuple. -/
theorem setup_addressLimbs : (StackLayout.new (setupColumns shape)).limbs .address =
    [(0, shape.logMemory, 2 ^ (shape.logBytecode + 4))] := by
  rw [setupLayout_gen shape hlm]
  simp [StackLayout.limbs]

theorem setup_fits : 2 ^ (shape.logBytecode + 4) ≤ 2 ^ (setupShape shape).n := by
  unfold setupShape
  rw [setupLayout_gen shape hlm]
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  refine le_trans ?_ (Pi1.le_pow_log2Ceil _)
  have h : 2 ^ (shape.logBytecode + 4) ≤ 0 + 2 ^ (shape.logBytecode + 4) + 2 ^ shape.logMemory := by
    rw [Nat.zero_add]
    exact Nat.le_add_right _ _
  exact le_trans h (le_max_left _ _)

/-- The setup's slot `s`'s basis-`B` coefficients. -/
def slotB (program : Spec.KeccakVm.Program) (s : Nat) : Array K :=
  bCoefficients shape.logBytecode (Array.ofFn (n := 2 ^ shape.logBytecode) fun i ↦ tupleSlot program s i.val)

/-- **The setup's tuple block**, at any shape whose memory is at most sixteen times its bytecode. -/
theorem setupTuple_block (program : Spec.KeccakVm.Program) :
    (setupWords program shape).toArray.extract 0 (0 + 2 ^ (shape.logBytecode + 4)) =
      Array.ofFn (n := 2 ^ (shape.logBytecode + 4)) fun j ↦
        (slotB shape program (j.val % 16)).getD (j.val / 16) 0 := by
  have hfit := setup_fits shape hlm
  refine Array.ext (by simp; omega) fun j h1 h2 ↦ ?_
  have hj : j < 2 ^ (shape.logBytecode + 4) := by simpa using h2
  have hj' : j < 2 ^ (setupShape shape).n := lt_of_lt_of_le hj hfit
  simp only [Array.getElem_extract, Nat.zero_add, Array.getElem_ofFn, Vector.getElem_toArray]
  unfold setupWords
  simp only [Vector.getElem_ofFn]
  rw [setup_tupleLimbs shape hlm, setup_addressLimbs shape hlm]
  simp only [List.headD_cons, Nat.zero_le, Nat.zero_add, hj, and_self, ↓reduceIte, Nat.sub_zero]
  have h16 : j % 16 < 16 := Nat.mod_lt _ (by norm_num)
  simp [Array.getD_eq_getD_getElem?, h16, slotB]

end Setup

/-! ## Zero slots -/

theorem stageF_zero {M : Type} [CommRing M] [Algebra K M] (fwd : Bool) (lam : Nat → K) (k : Nat) :
    Base.Ntt.stageF fwd lam k (fun _ ↦ (0 : M)) = fun _ ↦ 0 := by
  funext p
  unfold Base.Ntt.stageF
  split_ifs <;> simp

theorem coefficientsF_zero (lamOf : Nat → Nat → K) (m : Nat) :
    Base.Ntt.coefficientsF lamOf m (fun _ ↦ (0 : K)) = fun _ ↦ 0 := by
  unfold Base.Ntt.coefficientsF
  generalize List.range m = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldl_cons, stageF_zero]
    exact ih

theorem ssStage_zero (n : Nat) (l : Nat) : ssStage (Array.replicate n (0 : K)) l = Array.replicate n 0 := by
  refine Array.ext (by simp [ssStage]) fun k h1 h2 ↦ ?_
  simp [ssStage, Array.getD_eq_getD_getElem?]
  split_ifs <;> simp [Array.getElem?_replicate] <;> split_ifs <;> simp

/-- **The basis-`B` coefficients of zeros are zeros.** -/
theorem bCoefficients_zero (m : Nat) :
    bCoefficients m (Array.ofFn (n := 2 ^ m) fun _ ↦ (0 : K)) = Array.replicate (2 ^ m) 0 := by
  have hc : Spec.Pi1.novelCoefficients m (Array.ofFn (n := 2 ^ m) fun _ ↦ (0 : K)) = Array.replicate (2 ^ m) 0 := by
    refine Array.ext (by simp [Spec.Pi1.novelCoefficients, Base.Ntt.coefficients_size]) fun p h1 _ ↦ ?_
    have hp : p < 2 ^ m := by
      simpa [Spec.Pi1.novelCoefficients, Base.Ntt.coefficients_size] using h1
    have := Base.Ntt.coefficients_getD_K' m 0 (Array.ofFn (n := 2 ^ m) fun _ ↦ (0 : K)) (by simp) p hp
    have hz : (fun i ↦ (Array.ofFn (n := 2 ^ m) fun _ ↦ (0 : K)).getD i 0) = fun _ ↦ 0 := by
      funext i
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
      split_ifs <;> rfl
    rw [hz, coefficientsF_zero] at this
    rw [Array.getElem_replicate]
    have h1' : p < (Membership.coefficients m 0 (Array.ofFn (n := 2 ^ m) fun _ ↦ (0 : K))).size := h1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1', Option.getD_some] at this
    exact this
  rw [Spec.Pi1.bCoefficients, hc, subsetSums_eq]
  generalize List.range m = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldl_cons, ssStage_zero]
    exact ih

theorem slotB_two (shape : Shape) (program : Spec.KeccakVm.Program) (k : Nat) :
    (slotB shape program 2).getD k 0 = 0 := by
  have h : (Array.ofFn (n := 2 ^ shape.logBytecode) fun i ↦ tupleSlot program 2 i.val) =
      Array.ofFn (n := 2 ^ shape.logBytecode) fun _ ↦ (0 : K) := by
    congr 1
  rw [slotB, h, bCoefficients_zero]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> rfl

/-! ## The tuple's relation -/

theorem mleE_append (c : Array E) (p q : List E) : mleE c (p ++ q) = mleE (p.foldl foldE c) q := by
  unfold mleE
  rw [List.foldl_append]

theorem mleE_zero (pts : List E) (c : Array E) (hc : c.size = 2 ^ pts.length) (h0 : ∀ k, c.getD k 0 = 0) :
    mleE c pts = 0 := by
  rw [mleE_eq pts c hc]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [h0, zero_mul]

theorem foldl_skip_two (f : Nat → E) (hf : f 2 = 0) : ∀ (n : Nat) (a : E),
    (List.range n).foldl (fun acc s ↦ if s = 2 then acc else acc + f s) a = a + ∑ s ∈ Finset.range n, f s
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_skip_two f hf n a,
      Finset.sum_range_succ]
    split_ifs with h
    · subst h
      rw [hf, add_zero]
    · ring

section Tuple

variable (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (alphas : List E) (beta : E)

/-- The bytecode's pull fingerprint the prover sends (`sevenOf`'s fifth value), as it computes it. -/
def bytecodePullOf (shape : Shape) (c1 setup : Array K) (alphas : List E) (beta : E) (w : List E) : E :=
  let weights := eqTableE alphas
  let c1Layout := StackLayout.new (c1Columns shape)
  let setupLayout := StackLayout.new (setupColumns shape)
  let finalAt := mleB (stackK c1Layout c1 .bytecodeFinal) w
  let tuple := stackK setupLayout setup .bytecodeTuple
  let lb := shape.logBytecode
  let slotAt := fun s ↦ mleB (Array.ofFn (n := 2 ^ lb) fun k ↦ tuple.getD (s + 16 * k.val) 0) w
  (List.range 16).foldl (fun acc s ↦
    if s = 2 then acc else acc + weights.getD s 0 * slotAt s) (beta + weights.getD 2 0 * finalAt)

theorem sevenOf_getD4 (shape : Shape) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta : E)
    (w : List E) : (sevenOf shape c1 setup c2 alphas beta w).getD 4 0 =
      bytecodePullOf shape c1 setup alphas beta w := by
  unfold sevenOf bytecodePullOf
  dsimp only
  simp only [List.getD_cons_succ, List.getD_cons_zero]

theorem sevenOf_getD3 (shape : Shape) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta : E)
    (w : List E) : (sevenOf shape c1 setup c2 alphas beta w).getD 3 0 = bytecodeFinalAt shape c1 w := by
  unfold sevenOf
  dsimp only
  rfl

/-- **Slot `s` of the setup's bytecode tuple column**: its value at each bytecode row `k`, word `s + 16k` of the
column. -/
def setupTupleSlot (shape : Shape) (setup : Array K) (s : ℕ) : Array K :=
  Array.ofFn (n := 2 ^ shape.logBytecode) fun k ↦
    (stackK (StackLayout.new (setupColumns shape)) setup .bytecodeTuple).getD (s + 16 * k.val) 0

/-- A tuple slot's multilinear at `w` reads `w`'s first `log_bytecode` coordinates. -/
theorem mleB_setupTupleSlot (shape : Shape) (setup : Array K) (s : ℕ) (w : List E) :
    mleB (setupTupleSlot shape setup s) w = mleE ((setupTupleSlot shape setup s).map ofK) (w.take shape.logBytecode) := by
  rw [mleB_eq, setupTupleSlot, Array.size_ofFn, log2Ceil_pow]

/-- On the honest setup, slot `s` at row `k` is word `s + 16k` of the setup's tuple block. -/
theorem setupTupleSlot_getD (hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4) (s k : ℕ)
    (hk : k < 2 ^ trace.shape.logBytecode) :
    ((setupTupleSlot trace.shape (setupOf trace program) s).map ofK).getD k 0 =
      ofK (((setupOf trace program).extract 0 (0 + 2 ^ (trace.shape.logBytecode + 4))).getD (s + 16 * k) 0) := by
  have hstack : stackK (StackLayout.new (setupColumns trace.shape)) (setupOf trace program) .bytecodeTuple =
      (setupOf trace program).extract 0 (0 + 2 ^ (trace.shape.logBytecode + 4)) := by
    unfold stackK
    rw [setup_tupleLimbs trace.shape hlm]
    rfl
  rw [setupTupleSlot, ← hstack]
  simp [Array.getD_eq_getD_getElem?, hk]

/-- **Slot `2` of the honest setup's tuple column is zero**, so its multilinear vanishes. -/
theorem setupTupleSlot_two (hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4) (w : List E)
    (hw : trace.shape.logBytecode ≤ w.length) : mleB (setupTupleSlot trace.shape (setupOf trace program) 2) w = 0 := by
  set lb := trace.shape.logBytecode with hlb
  have hTe : (setupOf trace program).extract 0 (0 + 2 ^ (lb + 4)) =
      Array.ofFn (n := 2 ^ (lb + 4)) fun j ↦ (slotB trace.shape program (j.val % 16)).getD (j.val / 16) 0 :=
    setupTuple_block trace.shape hlm program
  have hsz : ((setupTupleSlot trace.shape (setupOf trace program) 2).map ofK).size = 2 ^ (w.take lb).length := by
    rw [setupTupleSlot, Array.size_map, Array.size_ofFn, List.length_take]
    congr 1
    omega
  rw [mleB_setupTupleSlot]
  refine mleE_zero _ _ hsz fun k ↦ ?_
  by_cases hk : k < 2 ^ lb
  · rw [setupTupleSlot_getD trace program hlm 2 k hk]
    have hlt : 2 + 16 * k < 2 ^ (lb + 4) := by rw [pow_add]; omega
    rw [hTe]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
    have hmod : (2 + 16 * k) % 16 = 2 := by omega
    rw [hmod, ← Array.getD_eq_getD_getElem?, slotB_two, ofK_zero]
  · have hk' : ((setupTupleSlot trace.shape (setupOf trace program) 2).map ofK).size ≤ k := by
      rw [hsz, List.length_take]
      have : min lb w.length = lb := by omega
      rw [this]
      omega
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hk']

/-- **The tuple column's multilinear at `α ++ w`** is `Σ_s eq(α, s) slot_s(w)`, the setup's tuple block folded
over `α`'s four coordinates. -/
theorem tupleColumn_eq (hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4) (hα : alphas.length = 4)
    (w : List E) (hw : trace.shape.logBytecode ≤ w.length) :
    columnAt (hst trace program c2 (Column.bytecodeTuple).commitment) .bytecodeTuple
        (alphas ++ w.take trace.shape.logBytecode) =
      ∑ s ∈ Finset.range 16, (eqTableE alphas).getD s 0 * mleB (setupTupleSlot trace.shape (setupOf trace program) s) w := by
  set lb := trace.shape.logBytecode with hlb
  set T := (setupOf trace program).extract 0 (0 + 2 ^ (lb + 4)) with hT
  have hTe : T = Array.ofFn (n := 2 ^ (lb + 4)) fun j ↦ (slotB trace.shape program (j.val % 16)).getD (j.val / 16) 0 :=
    setupTuple_block trace.shape hlm program
  have hTsize : T.size = 2 ^ (lb + 4) := by rw [hTe, Array.size_ofFn]
  have hlimbs := setup_tupleLimbs trace.shape hlm
  have htl : (w.take lb).length = lb := by rw [List.length_take]; omega
  have hslotSize : ∀ s, ((setupTupleSlot trace.shape (setupOf trace program) s).map ofK).size = 2 ^ (w.take lb).length :=
    fun s ↦ by rw [setupTupleSlot, Array.size_map, Array.size_ofFn, htl]
  show mleLimbs (StackLayout.new (setupColumns trace.shape)) (setupOf trace program) .bytecodeTuple
    (alphas ++ w.take lb) = _
  rw [mleLimbs_eq, limbValue_none _ _ _ _ 1 (by rw [hlimbs]; rfl), limbValue_none _ _ _ _ 2 (by rw [hlimbs]; rfl),
    mul_zero, mul_zero, add_zero, add_zero]
  have hl0 : limbValue (StackLayout.new (setupColumns trace.shape)) (setupOf trace program) .bytecodeTuple
      (alphas ++ w.take lb) 0 = mleB T (alphas ++ w.take lb) := by
    unfold limbValue
    rw [hlimbs]
    rfl
  have hlen : (alphas ++ w.take lb).length = lb + 4 := by
    rw [List.length_append, hα, htl]; omega
  rw [hl0, mleB_eq, hTsize, log2Ceil_pow, List.take_of_length_le (by rw [hlen]), mleE_append]
  have hsz : (T.map ofK).size = 2 ^ (alphas.length + lb) := by rw [Array.size_map, hTsize, hα]; ring_nf
  have hfold : alphas.foldl foldE (T.map ofK) = Array.ofFn (n := 2 ^ (w.take lb).length) fun k ↦
      ∑ s ∈ Finset.range 16, (eqTableE alphas).getD s 0 *
        ((setupTupleSlot trace.shape (setupOf trace program) s).map ofK).getD k.val 0 := by
    refine Array.ext ?_ fun k h1 h2 ↦ ?_
    · rw [size_foldl_foldE, Array.size_map, hTsize, Array.size_ofFn, hα, htl, pow_add,
        Nat.mul_div_cancel _ (by norm_num)]
    · have hk : k < 2 ^ lb := by simpa [htl] using h2
      have hfl := fold_low alphas lb (T.map ofK) hsz k hk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at hfl
      rw [hfl, Array.getElem_ofFn]
      refine Finset.sum_congr (by rw [hα]; rfl) fun s hs ↦ ?_
      have hs' : s < 16 := Finset.mem_range.mp hs
      rw [← eqTableE_getD alphas s (by rw [hα]; exact hs'), setupTupleSlot_getD trace program hlm s k hk, hα]
      congr 1
      rw [show (2 : ℕ) ^ 4 * k = 16 * k by norm_num, Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getD_eq_getD_getElem?]
      rcases T[s + 16 * k]? with _ | x <;> simp
  rw [hfold, mleE_combo (w.take lb) 16 (fun s ↦ (eqTableE alphas).getD s 0)
    (fun s ↦ (setupTupleSlot trace.shape (setupOf trace program) s).map ofK) (fun s _ ↦ hslotSize s)]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [mleB_setupTupleSlot]

/-- **The bytecode tuple's relation holds** on the honest setup: its multilinear at `α ++ w` is `Σ_s eq(α, s)
slot_s(w)`, slot `2` zero, the prover's pull fingerprint less its known part. At a shape whose memory is at most
sixteen times its bytecode, `α` of four coordinates and at least `log_bytecode` digits. -/
theorem tuple_holds (hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4) (hα : alphas.length = 4)
    (w : List E) (hw : trace.shape.logBytecode ≤ w.length) :
    RelationHolds (hst trace program c2)
      (tupleRel trace alphas beta w (sevenOf trace.shape (c1Of trace) (setupOf trace program) c2 alphas beta w)) := by
  have hslot2 := setupTupleSlot_two trace program hlm w hw
  unfold RelationHolds tupleRel
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [termValue_term _ _ (fun _ h ↦ by cases h), one_mul, tupleColumn_eq trace program c2 alphas hlm hα w hw,
    getElem!_toList, uniEqKernel_eq]
  have hpull : bytecodePullOf trace.shape (c1Of trace) (setupOf trace program) alphas beta w =
      (List.range 16).foldl (fun acc s ↦ if s = 2 then acc else
        acc + (eqTableE alphas).getD s 0 * mleB (setupTupleSlot trace.shape (setupOf trace program) s) w)
        (beta + (eqTableE alphas).getD 2 0 * bytecodeFinalAt trace.shape (c1Of trace) w) := by
    unfold bytecodePullOf
    dsimp only
    rfl
  rw [sevenOf_getD4, sevenOf_getD3, hpull, foldl_skip_two (fun s ↦ (eqTableE alphas).getD s 0 *
    mleB (setupTupleSlot trace.shape (setupOf trace program) s) w) (by simp only [hslot2, mul_zero]) 16]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination (-(beta + (eqTableE alphas).getD 2 0 * bytecodeFinalAt trace.shape (c1Of trace) w)) * h2

end Tuple

/-! ## Every main relation but the constraint relation -/

/-- **Every main relation at `t` holds on the honest stacks but the constraint relation** (the constraint quotient's
identity): `mainRels_holds` with the bytecode tuple's relation (`tuple_holds`). Given the evaluated `flushesAgree`,
`α` of four coordinates, and two facts of the shape (the memory at most sixteen times the bytecode, at least
`log_bytecode` digits of `t`), which hold at the reference shapes. -/
theorem mainRels_holds' (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (alphas : List E)
    (beta gamma t : E) (hFA : flushesAgree = true) (hα : alphas.length = 4)
    (hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4)
    (hw : trace.shape.logBytecode ≤ (digitsAt trace.shape t).length) :
    let w := digitsAt trace.shape t
    let weights := (UniStatement.eqKernel alphas).toList
    let vals := valuesAt trace (c1Of trace) (setupOf trace program) c2 alphas beta t
    let m := mainRelsE trace.shape (publicWords trace.publicInput) alphas weights beta gamma t w vals
    ∀ r ∈ m.relations, RelationHolds (hst trace program c2) r ∨
      r = constraintRelationE trace.shape m.parts (publicWords trace.publicInput) gamma t w
        ((seven trace program c2 alphas beta t).getD 6 0) := by
  intro w weights vals m r hr
  rcases mainRels_holds trace program c2 alphas beta gamma t hFA hα r hr with h | h | h
  · exact Or.inl h
  · subst h
    exact Or.inl (tuple_holds trace program c2 alphas beta hlm hα _ hw)
  · exact Or.inr h

/-! ## `C2`'s values in `heapRelationsE`'s form -/

/-- Entry `5` of `sevenOf` is the heap column's value. -/
theorem sevenOf_getD5 (shape : Shape) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta : E)
    (w : List E) : (sevenOf shape c1 setup c2 alphas beta w).getD 5 0 =
      mleLimbs (c2.layout shape) c2.words .heap w := by
  unfold sevenOf
  dsimp only
  simp only [List.getD_cons_succ, List.getD_cons_zero]

/-- Entry `6` of `sevenOf` is the constraint quotient's chunk sum. -/
theorem sevenOf_getD6 (shape : Shape) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta : E)
    (w : List E) : (sevenOf shape c1 setup c2 alphas beta w).getD 6 0 =
      (chunkSum (c2.layout shape) c2.words w c2.constraintChunks.zipIdx (0, 1)).1 := by
  unfold sevenOf chunkSum
  dsimp only
  simp only [List.getD_cons_succ, List.getD_cons_zero]

/-- **The heap's value read back**, as `heapRelationsE` states it (`m.heapValue` the sixth value after the
tables'). -/
theorem heapValue_rel (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (alphas : List E)
    (beta t : E) :
    RelationHolds (hst trace program c2)
      ⟨[term .heap ((digitsAt trace.shape t).take trace.shape.heap.h) 1],
        (seven trace program c2 alphas beta t).getD 5 0⟩ := by
  rw [seven, sevenOf_getD5]
  exact heapValue_holds trace program c2 _

/-- **The constraint quotient's chunks' value read back**, as `heapRelationsE` states it (at the verifier's chunk
sizes, which `C2` was made with). -/
theorem constraintChunks_rel (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (alphas : List E)
    (beta t : E) (hcc : c2.constraintChunks = chunks (constraintCount trace.shape)) :
    RelationHolds (hst trace program c2)
      ⟨quotientTermsE .constraintQuotient (chunks (constraintCount trace.shape)) (digitsAt trace.shape t) 1,
        (seven trace program c2 alphas beta t).getD 6 0⟩ := by
  rw [seven, sevenOf_getD6, ← hcc]
  exact constraintChunks_holds trace program c2 _

end Pi1.Complete.Core.Values

end

/-- info: 'Pi1.Complete.Core.Values.eqTableE_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.eqTableE_getD

/-- info: 'Pi1.Complete.Core.Values.fold_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.fold_low

/-- info: 'Pi1.Complete.Core.Values.mleE_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.mleE_combo

/-- info: 'Pi1.Complete.Core.Values.setupTuple_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.setupTuple_block

/-- info: 'Pi1.Complete.Core.Values.slotB_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.slotB_two

/-- info: 'Pi1.Complete.Core.Values.tuple_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.tuple_holds

/-- info: 'Pi1.Complete.Core.Values.mainRels_holds'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.mainRels_holds'

/-- info: 'Pi1.Complete.Core.Values.heapValue_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.heapValue_rel

/-- info: 'Pi1.Complete.Core.Values.constraintChunks_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.constraintChunks_rel
