-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.MainLeaf

@[expose] public section

/-!
# The identities as polynomials give the heap

**`hdOf_sat`**: where every identity of `polys D s c1 ch fd c2` is the zero polynomial, the heap read off `C1`
(`hdOf`) holds at `(α, β) = ((c, c², c⁴, c⁸), β)`, with `T` the committed heap at the points (`heapT`): the tree from
`treeP` (`tree_of_treeP`), the root from `rootP`, and every block's leaves from its `blockP` at `ω_k`, `k < 2^r`, laid
end to end from the first leaf (`HeapGood`): a table's rows by the padded leaf (`active_of_leaf`, `padding_of_leaf`,
the active rows' vanishing polynomial `zActP_eval_eq_zero_iff`), the memory's and the bytecode's cells by their pair
identity, an unused block's leaves `1`. The bytecode's pull reads the setup's tuple at `(α, ω_x)`
(`suP_tuple_eval`: `Σ_s eq(α, s) · slot_s(x)`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack Pi1.Sound.Code Finset Polynomial
open Lv42.Protocol (Side)

/-! ## The heap's blocks -/

/-- Blocks laid end to end and aligned: each starts at a multiple of its size, inside `[o, o + total)`. -/
theorem laidFrom_mem : ∀ (bs : List Block) (o : ℕ), laidFrom o bs = true → ∀ b ∈ bs,
    2 ^ b.r ∣ b.position ∧ o ≤ b.position ∧ b.position + 2 ^ b.r ≤ o + (bs.map fun b ↦ 2 ^ b.r).sum
  | [], _, _, _, hb => absurd hb List.not_mem_nil
  | b :: bs, o, h, b', hb => by
    simp only [laidFrom, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hp, hal⟩, hrest⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨hp ▸ Nat.dvd_of_mod_eq_zero hal, by omega, ?_⟩
      simp only [List.map_cons, List.sum_cons]; omega
    · obtain ⟨h1, h2, h3⟩ := laidFrom_mem bs _ hrest b' hb
      refine ⟨h1, by omega, ?_⟩
      simp only [List.map_cons, List.sum_cons]; omega

theorem leavesHold_of (D : Dep) (counts : List ℕ) (c : Stk) {fp : Vector K 16 → E} {T : ℕ → E} :
    ∀ (bs : List Block) (o : ℕ), laidFrom o bs = true →
      (∀ b ∈ bs, (blockOfK D counts c b).Holds fp T b.position) →
        Heap.LeavesHold fp T o (bs.map (blockOfK D counts c))
  | [], _, _, _ => trivial
  | b :: bs, o, h, hb => by
    simp only [laidFrom, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hp, -⟩, hrest⟩ := h
    refine ⟨hp ▸ hb b List.mem_cons_self, ?_⟩
    rw [Heap.LeafBlock.size, size_blockOfK]
    exact leavesHold_of D counts c bs _ hrest fun b' hb' ↦ hb b' (List.mem_cons_of_mem _ hb')

/-- A block's kind fixes its size. -/
theorem block_kind {S : Shape} (hg : HeapGood S) {b : Block} (hb : b ∈ S.heap.blocks) :
    (b.leaves = .memory → b.r = S.logMemory) ∧ (b.leaves = .bytecode → b.r = S.logBytecode) ∧
      ∀ t, b.leaves = .table t → t < 6 ∧ b.r = S.heights.getD t 0 := by
  have hmem : ∀ L, b.leaves = L → L ≠ .unused → (L, b.r) ∈ shapeKinds S := by
    intro L hL hu
    refine hg.kinds.mem_iff.mp ?_
    unfold blockKinds
    exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simp [hL, hu]⟩, by rw [hL]⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun t h ↦ ?_⟩
  · have := hmem _ h (by decide)
    simp only [shapeKinds, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.mem_cons,
      Prod.mk.injEq, true_and, reduceCtorEq, false_and, List.mem_map, List.mem_range, and_false, exists_const,
      or_self, or_false] at this
    exact this
  · have := hmem _ h (by decide)
    simp only [shapeKinds, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.mem_cons,
      Prod.mk.injEq, reduceCtorEq, false_and, true_and, List.mem_map, List.mem_range, and_false, exists_const,
      or_false, false_or] at this
    exact this
  · have := hmem _ h (by simp)
    unfold shapeKinds at this
    rcases List.mem_append.mp this with h1 | h1
    · simp at h1
    · obtain ⟨t', ht', he⟩ := List.mem_map.mp h1
      simp only [Prod.mk.injEq, Leaves.table.injEq] at he
      obtain ⟨rfl, hr⟩ := he
      exact ⟨List.mem_range.mp ht', hr.symm⟩

/-! ## The setup's tuple at `(α, ω_x)` -/

theorem sum_range_split (f : ℕ → E) (a : ℕ) : ∀ m : ℕ,
    ∑ x ∈ range (2 ^ a * m), f x = ∑ u ∈ range m, ∑ s ∈ range (2 ^ a), f (s + 2 ^ a * u)
  | 0 => by rw [Nat.mul_zero, Finset.sum_range_zero, Finset.sum_range_zero]
  | m + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_split f a m, Finset.sum_range_succ]
    exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ by rw [add_comm])

theorem testBit_low_add {s u k a : ℕ} (hs : s < 2 ^ a) (hk : k < a) : (s + 2 ^ a * u).testBit k = s.testBit k := by
  have h1 := Nat.testBit_mod_two_pow (s + 2 ^ a * u) a k
  have h2 : (s + 2 ^ a * u) % 2 ^ a = s := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  rw [h2] at h1
  simp [hk] at h1
  exact h1.symm

theorem testBit_high_add {s u k a : ℕ} (hs : s < 2 ^ a) : (s + 2 ^ a * u).testBit (a + k) = u.testBit k := by
  have h := Nat.testBit_div_two_pow (s + 2 ^ a * u) k (n := a)
  rw [show (s + 2 ^ a * u) / 2 ^ a = u by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt hs, zero_add]] at h
  rw [add_comm a k, h]

/-- **`eq` on a split point**: `eq(p ++ q, s + 2^a u) = eq(p, s) eq(q, u)`. -/
theorem cubeEq_split (p q : List E) (hp : p.length = 4) (b : ℕ) {s u : ℕ} (hs : s < 2 ^ 4) :
    cubeEq (p ++ q) (4 + b) (s + 2 ^ 4 * u) = cubeEq p 4 s * cubeEq q b u := by
  unfold cubeEq
  rw [Finset.prod_range_add]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [testBit_low_add hs hk', List.getD_append _ _ _ _ (by omega)]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [testBit_high_add hs, List.getD_append_right _ _ _ _ (by omega), hp, Nat.add_sub_cancel_left]

/-- **The setup's tuple at `(α, ω_x)`**: `Σ_s eq(α, s) · slot_s(x)`, `α = (c, c², c⁴, c⁸)`. -/
theorem suP_tuple_eval (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) (c : E) {x : ℕ}
    (hx : x < 2 ^ D.shape.logBytecode) :
    (suP D.shape (setupStk D) .bytecodeTuple
        (fun l ↦ if l < 4 then C ((squaresE c 4).getD l 0) else digitP (l - 4))).eval (pointE x) =
      ∑ s : Fin 16, (weightsOf c).getD s.val 0 * ofK (tupleSlot D.program s.val x) := by
  obtain ⟨off, hl, hin⟩ := limbs_single _ _ _ (setupFilter_tuple D.shape)
  set lb := D.shape.logBytecode with hlbdef
  have hlb : lb ≤ 27 := (smallShape_of hs).2.2.1
  have hx32 : x < 2 ^ 32 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  set α := squaresE c 4
  have hα : α.length = 4 := length_squaresE c 4
  set dig := (List.range lb).map fun l ↦ pointE (x >>> l)
  unfold suP colPoly
  rw [layoutOf_setup, show setupLayout D.shape = StackLayout.new (setupColumns D.shape) from rfl, hl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, limbScale, ite_true, map_one,
    one_mul]
  rw [eval_mlP _ (lb + 4) _ (pointE x) (α ++ dig) (fun l hl ↦ by
    split_ifs with h4
    · rw [eval_C, List.getD_append _ _ _ _ (by omega)]
    · rw [eval_digitP_pointE _ hx32, List.getD_append_right _ _ _ _ (by omega), hα,
        getD_map_range (fun l ↦ pointE (x >>> l)) (by omega)])]
  -- the block's words
  have hblock : ∀ y < 2 ^ (lb + 4), stE (setupStk D) (StackLayout.new (setupColumns D.shape)).vars (off + y) =
      ofK ((bCoefficients lb (Array.ofFn (n := 2 ^ lb) fun i ↦ tupleSlot D.program (y % 16) i.val)).getD (y / 16) 0) := by
    intro y hy
    unfold stE
    simp only [show off + y < 2 ^ (StackLayout.new (setupColumns D.shape)).vars by omega, ↓reduceIte]
    congr 1
    have hb := setupBlock_tuple D.program hs
    have e1 : c1Block (setupLayout D.shape) (setupStk D) .bytecodeTuple =
        Array.ofFn (n := 2 ^ (lb + 4)) fun i ↦ setupStk D (off + i.val) := by
      unfold c1Block; rw [show setupLayout D.shape = StackLayout.new (setupColumns D.shape) from rfl, hl]
    rw [← setupStk_eq, e1] at hb
    have h2 := congrArg (fun a : Array K ↦ a.getD y 0) hb
    have hy' : y < 2 ^ (D.shape.logBytecode + 4) := hy
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hy, hy', ↓reduceDIte, Option.getD_some] at h2
    rw [h2, Array.getD_eq_getD_getElem?]
  rw [show 2 ^ (lb + 4) = 2 ^ 4 * 2 ^ lb by rw [pow_add, mul_comm], sum_range_split _ 4 (2 ^ lb)]
  rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun s hs' ↦ by
    rw [show lb + 4 = 4 + lb by omega, cubeEq_split α dig hα lb (Finset.mem_range.mp hs'),
      hblock _ (by have := Finset.mem_range.mp hu; have := Finset.mem_range.mp hs'; rw [pow_add]; nlinarith)]]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmod : ∀ u, (s.val + 2 ^ 4 * u) % 16 = s.val := fun u ↦ by have := s.isLt; omega
  have hdiv : ∀ u, (s.val + 2 ^ 4 * u) / 16 = u := fun u ↦ by have := s.isLt; omega
  simp only [hmod, hdiv]
  have hw : (weightsOf c).getD s.val 0 = cubeEq α 4 s.val := by
    have e : (UniStatement.eqKernel α).toList.getD s 0 = (UniStatement.eqKernel α).getD s 0 := by
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
    rw [weightsOf, e, FlockSound.Uni.eqKernel_getD _ (by rw [hα]; exact s.isLt), hα]
  rw [hw]
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  set v := Array.ofFn (n := 2 ^ lb) fun i ↦ tupleSlot D.program s.val i.val
  have hv : v.size = 2 ^ lb := Array.size_ofFn
  have hvx : tupleSlot D.program s.val x = v.getD x 0 := by simp [v, Array.getD_eq_getD_getElem?, hx]
  rw [hvx, ← basisValue_bCoefficients (by omega) v hv hx]
  unfold basisValue
  rw [mleK_eq_sum _ _ (by simp [bCoefficients_size, hv]), Base.ofK_sum]
  simp only [List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ofK_mul, ofK_cubeEqK, List.map_map]
  rfl

end Pi1.Ids

end

/-- info: 'Pi1.Ids.suP_tuple_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.suP_tuple_eval
