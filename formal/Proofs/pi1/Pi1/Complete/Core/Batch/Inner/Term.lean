-- New here: a column term's weight against its stack is the column's multilinear extension at the term's point.
module

public import Pi1.Complete.Core.Batch.Inner.Mle
public import Pi1.Complete.Core.Batch.Inner.Rels
public import Pi1.Ids.RingIn

/-!
# A column term's inner product

A term `c · column(p)` of the verifier's relations is weighted on the batch's cube by `termW` (`weightAtE` of the term
alone): the eq product of the cube point's low bits with `p` twisted, times the column's limbs' selectors and basis
elements (`Pi1.Ids.contrib`). **`termInner_column`**: summed against the stack zero-extended, it is the column's value
at the twisted point (`Pi1.Complete.Core.columnAt`: its limbs' blocks' multilinear extensions, combined by `1, y, y²`),
for a column of one or three aligned limbs of one size inside the stack (`ColBlocks`), read at a point that agrees with
the term's on the column's coordinates (the merged point, `Pi1.Ids.mergedPoint_take`).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset Pi1.Sound.Code Pi1.Ids
open Pi1.Complete.Core

/-- **A column's blocks**: one limb, or three (`0, 1, 2`) of one size, each aligned to its size and inside the
stack. -/
structure ColBlocks (L : StackLayout) (col : Column) : Prop where
  shape : (∃ o, L.limbs col = [(0, lv L col, o)]) ∨
    ∃ o0 o1 o2, L.limbs col = [(0, lv L col, o0), (1, lv L col, o1), (2, lv L col, o2)]
  aligned : ∀ x ∈ L.limbs col, x.2.2 % 2 ^ lv L col = 0
  inside : ∀ x ∈ L.limbs col, x.2.2 + 2 ^ lv L col ≤ 2 ^ L.vars

/-- Folding multiplication of `f k` over `range n` is the product. -/
theorem foldl_mul_range (f : ℕ → E) : ∀ n : ℕ,
    (List.range n).foldl (fun acc k ↦ acc * f k) 1 = ∏ k ∈ range n, f k
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.foldl_append, foldl_mul_range f n, Finset.prod_range_succ]; rfl

theorem frobN_succ (n : ℕ) (x : E) : frobN (n + 1) x = frobN n x * frobN n x := by
  unfold frobN
  rw [List.range_succ, List.foldl_append]
  rfl

theorem sqIter_eq (q : List E) : ∀ tw, sqIter tw q = q.map (frobN tw)
  | 0 => by rw [show frobN 0 = id from funext fun _ ↦ rfl, List.map_id]; rfl
  | tw + 1 => by
    rw [sqIter, sqIter_eq q tw, List.map_map]
    exact List.map_congr_left fun x _ ↦ (frobN_succ tw x).symm

theorem frobN_zero : ∀ n, frobN n (0 : E) = 0
  | 0 => rfl
  | n + 1 => by rw [frobN_succ, frobN_zero n, mul_zero]

theorem getD_map_frobN (l : List E) (tw k : ℕ) : (l.map (frobN tw)).getD k 0 = frobN tw (l.getD k 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [frobN_zero]

/-- `l[k]!` is `l.getD k 0`. -/
theorem getElem!_eq_getD (l : List E) (k : ℕ) : l[k]! = l.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, getElem!_def]
  cases l[k]? <;> rfl

/-- **The row's eq product at a cube point** is `cubeEq`. -/
theorem rowProd_bits (u V : ℕ) (pt : List E) (len : ℕ) (hlen : len ≤ V) :
    rowProd (bitsE u V) pt len = cubeEq pt len u := by
  unfold rowProd cubeEq
  rw [foldl_mul_range]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk' : k < V := lt_of_lt_of_le (Finset.mem_range.mp hk) hlen
  rw [getElem!_eq_getD, getElem!_eq_getD, opr, List.getD_eq_getElem _ _ (by simp [bitsE]; omega)]
  simp only [List.getElem_map, bitsE, List.getElem_range]
  ring

/-- `cubeEq` reads the point's first `n` coordinates. -/
theorem cubeEq_congr (p q : List E) (n u : ℕ) (h : ∀ k < n, p.getD k 0 = q.getD k 0) :
    cubeEq p n u = cubeEq q n u := by
  unfold cubeEq
  exact Finset.prod_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)]

/-- `cubeEq` reads the cube point's low `n` bits. -/
theorem cubeEq_off (p : List E) (n off y : ℕ) (hal : off % 2 ^ n = 0) (hy : y < 2 ^ n) :
    cubeEq p n (off + y) = cubeEq p n y := by
  obtain ⟨c, rfl⟩ : ∃ c, off = 2 ^ n * c := ⟨off / 2 ^ n, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hal)).symm⟩
  unfold cubeEq
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Nat.testBit_two_pow_mul_add c hy k]
  simp [Finset.mem_range.mp hk]

/-- The first limb basis element is `1`. -/
theorem limbBasis_zero : limbBasisE[0]! = (1 : E) := rfl

theorem limbBasis_one : limbBasisE[1]! = (⟨0, 1, 0⟩ : E) := rfl

theorem limbBasis_two : limbBasisE[2]! = (⟨0, 0, 1⟩ : E) := rfl

theorem mul_list_sum {α : Type} (c : E) (l : List α) (f : α → E) :
    c * (l.map f).sum = (l.map fun x ↦ c * f x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.map_cons, List.sum_cons, mul_add, ih]

/-- A limb's value at a cube point. -/
theorem limbVal_eq (r : List E) (L : StackLayout) (col : Column) (x : ℕ × ℕ × ℕ) :
    limbVal r L col x = limbBasisE[x.1]! * selT r (lv L col) x.2.2 64 := by
  unfold limbVal
  split_ifs with h
  · rw [h, limbBasis_zero, one_mul]
  · rfl

/-- **One limb's block on the cube**: its selector keeps its aligned range, where the eq product reads the low bits. -/
theorem limb_sum (V v off : ℕ) (L : StackLayout) (a : Array K) (q : List E) (hv : v ≤ L.vars) (hLV : L.vars ≤ V)
    (hV : V ≤ 64) (hal : off % 2 ^ v = 0) (hin : off + 2 ^ v ≤ 2 ^ L.vars) :
    ∑ u ∈ range (2 ^ V), cubeEq q v u * selT (bitsE u V) v off 64 * stE (stkOf a) L.vars u =
      ∑ y ∈ range (2 ^ v), cubeEq q v y * ofK (a.getD (off + y) 0) := by
  have hvV : v ≤ V := hv.trans hLV
  rw [block_sum V v off hvV (by omega) (fun u ↦ cubeEq q v u) (stE (stkOf a) L.vars)]
  have hLpow : 2 ^ L.vars ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) hLV
  have hoff : off % 2 ^ V / 2 ^ v * 2 ^ v = off := by
    rw [Nat.mod_eq_of_lt (by have := Nat.two_pow_pos v; omega)]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hal)
  rw [hoff]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy' := Finset.mem_range.mp hy
  rw [cubeEq_off q v off y hal hy']
  congr 1
  unfold stE stkOf
  have : off + y < 2 ^ L.vars := by omega
  simp only [this, ↓reduceIte]

/-- An extracted block's word. -/
theorem extract_getD (a : Array K) (off v y : ℕ) (hin : off + 2 ^ v ≤ a.size) (hy : y < 2 ^ v) :
    (a.extract off (off + 2 ^ v)).getD y 0 = a.getD (off + y) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split_ifs with h
  · rfl
  · exfalso; apply h; omega

/-- An in-bounds block of `2^v` entries has size `2^v`. -/
theorem size_extract_block (a : Array K) (off v : ℕ) (hin : off + 2 ^ v ≤ a.size) :
    (a.extract off (off + 2 ^ v)).size = 2 ^ v := by
  rw [Array.size_extract, Nat.min_eq_left hin, Nat.add_sub_cancel_left]

/-- **One limb's block's multilinear extension** at a point of at least its variables. -/
theorem limb_mle (a : Array K) (off v : ℕ) (hin : off + 2 ^ v ≤ a.size) (w : List E) (hw : v ≤ w.length) :
    Spec.Pi1.Prover.mleB (a.extract off (off + 2 ^ v)) w =
      ∑ y ∈ range (2 ^ v), cubeEq w v y * ofK (a.getD (off + y) 0) := by
  rw [mleB_eq_sum _ v (size_extract_block a off v hin) w hw]
  exact Finset.sum_congr rfl fun y hy ↦ by rw [extract_getD a off v y hin (Finset.mem_range.mp hy)]

/-- **A column term's inner product with its stack** is the column's value at the term's point twisted, for a column
of aligned blocks, the term read at a point agreeing with its own on the column's coordinates. -/
theorem termInner_column (L : StackLayout) (rm : List E) (V : ℕ) (a : Array K) (col : Column) (p q : List E)
    (tw : ℕ) (hcol : ∀ j, col ≠ .qflockSlot j) (htw : tw ≠ ringTwist) (hV : V ≤ 64) (hL : LimbsSmall L)
    (hLV : L.vars ≤ V) (hblk : ColBlocks L col) (hsize : a.size = 2 ^ L.vars)
    (hq : ∀ k < lv L col, q.getD k 0 = p.getD k 0) (hp : lv L col ≤ p.length) :
    ∑ u ∈ range (2 ^ V), termW L rm V col q tw u * stE (stkOf a) L.vars u =
      columnAt (L, a) col (p.map (frobN tw)) := by
  set v := lv L col
  set p' := p.map (frobN tw)
  have hvL : v ≤ L.vars := by
    rcases hblk.shape with ⟨o, ho⟩ | ⟨o0, o1, o2, ho⟩ <;>
    · have := hblk.inside _ (by rw [ho]; exact List.mem_cons_self)
      have h2 := Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num) |>.mp (le_trans (Nat.le_add_left _ _) this)
      exact h2
  have hq' : ∀ k < v, (sqIter tw q).getD k 0 = p'.getD k 0 := fun k hk ↦ by
    rw [sqIter_eq, getD_map_frobN, getD_map_frobN, hq k hk]
  -- the term's weight at a cube point
  have hW : ∀ u, termW L rm V col q tw u =
      cubeEq p' v u * ((L.limbs col).map fun x ↦ limbBasisE[x.1]! * selT (bitsE u V) v x.2.2 64).sum := by
    intro u
    unfold termW
    rw [weightAtE_eq _ L _ 0 rm (by simp [bitsE]; omega) hL]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero]
    rw [contrib_row _ _ _ _ _ _ _ hcol]
    unfold rowVal
    simp only [htw, ↓reduceIte]
    rw [rowProd_bits u V _ v (hvL.trans hLV), cubeEq_congr _ p' v u hq', one_mul]
    unfold partSum
    rw [List.map_congr_left fun x _ ↦ limbVal_eq (bitsE u V) L col x]
  have hlimb : ∀ x ∈ L.limbs col, ∑ u ∈ range (2 ^ V), cubeEq p' v u * selT (bitsE u V) v x.2.2 64 *
      stE (stkOf a) L.vars u = Spec.Pi1.Prover.mleB (a.extract x.2.2 (x.2.2 + 2 ^ v)) p' := fun x hx ↦ by
    rw [limb_sum V v x.2.2 L a p' hvL hLV hV (hblk.aligned x hx) (hblk.inside x hx),
      limb_mle a x.2.2 v (by rw [hsize]; exact hblk.inside x hx) p' (by simp [p']; omega)]
  have hsplit : ∑ u ∈ range (2 ^ V), termW L rm V col q tw u * stE (stkOf a) L.vars u =
      ((L.limbs col).map fun x ↦ limbBasisE[x.1]! * ∑ u ∈ range (2 ^ V),
        cubeEq p' v u * selT (bitsE u V) v x.2.2 64 * stE (stkOf a) L.vars u).sum := by
    have h1 : ∀ u, termW L rm V col q tw u * stE (stkOf a) L.vars u =
        ((L.limbs col).map fun x ↦ limbBasisE[x.1]! *
          (cubeEq p' v u * selT (bitsE u V) v x.2.2 64 * stE (stkOf a) L.vars u)).sum := fun u ↦ by
      rw [hW u, mul_assoc, mul_comm _ (stE (stkOf a) L.vars u), ← mul_assoc, mul_list_sum]
      refine congrArg List.sum (List.map_congr_left fun x _ ↦ ?_)
      ring
    simp_rw [h1]
    rw [sum_range_list]
    exact congrArg List.sum (List.map_congr_left fun x _ ↦ by rw [Finset.mul_sum])
  rw [hsplit, List.map_congr_left fun x hx ↦ by rw [hlimb x hx]]
  unfold columnAt Spec.Pi1.Prover.mleLimbs
  rcases hblk.shape with ⟨o, ho⟩ | ⟨o0, o1, o2, ho⟩
  · rw [ho]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, limbBasis_zero, one_mul,
      List.find?_cons, List.find?_nil]
    simp
    rfl
  · rw [ho]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, limbBasis_zero,
      limbBasis_one, limbBasis_two, one_mul, add_assoc]
    rfl

end Pi1.Complete

end

/-- info: 'Pi1.Complete.termInner_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.termInner_column
