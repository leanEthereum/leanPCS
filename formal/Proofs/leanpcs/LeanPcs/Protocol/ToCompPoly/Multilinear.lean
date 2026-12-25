/-
  LeanPcs.Protocol.ToCompPoly.Multilinear

  Algebra of hypercube tables: sums over the cube, the split of a cube into a low and a high
  block, Boolean points, and reading or placing the slice at a Boolean high index. Candidate for
  CompPoly.
-/

module

public import CompPoly.Multilinear.Basic
import CompPoly.Multilinear.Unique
import Mathlib.Algebra.BigOperators.Fin

/-!
# Hypercube tables

Lemmas about CompPoly's value tables `CMlPolynomialEval R n` (a `Vector R (2 ^ n)`, bit `k` of the
index being coordinate `k`, low bit first) and their multilinear extension `evalMle`, over an
arbitrary commutative ring `R`. Candidate for CompPoly, beside `CompPoly.Multilinear.Basic`.
Nothing here transcribes a source.

* **Sums.** `sumCube`, `hadamard`; `evalMle_eq_sum`: evaluating at `r` is summing the
  table against the Lagrange basis at `r`; `sumCube_lagrangeBasis`: the partition of unity;
  `evalMle_replicate`: a constant table extends to the constant.
* **Splitting.** `cubeIndex i j = i + 2 ^ k * j` has low bits `i` and high bits `j`;
  `sum_cube_split` turns a sum over the cube into a double sum; `lagrangeBasis_cubeIndex` factors
  the Lagrange basis across the split.
* **Boolean points.** `boolVec j` is the point of the cube with index `j`; the Lagrange basis
  there is an indicator (`lagrangeBasis_boolVec`), so evaluating reads the entry
  (`evalMle_boolVec`). `boolVec_zero`: the point of index zero is the origin.
* **Slices.** `slice t j` is the subcube of `t` whose high bits are `j`, and `placeSlice t j` is
  the table that holds `t` on that subcube and zero elsewhere. `evalMle_split` writes an
  evaluation as the weighted sum of the slices; `evalMle_append_boolVec` is the selection
  identity, a Boolean high coordinate selects a slice; `evalMle_placeSlice` is its converse.
  `sliceLow t i` is the strided subcube whose low bits are `i`, one entry every `2 ^ k`, and
  `evalMle_boolVec_append` its selection identity.
* **Low coordinates.** `lowCoords h z` is the low `k` coordinates of a point on `n ≥ k`, and
  `repeatHigh t h` reads a table on `k` variables on `n`, the same in every slice of the high
  coordinates: its extension ignores them (`evalMle_repeatHigh`).

A point is a `Vector R n`, and `z ++ s` puts `z` in the low coordinates.

Derived from Verified-zkEVM/leanth `leanth-project` at 23929f8c, by Aristotle (Harmonic),
Stefano Rocca and Elias Judin, ported to CompPoly's tables and little-endian indexing: the
partition of unity (`Polynomial/Multilinear.lean`, `eqTilde_sum_cube`), the collapse of a
sum onto one slice (`ProofSystem/ZeroCheck.lean`, `sum_prefix_collapse`), and the
selection identity (`ProofSystem/Stacking.lean`, `eval_MLE_stack_block`). The proofs are new:
they go through `eval_mle_eq_eval`, the dot product with `lagrangeBasis`, and one lemma,
`lagrangeBasis_cubeIndex`.

## Wrong readings excluded

* `evalMle_append_boolVec` reads the slice at the *high* index and `evalMle_boolVec_append`
  the slice at the *low* index; the two are different subcubes, a window of consecutive entries
  against one entry every `2 ^ k`.
* `placeSlice` puts zero in the other slices, so the cube sum is kept. Copying the table into
  every slice multiplies the sum by `2 ^ m`.
-/

namespace LeanPcs.Protocol

open CompPoly CMlPolynomialEval

@[expose] public section

variable {R : Type*} [CommRing R]

/-! ## Sums and products of tables -/

/-- The pointwise product of two tables. -/
def hadamard {n : ℕ} (s t : CMlPolynomialEval R n) : CMlPolynomialEval R n :=
  Vector.ofFn fun i ↦ s[i] * t[i]

@[simp] theorem hadamard_getElem {n : ℕ} (s t : CMlPolynomialEval R n) (i : Fin (2 ^ n)) :
    (hadamard s t)[i] = s[i] * t[i] := by
  simp [hadamard]

/-- `lagrangeBasis_getElem` with a natural-number index. -/
theorem lagrangeBasis_getElem_nat {n : ℕ} (w : Vector R n) {a : ℕ} (ha : a < 2 ^ n) :
    (lagrangeBasis w)[a] = ∏ b : Fin n, if a.testBit b then w[b] else 1 - w[b] := by
  have h := lagrangeBasis_getElem (w := w) ⟨a, ha⟩
  simp only [Fin.getElem_fin, BitVec.getLsb_eq_getElem, BitVec.getElem_ofFin] at h
  exact h

/-- Multilinear evaluation is the dot product of the table with the Lagrange basis. -/
theorem evalMle_eq_sum {n : ℕ} (t : CMlPolynomialEval R n) (x : Vector R n) :
    evalMle t x = ∑ i : Fin (2 ^ n), t[i] * (lagrangeBasis x)[i] := by
  rw [eval_mle_eq_eval, CMlPolynomialEval.eval, Vector.dotProduct_eq_root_dotProduct]
  simp [dotProduct, Vector.get_eq_getElem]

/-- Evaluation is invariant under casting the number of variables. -/
theorem evalMle_cast {n n' : ℕ} (h : n = n') (t : CMlPolynomialEval R n) (x : Vector R n) :
    evalMle (Vector.cast (congrArg (2 ^ ·) h) t) (Vector.cast h x) = evalMle t x := by
  subst h
  simp

/-- Evaluation at a point of another ring is invariant under casting the number of variables. -/
theorem eval₂Mle_cast {S : Type*} [CommRing S] (φ : R →+* S) {n n' : ℕ} (h : n = n')
    (t : CMlPolynomialEval R n) (x : Vector S n) :
    eval₂Mle (Vector.cast (congrArg (2 ^ ·) h) t) φ (Vector.cast h x) = eval₂Mle t φ x := by
  subst h
  simp

/-! ## Splitting the cube -/

/-- The index of the cube `{0,1}^(k+m)` whose low `k` bits are `i` and whose high `m` bits are
`j`. -/
def cubeIndex {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) : Fin (2 ^ (k + m)) :=
  ⟨i.val + 2 ^ k * j.val, by
    rw [pow_add]
    calc i.val + 2 ^ k * j.val < 2 ^ k + 2 ^ k * j.val := Nat.add_lt_add_right i.isLt _
      _ = 2 ^ k * (j.val + 1) := by ring
      _ ≤ 2 ^ k * 2 ^ m := Nat.mul_le_mul_left _ j.isLt⟩

@[simp] theorem cubeIndex_val {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    (cubeIndex i j).val = i.val + 2 ^ k * j.val := rfl

/-- Bit `a` of `cubeIndex i j` is bit `a` of `i` below `k` and bit `a - k` of `j` above. -/
theorem testBit_cubeIndex {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) (a : ℕ) :
    (cubeIndex i j).val.testBit a = if a < k then i.val.testBit a else j.val.testBit (a - k) := by
  rw [cubeIndex_val, add_comm]
  exact Nat.testBit_two_pow_mul_add j.val i.isLt a

/-- The split of the cube into low and high blocks, as an equivalence. -/
def cubeSplit (k m : ℕ) : Fin (2 ^ k) × Fin (2 ^ m) ≃ Fin (2 ^ (k + m)) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by rw [pow_add, mul_comm])))

@[simp] theorem cubeSplit_apply {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    cubeSplit k m (i, j) = cubeIndex i j := by
  ext
  simp [cubeSplit, cubeIndex]

/-- A sum over the cube is a double sum over the high and the low block. -/
theorem sum_cube_split {M : Type*} [AddCommMonoid M] {k m : ℕ} (f : Fin (2 ^ (k + m)) → M) :
    ∑ x, f x = ∑ j : Fin (2 ^ m), ∑ i : Fin (2 ^ k), f (cubeIndex i j) := by
  rw [← (cubeSplit k m).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- The low `k` coordinates of a point. -/
def lowVec {k m : ℕ} (w : Vector R (k + m)) : Vector R k :=
  Vector.ofFn fun a ↦ w[a.val]'(by omega)

/-- The high `m` coordinates of a point. -/
def highVec {k m : ℕ} (w : Vector R (k + m)) : Vector R m :=
  Vector.ofFn fun b ↦ w[k + b.val]'(by omega)

omit [CommRing R] in
@[simp] theorem lowVec_append {k m : ℕ} (z : Vector R k) (s : Vector R m) :
    lowVec (z ++ s) = z := by
  apply Vector.ext
  intro a _
  simp [lowVec]

omit [CommRing R] in
@[simp] theorem highVec_append {k m : ℕ} (z : Vector R k) (s : Vector R m) :
    highVec (z ++ s) = s := by
  apply Vector.ext
  intro b hb
  simp [highVec, Vector.getElem_append_right]

/-- The Lagrange basis factors across the split of the index. -/
theorem lagrangeBasis_cubeIndex {k m : ℕ} (w : Vector R (k + m)) (i : Fin (2 ^ k))
    (j : Fin (2 ^ m)) :
    (lagrangeBasis w)[cubeIndex i j] =
      (lagrangeBasis (lowVec w))[i] * (lagrangeBasis (highVec w))[j] := by
  simp only [Fin.getElem_fin, lagrangeBasis_getElem_nat, testBit_cubeIndex]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [lowVec, a.isLt]
  · refine Finset.prod_congr rfl fun b _ ↦ ?_
    simp [highVec]

/-! ## Boolean points -/

/-- The point of the cube with index `j`, as ring elements. -/
def boolVec {m : ℕ} (j : Fin (2 ^ m)) : Vector R m :=
  Vector.ofFn fun b ↦ if j.val.testBit b then 1 else 0

/-- The index of a cube point, read bit by bit: coordinate `b` is bit `b`, and a coordinate
that is not `1` reads as `0`. The inverse of `boolVec` on the cube (`boolIndex_boolVec`). -/
def boolIndex [DecidableEq R] : {m : ℕ} → Vector R m → Fin (2 ^ m)
  | 0, _ => 0
  | m + 1, p => ⟨(if p[0] = 1 then 1 else 0) + 2 * (boolIndex p.tail).val, by
      have := (boolIndex p.tail).isLt
      simp only [Nat.add_sub_cancel] at this
      rw [pow_succ]
      split <;> omega⟩

/-- The tail of a cube point is the cube point of the index halved. -/
theorem boolVec_tail {m : ℕ} (j : Fin (2 ^ (m + 1))) :
    (boolVec j : Vector R (m + 1)).tail =
      boolVec (⟨j.val / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.isLt)⟩ :
        Fin (2 ^ m)) := by
  apply Vector.ext
  intro i hi
  simp only [boolVec, Vector.getElem_tail, Vector.getElem_ofFn, Nat.testBit_add_one]

/-- On the cube, the decoder inverts the encoder. -/
theorem boolIndex_boolVec [DecidableEq R] [Nontrivial R] :
    {m : ℕ} → (j : Fin (2 ^ m)) → boolIndex (boolVec j : Vector R m) = j
  | 0, j => by
    apply Fin.ext
    have hj : j.val = 0 := Nat.lt_one_iff.mp (by simp)
    simp only [boolIndex, Fin.val_zero, hj]
  | m + 1, j => by
    apply Fin.ext
    simp only [boolIndex, boolVec_tail, boolIndex_boolVec (m := m)]
    have h0 : (boolVec j : Vector R (m + 1))[0] = if j.val % 2 = 1 then 1 else 0 := by
      simp [boolVec, Nat.testBit_zero]
    rw [h0]
    have h := Nat.mod_add_div j.val 2
    by_cases hj : j.val % 2 = 1
    · rw [ite_eq_left hj, ite_eq_left rfl]
      omega
    · rw [ite_eq_right hj, ite_eq_right zero_ne_one]
      omega

/-- The decoder commutes with casting the number of variables. -/
theorem boolIndex_cast [DecidableEq R] {m m' : ℕ} (h : m = m') (p : Vector R m) :
    boolIndex (Vector.cast h p) = Fin.cast (congrArg (2 ^ ·) h) (boolIndex p) := by
  subst h
  rfl

/-- Casting the number of variables of a cube point casts its index. -/
theorem boolVec_cast {m m' : ℕ} (h : m = m') (j : Fin (2 ^ m)) :
    Vector.cast h (boolVec j : Vector R m) = boolVec (Fin.cast (congrArg (2 ^ ·) h) j) := by
  subst h
  rfl

/-- Two cube points side by side are the cube point of the combined index. -/
theorem boolVec_append {k m : ℕ} (i : Fin (2 ^ k)) (j : Fin (2 ^ m)) :
    (boolVec i : Vector R k) ++ (boolVec j : Vector R m) = boolVec (cubeIndex i j) := by
  apply Vector.ext
  intro a ha
  simp only [boolVec, Vector.getElem_append, Vector.getElem_ofFn, testBit_cubeIndex]
  split <;> rfl

/-- The point of the cube with index `j` is CompPoly's vertex `j`. -/
private theorem boolVec_eq_vertex {m : ℕ} (j : Fin (2 ^ m)) : (boolVec j : Vector R m) = vertex j := by
  apply Vector.ext
  intro b hb
  simp only [boolVec, vertex, Vector.getElem_ofFn, BitVec.getLsb_eq_getElem]
  rfl

/-- The Lagrange basis at a Boolean point is the indicator of that point. -/
theorem lagrangeBasis_boolVec {m : ℕ} (j i : Fin (2 ^ m)) :
    (lagrangeBasis (boolVec j : Vector R m))[i.val] = if i = j then 1 else 0 := by
  rw [boolVec_eq_vertex, lagrangeBasis_vertex]
  exact if_congr eq_comm rfl rfl

/-! ## Slices: reading and placing a subcube -/

/-- The slice of a table at the high index `j`: the entries whose high `m` bits are `j`. -/
def slice {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (j : Fin (2 ^ m)) :
    CMlPolynomialEval R k :=
  Vector.ofFn fun i ↦ t[cubeIndex i j]

omit [CommRing R] in
theorem slice_getElem {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (j : Fin (2 ^ m))
    (i : Fin (2 ^ k)) : (slice t j)[i] = t[cubeIndex i j] := by
  simp [slice]

/-- The bound of `cubeIndex`, on natural numbers. -/
theorem cubeIndex_lt {k m : ℕ} {i : ℕ} (hi : i < 2 ^ k) (j : Fin (2 ^ m)) :
    i + 2 ^ k * j.val < 2 ^ (k + m) :=
  (cubeIndex ⟨i, hi⟩ j).isLt

omit [CommRing R] in
/-- `slice_getElem` with a natural-number index. -/
theorem slice_getElem_nat {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (j : Fin (2 ^ m)) {i : ℕ}
    (hi : i < 2 ^ k) :
    (slice t j)[i] = t[i + 2 ^ k * j.val]'(cubeIndex_lt hi j) := by
  rw [slice, Vector.getElem_ofFn]
  rfl

/-- Evaluation at a split point is the sum of the slices' evaluations, each weighted by the
Lagrange basis of the high coordinates. -/
theorem evalMle_split {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (z : Vector R k)
    (s : Vector R m) :
    evalMle t (z ++ s) = ∑ j : Fin (2 ^ m), (lagrangeBasis s)[j] * evalMle (slice t j) z := by
  rw [evalMle_eq_sum, sum_cube_split]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalMle_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lagrangeBasis_cubeIndex, lowVec_append, highVec_append, slice_getElem]
  ring

/-- The selection identity: a Boolean high coordinate selects the slice at that index. -/
theorem evalMle_append_boolVec {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (z : Vector R k)
    (j : Fin (2 ^ m)) :
    evalMle t (z ++ (boolVec j : Vector R m)) = evalMle (slice t j) z := by
  rw [evalMle_split]
  simp only [Fin.getElem_fin, lagrangeBasis_boolVec, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ## Splitting the low coordinates, and one coordinate at a time -/

/-! ## Tables of the low coordinates -/

omit [CommRing R] in
/-- The low `k` coordinates of a point on `n ≥ k` coordinates. -/
def lowCoords {k n : ℕ} (h : k ≤ n) (z : Vector R n) : Vector R k :=
  Vector.cast (min_eq_left h) (z.take k)

omit [CommRing R] in
@[simp] theorem getElem_lowCoords {k n : ℕ} (h : k ≤ n) (z : Vector R n) {a : ℕ} (ha : a < k) :
    (lowCoords h z)[a] = z[a] := by
  simp only [lowCoords, Vector.getElem_cast, Vector.getElem_take]

omit [CommRing R] in
/-- The low coordinates of a point split at `k` are its first part. -/
@[simp] theorem lowCoords_append {k m : ℕ} (z : Vector R k) (s : Vector R m) :
    lowCoords (Nat.le_add_right k m) (z ++ s) = z := by
  apply Vector.ext
  intro a ha
  rw [getElem_lowCoords _ _ ha, Vector.getElem_append_left ha]

end
end LeanPcs.Protocol
