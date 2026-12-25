/-
  LeanPcs.WhirProver.Mle

  The array tables of `Spec/Prover/Mle.lean` are the verifier's lists: the equality table is
  `eqKernel`, a fold is `foldPairs`; and the coefficient lists of the prover's round polynomials.
-/

module

public import Spec.Prover.Mle
import LeanPcs.Protocol.Whir.Complete.Tables
public import LeanPcs.Protocol.EndToEnd.Claims
import LeanPcs.Protocol.Verifier.EqKernel

/-!
# Array tables

* `toList_eqTable`: the equality table is `eqKernel`;
* `toList_foldPairsA`, `getD_foldPairsA`: a fold on the array is `foldPairs` on its list;
* `sumRange_eq`: the loop is the sum;
* `getD_toList`: arrays read as lists;
* `polyEval_addCoeffs`, `polyEval_sumCoeffs`: coefficient lists add as their polynomials;
  `polyEval_prodRound`, `getD_prodRound`: the product round's polynomial, at `x` the sum of the
  products of the two tables' lines between their entries `2u` and `2u + 1`.
-/


open Spec.Prover

namespace LeanPcs.WhirProver

open Spec.Field Spec.Verifier LeanPcs.Protocol.Verifier LeanPcs.Protocol.Whir.Complete
open LeanPcs.Protocol.EndToEnd

@[expose] public section

/-- An array read at an index is its list read there. -/
theorem getD_toList {α : Type} (a : Array α) (i : ℕ) (d : α) : a.getD i d = a.toList.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The equality table is the verifier's `eqKernel`. -/
theorem toList_eqTable (p : List E) : (eqTable p).toList = eqKernel p := by
  have h : ∀ (p : List E) (out : Array E),
      (p.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) out).toList =
        p.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) out.toList := by
    intro p
    induction p with
    | nil => intro out; rfl
    | cons r p ih =>
      intro out
      simp only [List.foldl_cons]
      rw [ih]
      simp
  exact h p #[1]

theorem size_eqTable (p : List E) : (eqTable p).size = 2 ^ p.length := by
  rw [← Array.length_toList, toList_eqTable, eqKernel_length]

/-- A fold on the array is the verifier's fold on its list. -/
theorem toList_foldPairsA (r : E) (t : Array E) :
    (foldPairsA r t).toList = foldPairs r t.toList := by
  apply List.ext_getElem (by simp [foldPairsA, length_foldPairs])
  intro i h1 h2
  have hi : i < t.size / 2 := by simpa [foldPairsA] using h1
  have h := getD_foldPairs r t.toList i (by simp; omega)
  rw [List.getD_eq_getElem _ _ h2] at h
  rw [h]
  simp [foldPairsA, List.getD_eq_getElem?_getD, show 2 * i < t.size by omega,
    show 2 * i + 1 < t.size by omega]

/-- Entry `u` of a fold. -/
theorem getD_foldPairsA (r : E) (t : Array E) {u : ℕ} (hu : u < t.size / 2) :
    (foldPairsA r t).getD u 0 = t.getD (2 * u) 0 * (1 + r) + t.getD (2 * u + 1) 0 * r := by
  simp [foldPairsA, Array.getD_eq_getD_getElem?, hu, show 2 * u < t.size by omega,
    show 2 * u + 1 < t.size by omega]

/-- The loop is the sum. -/
theorem sumRange_eq (n : ℕ) (f : ℕ → E) : sumRange n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rw [sumRange, Nat.fold_zero, Finset.sum_range_zero]
  | succ n ih =>
    simp only [sumRange] at ih ⊢
    rw [Nat.fold_succ, ih, Finset.sum_range_succ]

/-! ## Coefficient lists -/

theorem polyEval_nil' (x : E) : polyEval [] x = 0 := rfl

theorem polyEval_cons' (c : E) (l : List E) (x : E) : polyEval (c :: l) x = polyEval l x * x + c :=
  rfl

theorem getD_addCoeffs :
    ∀ (a b : List E) (j : ℕ), (addCoeffs a b).getD j 0 = a.getD j 0 + b.getD j 0
  | [], b, j => by simp [addCoeffs]
  | _ :: _, [], j => by simp [addCoeffs]
  | _ :: _, _ :: _, 0 => by simp [addCoeffs]
  | _ :: a, _ :: b, j + 1 => by
    simp only [addCoeffs, List.getD_cons_succ]
    exact getD_addCoeffs a b j

theorem length_addCoeffs : ∀ (a b : List E), (addCoeffs a b).length = max a.length b.length
  | [], b => by simp [addCoeffs]
  | _ :: _, [] => by simp [addCoeffs]
  | _ :: a, _ :: b => by simp [addCoeffs, length_addCoeffs a b]

/-- **Coefficient lists add as their polynomials.** -/
theorem polyEval_addCoeffs : ∀ (a b : List E) (x : E),
    polyEval (addCoeffs a b) x = polyEval a x + polyEval b x
  | [], b, x => by simp [addCoeffs, polyEval_nil']
  | _ :: _, [], x => by simp [addCoeffs, polyEval_nil']
  | c :: a, d :: b, x => by
    simp only [addCoeffs, polyEval_cons', polyEval_addCoeffs a b x]
    ring

theorem polyEval_replicate_zero : ∀ (k : ℕ) (x : E), polyEval (List.replicate k 0) x = 0
  | 0, _ => rfl
  | k + 1, x => by
    rw [List.replicate_succ, polyEval_cons', polyEval_replicate_zero k x]; ring

theorem sumCoeffs_succ (k n : ℕ) (v : ℕ → List E) :
    sumCoeffs k (n + 1) v = addCoeffs (sumCoeffs k n v) (v n) := by
  simp only [sumCoeffs, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem getD_sumCoeffs (k n : ℕ) (v : ℕ → List E) (j : ℕ) :
    (sumCoeffs k n v).getD j 0 = ∑ i ∈ Finset.range n, (v i).getD j 0 := by
  induction n with
  | zero => simp [sumCoeffs, List.getD_eq_getElem?_getD]
  | succ n ih => rw [sumCoeffs_succ, getD_addCoeffs, ih, Finset.sum_range_succ]

/-- **A sum of coefficient lists evaluates as the sum.** -/
theorem polyEval_sumCoeffs_eq (k n : ℕ) (v : ℕ → List E) (x : E) :
    polyEval (sumCoeffs k n v) x = ∑ i ∈ Finset.range n, polyEval (v i) x := by
  induction n with
  | zero => simp [sumCoeffs, polyEval_replicate_zero]
  | succ n ih => rw [sumCoeffs_succ, polyEval_addCoeffs, ih, Finset.sum_range_succ]

/-- A sum of coefficient lists of at most `k` entries has `k` entries. -/
theorem length_sumCoeffs (k n : ℕ) (v : ℕ → List E) (hv : ∀ i < n, (v i).length ≤ k) :
    (sumCoeffs k n v).length = k := by
  induction n with
  | zero => simp [sumCoeffs]
  | succ n ih =>
    rw [sumCoeffs_succ, length_addCoeffs, ih fun i hi ↦ hv i (by omega)]
    exact max_eq_left (hv n (by omega))

/-- **A sum of coefficient lists of `k` entries** has `k` entries and evaluates as the sum. -/
theorem polyEval_sumCoeffs (k n : ℕ) (v : ℕ → List E) (hv : ∀ i < n, (v i).length = k) (x : E) :
    (sumCoeffs k n v).length = k ∧
      polyEval (sumCoeffs k n v) x = ∑ i ∈ Finset.range n, polyEval (v i) x :=
  ⟨length_sumCoeffs k n v fun i hi ↦ (hv i hi).le, polyEval_sumCoeffs_eq k n v x⟩

/-! ## A sumcheck on a product of two tables -/

theorem length_prodRound (st : Array E × Array E) : (prodRound st).length = 3 :=
  (polyEval_sumCoeffs 3 _ _ (fun _ _ ↦ rfl) 0).1

/-- **The product round's polynomial**: at `x`, the sum of the products of the two tables'
lines between their entries `2u` and `2u + 1`. -/
theorem polyEval_prodRound (st : Array E × Array E) (x : E) :
    polyEval (prodRound st) x = ∑ u ∈ Finset.range (st.1.size / 2),
      (st.1.getD (2 * u) 0 + x * (st.1.getD (2 * u) 0 + st.1.getD (2 * u + 1) 0)) *
        (st.2.getD (2 * u) 0 + x * (st.2.getD (2 * u) 0 + st.2.getD (2 * u + 1) 0)) := by
  rw [prodRound, (polyEval_sumCoeffs 3 _ _ (fun _ _ ↦ rfl) x).2]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [polyEval_cons', polyEval_nil']
  ring

/-- The product round's coefficients, constant first. -/
theorem getD_prodRound (a b : Array E) (j : ℕ) :
    (prodRound (a, b)).getD j 0 = ∑ u ∈ Finset.range (a.size / 2),
      [a.getD (2 * u) 0 * b.getD (2 * u) 0,
        a.getD (2 * u) 0 * (b.getD (2 * u) 0 + b.getD (2 * u + 1) 0) +
          (a.getD (2 * u) 0 + a.getD (2 * u + 1) 0) * b.getD (2 * u) 0,
        (a.getD (2 * u) 0 + a.getD (2 * u + 1) 0) *
          (b.getD (2 * u) 0 + b.getD (2 * u + 1) 0)].getD j 0 := by
  rw [prodRound, getD_sumCoeffs]

end
end LeanPcs.WhirProver
