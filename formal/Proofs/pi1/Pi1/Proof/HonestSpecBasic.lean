module

public import Spec.Pi1.Prover
public import Pi1.Proof.Joint
public import Pi1.Proof.Rounds
public import Pi1.Proof.Eq
public import Pi1.Proof.Parts.Setup

/-!
# The Spec prover's tables and messages, read as the model's

An array is a table, zero past its end (`tableOf`). The Spec prover's fold of an array is the model's `foldT`, so its
folds at a prefix are `foldAll` (`foldl_fold`). A round's message from the arrays is the true round polynomial's
coefficients (`pairMessage_eq`, `tripleMessage_eq`). The kernel's entries are `eqAt` (`eqKernel_getD`), so `wordsAt`
is `rowValue` (`wordsAt_eq`), and `chain` gives the digits (`chain_eq`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset Polynomial Pi1.Rounds Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- An array as a table, zero past its end. -/
def tableOf (t : Array E) (i : ℕ) : E := t.getD i 0

/-! ## Folds -/

theorem fold_getD (t : Array E) (r : E) (i : ℕ) : (Prover.fold t r).getD i 0 = foldT (tableOf t) r i := by
  unfold Prover.fold foldT tableOf
  by_cases h : i < (t.size + 1) / 2
  · simp [Array.getD_eq_getD_getElem?, h]
  · have h1 : ¬ 2 * i < t.size := by omega
    have h2 : ¬ 2 * i + 1 < t.size := by omega
    simp [Array.getD_eq_getD_getElem?, h, h1, h2]

theorem tableOf_fold (t : Array E) (r : E) : tableOf (Prover.fold t r) = foldT (tableOf t) r :=
  funext (fold_getD t r)

/-- **The folds at a prefix** are `foldAll`. -/
theorem foldl_fold : ∀ (r : List E) (t : Array E), tableOf (r.foldl Prover.fold t) = foldAll (tableOf t) r
  | [], _ => rfl
  | x :: r, t => by rw [List.foldl_cons, foldl_fold r, tableOf_fold]; rfl

/-! ## Messages -/

private theorem coeff_cubic (p0 p1 p2 p3 : E) :
    (C p0 + C p1 * X + C p2 * X ^ 2 + C p3 * X ^ 3).coeff 0 = p0 ∧
      (C p0 + C p1 * X + C p2 * X ^ 2 + C p3 * X ^ 3).coeff 2 = p2 ∧
      (C p0 + C p1 * X + C p2 * X ^ 2 + C p3 * X ^ 3).coeff 3 = p3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X, coeff_X_pow]

theorem coeff_lin_mul (a b : ℕ → E) (i : ℕ) :
    (ProdSum.lin a i * ProdSum.lin b i).coeff 0 = a (2 * i) * b (2 * i) ∧
      (ProdSum.lin a i * ProdSum.lin b i).coeff 2 = (a (2 * i) + a (2 * i + 1)) * (b (2 * i) + b (2 * i + 1)) ∧
      (ProdSum.lin a i * ProdSum.lin b i).coeff 3 = 0 := by
  have e : ProdSum.lin a i * ProdSum.lin b i = C (a (2 * i) * b (2 * i)) +
      C (a (2 * i) * (b (2 * i) + b (2 * i + 1)) + (a (2 * i) + a (2 * i + 1)) * b (2 * i)) * X +
      C ((a (2 * i) + a (2 * i + 1)) * (b (2 * i) + b (2 * i + 1))) * X ^ 2 + C 0 * X ^ 3 := by
    simp only [ProdSum.lin, C_mul, C_add, C_0]; ring
  rw [e]
  exact coeff_cubic _ _ _ _

theorem coeff_lin_mul_mul (a b c : ℕ → E) (i : ℕ) :
    let a1 := a (2 * i) + a (2 * i + 1)
    let b1 := b (2 * i) + b (2 * i + 1)
    let c1 := c (2 * i) + c (2 * i + 1)
    (ProdSum.lin a i * ProdSum.lin b i * ProdSum.lin c i).coeff 0 = a (2 * i) * b (2 * i) * c (2 * i) ∧
      (ProdSum.lin a i * ProdSum.lin b i * ProdSum.lin c i).coeff 2 =
        a1 * b1 * c (2 * i) + a1 * b (2 * i) * c1 + a (2 * i) * b1 * c1 ∧
      (ProdSum.lin a i * ProdSum.lin b i * ProdSum.lin c i).coeff 3 = a1 * b1 * c1 := by
  intro a1 b1 c1
  have e : ProdSum.lin a i * ProdSum.lin b i * ProdSum.lin c i = C (a (2 * i) * b (2 * i) * c (2 * i)) +
      C (a1 * b (2 * i) * c (2 * i) + a (2 * i) * b1 * c (2 * i) + a (2 * i) * b (2 * i) * c1) * X +
      C (a1 * b1 * c (2 * i) + a1 * b (2 * i) * c1 + a (2 * i) * b1 * c1) * X ^ 2 + C (a1 * b1 * c1) * X ^ 3 := by
    simp only [ProdSum.lin, a1, b1, c1, C_mul, C_add]; ring
  rw [e]
  exact coeff_cubic _ _ _ _

/-- The pairs of a product of two tables, the round polynomial before the challenge. -/
noncomputable def pairPoly (a b : ℕ → E) (n : ℕ) : Polynomial E := ∑ i ∈ range n, ProdSum.lin a i * ProdSum.lin b i

/-- The pairs of a product of three tables. -/
noncomputable def triplePoly (a b c : ℕ → E) (n : ℕ) : Polynomial E :=
  ∑ i ∈ range n, ProdSum.lin a i * ProdSum.lin b i * ProdSum.lin c i

theorem foldl_pair (f : ℕ → E × E) : ∀ (n : ℕ) (acc : E × E),
    (List.range n).foldl (fun acc i ↦ (acc.1 + (f i).1, acc.2 + (f i).2)) acc =
      (acc.1 + ∑ i ∈ range n, (f i).1, acc.2 + ∑ i ∈ range n, (f i).2)
  | 0, acc => by simp
  | n + 1, acc => by rw [List.range_succ, List.foldl_append, foldl_pair f n]; simp [sum_range_succ, add_assoc]

theorem pairMessage_sums (a b : Array E) : Prover.pairMessage a b =
    (∑ i ∈ range ((max a.size b.size + 1) / 2), tableOf a (2 * i) * tableOf b (2 * i),
      ∑ i ∈ range ((max a.size b.size + 1) / 2),
        (tableOf a (2 * i) + tableOf a (2 * i + 1)) * (tableOf b (2 * i) + tableOf b (2 * i + 1))) := by
  unfold Prover.pairMessage
  rw [show (fun (acc : E × E) (i : ℕ) ↦ match acc with
      | (c0, c2) => (c0 + a.getD (2 * i) 0 * b.getD (2 * i) 0,
          c2 + (a.getD (2 * i) 0 + a.getD (2 * i + 1) 0) * (b.getD (2 * i) 0 + b.getD (2 * i + 1) 0))) =
      fun acc i ↦ (acc.1 + (tableOf a (2 * i) * tableOf b (2 * i),
        (tableOf a (2 * i) + tableOf a (2 * i + 1)) * (tableOf b (2 * i) + tableOf b (2 * i + 1))).1,
        acc.2 + (tableOf a (2 * i) * tableOf b (2 * i),
          (tableOf a (2 * i) + tableOf a (2 * i + 1)) * (tableOf b (2 * i) + tableOf b (2 * i + 1))).2) from
      funext fun acc ↦ by cases acc; rfl, foldl_pair]
  simp

theorem tableOf_out {t : Array E} {i : ℕ} (h : t.size ≤ i) : tableOf t i = 0 := by
  simp [tableOf, Array.getD_eq_getD_getElem?, h]

/-- A sum over the pairs up to `m` is the sum up to `n ≥ m` when the terms past `m` are zero. -/
theorem sum_range_extend {f : ℕ → E} {m n : ℕ} (hmn : m ≤ n) (h : ∀ i, m ≤ i → f i = 0) :
    ∑ i ∈ range m, f i = ∑ i ∈ range n, f i :=
  sum_subset (range_subset_range.mpr hmn) fun i hi hm ↦ h i (by simpa using hm)

/-- **A product of two arrays' message** is the coefficients `c_0, c_2` of its round polynomial, at any number of
pairs that covers the arrays. -/
theorem pairMessage_eq (a b : Array E) {n : ℕ} (hn : (max a.size b.size + 1) / 2 ≤ n) :
    Prover.pairMessage a b = ((pairPoly (tableOf a) (tableOf b) n).coeff 0,
      (pairPoly (tableOf a) (tableOf b) n).coeff 2) := by
  have ha : ∀ i, (max a.size b.size + 1) / 2 ≤ i → ∀ j < 2, tableOf a (2 * i + j) = 0 :=
    fun i hi j hj ↦ tableOf_out (by omega)
  have hb : ∀ i, (max a.size b.size + 1) / 2 ≤ i → ∀ j < 2, tableOf b (2 * i + j) = 0 :=
    fun i hi j hj ↦ tableOf_out (by omega)
  rw [pairMessage_sums, pairPoly, finsetSum_coeff, finsetSum_coeff]
  congr 1
  · rw [sum_range_extend (f := fun i ↦ tableOf a (2 * i) * tableOf b (2 * i)) hn fun i hi ↦ by
      have h0 := ha i hi 0 (by norm_num); simp only [add_zero] at h0; rw [h0, zero_mul]]
    exact sum_congr rfl fun i _ ↦ (coeff_lin_mul _ _ i).1.symm
  · rw [sum_range_extend (f := fun i ↦ (tableOf a (2 * i) + tableOf a (2 * i + 1)) *
        (tableOf b (2 * i) + tableOf b (2 * i + 1))) hn fun i hi ↦ by
      have h0 := ha i hi 0 (by norm_num); have h1 := ha i hi 1 (by norm_num)
      simp only [add_zero] at h0; rw [h0, h1, add_zero, zero_mul]]
    exact sum_congr rfl fun i _ ↦ (coeff_lin_mul _ _ i).2.1.symm

theorem foldl_triple (f : ℕ → E × E × E) : ∀ (n : ℕ) (acc : E × E × E),
    (List.range n).foldl (fun acc i ↦ (acc.1 + (f i).1, acc.2.1 + (f i).2.1, acc.2.2 + (f i).2.2)) acc =
      (acc.1 + ∑ i ∈ range n, (f i).1, acc.2.1 + ∑ i ∈ range n, (f i).2.1, acc.2.2 + ∑ i ∈ range n, (f i).2.2)
  | 0, acc => by simp
  | n + 1, acc => by rw [List.range_succ, List.foldl_append, foldl_triple f n]; simp [sum_range_succ, add_assoc]

/-- **A product of three arrays' message** is the coefficients `c_0, c_2, c_3` of its round polynomial. -/
theorem tripleMessage_eq (a b c : Array E) {n : ℕ} (hn : (max a.size (max b.size c.size) + 1) / 2 ≤ n) :
    Prover.tripleMessage a b c = ((triplePoly (tableOf a) (tableOf b) (tableOf c) n).coeff 0,
      (triplePoly (tableOf a) (tableOf b) (tableOf c) n).coeff 2,
      (triplePoly (tableOf a) (tableOf b) (tableOf c) n).coeff 3) := by
  set M := (max a.size (max b.size c.size) + 1) / 2
  let g (i : ℕ) : E × E × E :=
    let (a0, a1) := (tableOf a (2 * i), tableOf a (2 * i) + tableOf a (2 * i + 1))
    let (b0, b1) := (tableOf b (2 * i), tableOf b (2 * i) + tableOf b (2 * i + 1))
    let (e0, e1) := (tableOf c (2 * i), tableOf c (2 * i) + tableOf c (2 * i + 1))
    (a0 * b0 * e0, a1 * b1 * e0 + a1 * b0 * e1 + a0 * b1 * e1, a1 * b1 * e1)
  have hfold : Prover.tripleMessage a b c = (∑ i ∈ range M, (g i).1, ∑ i ∈ range M, (g i).2.1,
      ∑ i ∈ range M, (g i).2.2) := by
    unfold Prover.tripleMessage
    rw [show (fun (acc : E × E × E) (i : ℕ) ↦ match acc with
        | (c0, c2, c3) =>
          let (a0, a1) := (a.getD (2 * i) 0, a.getD (2 * i) 0 + a.getD (2 * i + 1) 0)
          let (b0, b1) := (b.getD (2 * i) 0, b.getD (2 * i) 0 + b.getD (2 * i + 1) 0)
          let (e0, e1) := (c.getD (2 * i) 0, c.getD (2 * i) 0 + c.getD (2 * i + 1) 0)
          (c0 + a0 * b0 * e0, c2 + (a1 * b1 * e0 + a1 * b0 * e1 + a0 * b1 * e1), c3 + a1 * b1 * e1)) =
        fun acc i ↦ (acc.1 + (g i).1, acc.2.1 + (g i).2.1, acc.2.2 + (g i).2.2) from
        funext fun acc ↦ by obtain ⟨_, _, _⟩ := acc; rfl, foldl_triple]
    simp only [zero_add]
    rfl
  have hz : ∀ i, M ≤ i → ∀ j < 2, tableOf a (2 * i + j) = 0 ∧ tableOf b (2 * i + j) = 0 ∧
      tableOf c (2 * i + j) = 0 := fun i hi j hj ↦
    ⟨tableOf_out (by omega), tableOf_out (by omega), tableOf_out (by omega)⟩
  have hg : ∀ i, M ≤ i → g i = (0, 0, 0) := fun i hi ↦ by
    obtain ⟨a0, b0, c0⟩ := hz i hi 0 (by norm_num)
    obtain ⟨a1, b1, c1⟩ := hz i hi 1 (by norm_num)
    simp only [add_zero] at a0 b0 c0
    simp only [g, a0, b0, c0, a1, b1, c1, add_zero, mul_zero]
  rw [hfold, triplePoly, finsetSum_coeff, finsetSum_coeff, finsetSum_coeff]
  have ext (k : ℕ) (π : E × E × E → E) (h0 : π (0, 0, 0) = 0) : ∑ i ∈ range M, π (g i) = ∑ i ∈ range n, π (g i) :=
    sum_range_extend hn fun i hi ↦ by rw [hg i hi, h0]
  rw [ext 0 (·.1) rfl, ext 0 (·.2.1) rfl, ext 0 (·.2.2) rfl]
  congr 1
  · exact sum_congr rfl fun i _ ↦ (coeff_lin_mul_mul _ _ _ i).1.symm
  congr 1
  · exact sum_congr rfl fun i _ ↦ (coeff_lin_mul_mul _ _ _ i).2.1.symm
  · exact sum_congr rfl fun i _ ↦ (coeff_lin_mul_mul _ _ _ i).2.2.symm

/-! ## Points -/

theorem scale_eq (k : K) (x : E) : Prover.scale k x = ofK k * x := by
  rw [E.mul_def]
  refine E.ext_c ?_ ?_ ?_ <;> simp [Prover.scale]

/-- One step of the kernel. -/
theorem eqKernel_append (r : List E) (x : E) :
    Prover.eqKernel (r ++ [x]) = (Prover.eqKernel r).map (· * (1 + x)) ++ (Prover.eqKernel r).map (· * x) := by
  simp [Prover.eqKernel, List.foldl_append]

theorem size_eqKernel (r : List E) : (Prover.eqKernel r).size = 2 ^ r.length := by
  induction r using List.reverseRecOn with
  | nil => rfl
  | append_singleton r x ih => rw [eqKernel_append]; simp [ih, pow_succ]; ring

theorem eqAt_singleton (x : E) : eqAt [x] 0 = 1 + x ∧ eqAt [x] 1 = x := by
  simp [eqAt_eq_prod]

theorem eqKernel_getD (r : List E) {i : ℕ} (hi : i < 2 ^ r.length) : (Prover.eqKernel r).getD i 0 = eqAt r i := by
  induction r using List.reverseRecOn generalizing i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    simp [Prover.eqKernel, eqAt]
  | append_singleton r x ih =>
    have hs := size_eqKernel r
    rw [List.length_append, List.length_singleton, pow_succ] at hi
    rw [eqKernel_append, Array.getD_eq_getD_getElem?]
    by_cases h : i < 2 ^ r.length
    · rw [Array.getElem?_append_left (by simp [hs, h]), Array.getElem?_map,
        show i = i + 2 ^ r.length * 0 by ring, eqAt_append r [x] (by simpa using h), (eqAt_singleton x).1,
        ← ih (by simpa using h)]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show i < (Prover.eqKernel r).size by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 ^ r.length := ⟨i - 2 ^ r.length, by omega⟩
      have hj : j < 2 ^ r.length := by omega
      rw [Array.getElem?_append_right (by simp [hs]), Array.getElem?_map, show j + 2 ^ r.length = j + 2 ^ r.length * 1
        by ring, eqAt_append r [x] hj, (eqAt_singleton x).2, ← ih hj]
      simp [Array.getD_eq_getD_getElem?, hs, Array.getElem?_eq_getElem (show j < (Prover.eqKernel r).size by omega)]

theorem kernelDot_eq (kernel : Array E) (w : ℕ → K) :
    Prover.kernelDot kernel w = ∑ i ∈ range kernel.size, kernel.getD i 0 * ofK (w i) := by
  rw [Prover.kernelDot, foldl_add_range, zero_add]
  exact sum_congr rfl fun i _ ↦ by rw [scale_eq, mul_comm]

/-- **`wordsAt` is `rowValue`.** -/
theorem wordsAt_eq (w : ℕ → K) (r : List E) : Prover.wordsAt w r = rowValue (fun i ↦ ofK (w i)) r := by
  rw [Prover.wordsAt, kernelDot_eq, rowValue, size_eqKernel]
  exact sum_congr rfl fun i hi ↦ by rw [eqKernel_getD r (mem_range.mp hi)]

theorem digitAt_succ (z : E) : ∀ j, digitAt (z * z + z) j = digitAt z (j + 1)
  | 0 => by simp [digitAt, pow_two]
  | j + 1 => by
    show digitAt (z * z + z) j ^ 2 + digitAt (z * z + z) j = _
    rw [digitAt_succ z j]; rfl

theorem chain_eq : ∀ (n : ℕ) (z : E), Spec.Membership.chain z n = (List.range n).map (digitAt z)
  | 0, _ => rfl
  | n + 1, z => by
    rw [Spec.Membership.chain, chain_eq n, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg₂ _ rfl (List.map_congr_left fun j _ ↦ digitAt_succ z j)

end Pi1.Proof.Honest

end
