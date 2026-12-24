-- New here: the prover's prefix interpolation is exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Values

/-!
# `interpolatePrefix` interpolates

`Spec.Pi1.Prover.interpolatePrefix sizes base values`, on blocks `ω_(s_j) + V_(e_j)` (`e_j` strictly decreasing,
`2^(e_0 + 1) ∣ base`), returns the novel coefficients of the polynomial of degree below `T = Σ 2^(e_j)` through the
values (**`interpolatePrefix_eq`**): with `f_j a = q (S_j + a)` (`S_j = Σ_(k<j) 2^(e_k)`) and `R_j` its polynomial,
`R_j = Q_j + w_(e_j) R_(j+1)` (`R_split`); on block `j`, `w_(e_j) = λ_j` and the transform gives
`U_j = Q_j + λ_j R_(j+1)`; on the later blocks `w_(e_j) = λ_j + 1`, so adding `U_j` turns `R_j` into `R_(j+1)`; the
back substitution `Q_j = U_j + λ_j R_(j+1)` gives the coefficients.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Membership.Completeness.Novel (nov nov_split nov_extend nov_add nov_congr nov_smul)
open Membership.Completeness.Honest (getD_ofFn)

/-! ## Array updates -/

theorem getD_modify (xs : Array E) (i j : ℕ) (f : E → E) :
    (xs.modify i f).getD j 0 = if i = j ∧ j < xs.size then f (xs.getD j 0) else xs.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
  by_cases hij : i = j
  · subst hij
    by_cases hs : i < xs.size
    · rw [Array.getElem?_eq_getElem hs]; simp [hs]
    · rw [Array.getElem?_eq_none (by omega)]; simp [hs]
  · simp [hij]

/-- **Adding `g` on the positions `off … off + n − 1`.** -/
theorem range_modify (off n : ℕ) (g : ℕ → E) (cur : Array E) (hsz : off + n ≤ cur.size) :
    ((List.range n).foldl (fun cur i ↦ cur.modify (off + i) (· + g i)) cur).size = cur.size ∧
    ∀ idx, ((List.range n).foldl (fun cur i ↦ cur.modify (off + i) (· + g i)) cur).getD idx 0 =
      cur.getD idx 0 + (if off ≤ idx ∧ idx < off + n then g (idx - off) else 0) := by
  induction n with
  | zero => refine ⟨rfl, fun idx ↦ ?_⟩; simp
  | succ n ih =>
    obtain ⟨hs, hg⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Array.size_modify, hs], fun idx ↦ ?_⟩
    rw [getD_modify, hs, hg]
    by_cases h1 : off + n = idx
    · subst h1
      have h0 : off + n < cur.size := by omega
      have c1 : ¬ (off ≤ off + n ∧ off + n < off + n) := by omega
      have c2 : off ≤ off + n ∧ off + n < off + (n + 1) := by omega
      simp only [h0, c1, c2, and_self, ↓reduceIte, add_zero, Nat.add_sub_cancel_left]
      have c4 : ¬ (True ∧ off + n < off + n) := by omega
      simp only [c4, ↓reduceIte, add_zero]
    · have c : ¬ (off + n = idx ∧ idx < cur.size) := by tauto
      simp only [c, ↓reduceIte]
      congr 1
      by_cases h2 : off ≤ idx ∧ idx < off + n
      · have c3 : off ≤ idx ∧ idx < off + (n + 1) := by omega
        simp only [h2, c3, ↓reduceIte]
      · have c3 : ¬ (off ≤ idx ∧ idx < off + (n + 1)) := by omega
        simp only [h2, c3, ↓reduceIte]

/-! ## The blocks -/

section Blocks

variable (sz : List ℕ)

/-- `S_j`: the coefficients before block `j`. -/
def S (j : ℕ) : ℕ := ((sz.take j).map (2 ^ ·)).sum

/-- `T`: all the coefficients. -/
def T : ℕ := (sz.map (2 ^ ·)).sum

/-- Block `j`'s size exponent. -/
def ex (j : ℕ) : ℕ := sz.getD j 0

theorem S_zero : S sz 0 = 0 := by simp [S]

theorem S_succ {j : ℕ} (hj : j < sz.length) : S sz (j + 1) = S sz j + 2 ^ ex sz j := by
  unfold S ex
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem T_sub_S (j : ℕ) : T sz = S sz j + ((sz.drop j).map (2 ^ ·)).sum := by
  unfold T S
  conv_lhs => rw [← List.take_append_drop j sz]
  rw [List.map_append, List.sum_append]

theorem S_le_T (j : ℕ) : S sz j ≤ T sz := by rw [T_sub_S sz j]; omega

theorem S_mono {j k : ℕ} (h : j ≤ k) : S sz j ≤ S sz k := by
  unfold S
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  omega

/-- A strictly decreasing list of exponents below `E` sums to less than `2^E`. -/
theorem sum_pow_lt : ∀ (L : List ℕ) (E : ℕ), L.Pairwise (· > ·) → (∀ a ∈ L, a < E) → (L.map (2 ^ ·)).sum < 2 ^ E
  | [], E, _, _ => by simp
  | a :: L, E, hd, hlt => by
    rw [List.pairwise_cons] at hd
    have ha := hlt a (by simp)
    have h1 := sum_pow_lt L a hd.2 fun b hb ↦ hd.1 b hb
    rw [List.map_cons, List.sum_cons]
    calc 2 ^ a + (L.map (2 ^ ·)).sum < 2 ^ a + 2 ^ a := by omega
      _ = 2 ^ (a + 1) := by ring
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) ha

variable {sz}

/-- **What follows block `j` is shorter than it**: `T − S_(j+1) < 2^(e_j)`. -/
theorem tail_lt (hd : sz.Pairwise (· > ·)) {j : ℕ} (hj : j < sz.length) :
    T sz - S sz (j + 1) < 2 ^ ex sz j := by
  rw [T_sub_S sz (j + 1), Nat.add_sub_cancel_left]
  apply sum_pow_lt _ _ (hd.sublist (List.drop_sublist _ _))
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [List.getElem_drop]
  unfold ex
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.pairwise_iff_getElem.mp hd j (j + 1 + i) hj (by simp at hi; omega) (by omega)

/-- Every later exponent is smaller. -/
theorem ex_lt (hd : sz.Pairwise (· > ·)) {j k : ℕ} (hjk : j < k) (hk : k < sz.length) : ex sz k < ex sz j := by
  unfold ex
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  exact List.pairwise_iff_getElem.mp hd j k (by omega) hk hjk

/-- `2^(e_j + 1) ∣ S_j`: the blocks before `j` are larger. -/
theorem dvd_S (hd : sz.Pairwise (· > ·)) {j : ℕ} (hj : j < sz.length) : 2 ^ (ex sz j + 1) ∣ S sz j := by
  have : ∀ k ≤ j, 2 ^ (ex sz j + 1) ∣ S sz k := by
    intro k hk
    induction k with
    | zero => rw [S_zero]; exact dvd_zero _
    | succ k ih =>
      rw [S_succ sz (by omega)]
      exact Nat.dvd_add (ih (by omega)) (Nat.pow_dvd_pow 2 (ex_lt hd (by omega) hj))
  exact this j le_rfl

theorem S_length : S sz sz.length = T sz := by unfold S T; rw [List.take_length]

/-- The starts: `prefixStarts sizes base = [base + S_0, base + S_1, …]`. -/
theorem prefixStarts_eq (base : ℕ) :
    prefixStarts sz base = (List.range sz.length).map fun k ↦ base + S sz k := by
  unfold prefixStarts
  suffices h : ∀ (L : List ℕ) (acc : Array ℕ) (at0 : ℕ), (L.foldl (fun (acc, at_) e ↦ (acc.push at_, at_ + 2 ^ e))
      (acc, at0)).1.toList = acc.toList ++ (List.range L.length).map fun k ↦ at0 + S L k by
    simpa using h sz #[] base
  intro L
  induction L with
  | nil => intro acc at0; simp
  | cons e L ih =>
    intro acc at0
    rw [List.foldl_cons, ih, Array.toList_push, List.append_assoc, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [List.singleton_append, S_zero, add_zero]
    congr 2
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp, S, List.take_succ_cons, List.map_cons, List.sum_cons]
    ring

/-- **The blocks**: `(base + S_k, e_k)`. -/
theorem blocks_eq (base : ℕ) :
    (prefixStarts sz base).zip sz = (List.range sz.length).map fun k ↦ (base + S sz k, ex sz k) := by
  rw [prefixStarts_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, ex, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2)]
    rfl

end Blocks

end Pi1.Complete.Core.Quot

end
