-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M); `mle_insertNth` follows `formal/QuotientSecurity/Tables.lean`'s `mle_cons` (adapted from leanVM,
-- branch PCS-openings-aggregation, commit 651453c6).
import PcsBridge5.Cells
import PcsQuotient5.Bridge
import SoundPcs.Tables
import PcsBridge.Kc3Deployed
import Completeness.Tables

/-!
# Generic pieces: a coordinate inserted anywhere, lists with an element inserted, columns as `K`-tables

* **`mle_insertNth`**: a coordinate inserted at any position chooses between two halves (as `mle_cons`, `mle_snoc`);
* **`getD_insert`**: the coordinates of `l.take i ++ x :: l.drop i` are `Fin.insertNth i x` of `l`'s;
* `colK`: a column's entries on the cube, in `K` (`SoundPcs.colFn` is their image in `E`).
-/

set_option linter.unusedSectionVars false

open Finset

namespace PcsBridge5

open LeanVM.Parameters LeanVM.Protocol QuotientSecurity

/-! ## A coordinate inserted anywhere -/

section Mle

variable {F : Type*} [Field F] [CharP F 2]

/-- **A coordinate inserted at position `i` chooses between two halves.** -/
theorem mle_insertNth {m : ℕ} (c : (Fin (m + 1) → Bool) → F) (i : Fin (m + 1)) (e : F) (u : Fin m → F) :
    mle c (Fin.insertNth i e u) =
      (1 + e) * mle (fun b => c (Fin.insertNth i false b)) u + e * mle (fun b => c (Fin.insertNth i true b)) u := by
  unfold mle
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Bool) i), Fintype.sum_prod_type]
  have e : ∀ (x : Bool) (b : Fin m → Bool), Fin.insertNthEquiv (fun _ : Fin (m + 1) => Bool) i (x, b) =
      Fin.insertNth i x b := fun _ _ => rfl
  simp only [e, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  rw [Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun b _ => by ring

/-- At a coordinate `0`, the first half. -/
theorem mle_insertNth_zero {m : ℕ} (c : (Fin (m + 1) → Bool) → F) (i : Fin (m + 1)) (u : Fin m → F) :
    mle c (Fin.insertNth i 0 u) = mle (fun b => c (Fin.insertNth i false b)) u := by
  rw [mle_insertNth]; ring

/-- At a coordinate `1`, the second half. -/
theorem mle_insertNth_one {m : ℕ} (c : (Fin (m + 1) → Bool) → F) (i : Fin (m + 1)) (u : Fin m → F) :
    mle c (Fin.insertNth i 1 u) = mle (fun b => c (Fin.insertNth i true b)) u := by
  rw [mle_insertNth, CharTwo.add_self_eq_zero]; ring

end Mle

/-! ## Lists with an element inserted -/

/-- **The coordinates of a list with `x` inserted at `i`** are `Fin.insertNth i x` of the list's. -/
theorem getD_insert (l : List E) {m : ℕ} (hl : l.length = m) (i : ℕ) (hi : i ≤ m) (x : E) :
    (fun k : Fin (m + 1) => (l.take i ++ x :: l.drop i).getD k 0) =
      Fin.insertNth ⟨i, by omega⟩ x (fun k : Fin m => l.getD k 0) := by
  have htk : (l.take i).length = i := by rw [List.length_take]; omega
  funext k
  refine Fin.succAboveCases ⟨i, by omega⟩ ?_ (fun j => ?_) k
  · rw [Fin.insertNth_apply_same]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [htk]), htk, Nat.sub_self]
    rfl
  · rw [Fin.insertNth_apply_succAbove]
    simp only [List.getD_eq_getElem?_getD]
    by_cases hj : (j : ℕ) < i
    · have e : ((⟨i, by omega⟩ : Fin (m + 1)).succAbove j : ℕ) = j := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hj])]; rfl
      rw [e, List.getElem?_append_left (by rw [htk]; exact hj), List.getElem?_take_of_lt hj]
    · have e : ((⟨i, by omega⟩ : Fin (m + 1)).succAbove j : ℕ) = j + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; rfl
      rw [e, List.getElem?_append_right (by rw [htk]; omega), htk,
        show (j : ℕ) + 1 - i = (j - i) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
        show i + (j - i) = j by omega]

/-- The coordinates of a list with a last element appended (`Compose.Reduce.getD_snoc_fun`). -/
theorem getD_snoc (l : List E) {m : ℕ} (hl : l.length = m) (x : E) :
    (fun k : Fin (m + 1) => (l ++ [x]).getD k 0) = Fin.snoc (fun k : Fin m => l.getD k 0) x :=
  Compose.Reduce.getD_snoc_fun l hl x

/-! ## Columns as `K`-tables -/

/-- **A column's entries on the cube, in `K`**: the entry whose index has bits `b`. -/
def colK {n : ℕ} (q : Column n) (b : Fin n → Bool) : K := q.values.toArray.getD (Completeness.idx b) 0

theorem bitsToNat_eq_idx {m : ℕ} (b : Fin m → Bool) :
    LeanVM.Protocol.Whir.bitsToNat b = Completeness.idx b := by
  rw [LeanVM.Protocol.Whir.bitsToNat, Completeness.idx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases b k <;> simp

/-- `SoundPcs.colFn` is `colK` read in `E`. -/
theorem colFn_eq {n : ℕ} (q : Column n) : SoundPcs.colFn q = fun b => ofK (colK q b) := by
  funext b
  have hl : Completeness.idx b < 2 ^ n := Completeness.idx_lt b
  unfold SoundPcs.colFn Compose.tabFn colK
  simp [Fin.getElem_fin, LeanVM.Protocol.Whir.bitsEquiv_val, bitsToNat_eq_idx, Array.getD_eq_getD_getElem?, hl]

/-- **A column's claim is `mle` of its `K`-table read in `E`.** -/
theorem colEval_eq {n : ℕ} (q : Column n) (p : List E) (hp : p.length = n) :
    WhirBridge.Pcs.colEval q p = mle (fun b => ofK (colK q b)) (fun k : Fin n => p.getD k 0) := by
  rw [SoundPcs.colEval_eq_mle q p hp, colFn_eq]

end PcsBridge5
