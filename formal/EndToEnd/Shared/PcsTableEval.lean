-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Extracted from `Soundness/PcsSetup.lean` and `Completeness/E2ECompleteness/PcsHHonest.lean`.
-- Uses leanerVM (https://github.com/Verified-zkEVM/leanerVM, commit 6175f1a0, MIT OR Apache-2.0):
-- `LeanVM.Prover.mleK_eq` and `LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum`.
import PcsQuotient.PcsOpening
import Completeness.Read
import LeanVM.Prover.Mle
import LeanVM.Protocol.Whir.Complete.Tables

/-! # PCS evaluation of arrays and tables -/

namespace Shared.PcsTableEval

open LeanVM LeanVM.Parameters QuotientSecurity

/-- **An array's claim is F1's `mle` of the table it holds.** -/
theorem tableEval_eq_mle {V : ℕ} (A : Array K) (hsz : A.size = 2 ^ V) (c : (Fin V → Bool) → K)
    (hA : ∀ i, A.getD i 0 = Completeness.natTable c i) (p : List E) (hp : p.length = V) :
    PcsQuotient.tableEval A p = mle (fun b ↦ ofK (c b)) (fun k : Fin V ↦ p.getD k 0) := by
  rw [Completeness.mle_eq_tableEvalN]
  have hl : List.ofFn (fun k : Fin V ↦ p.getD k 0) = p := by
    apply List.ext_getElem (by simp [hp])
    intro i h1 h2
    simp [List.getElem?_eq_getElem h2]
  rw [hl, PcsQuotient.tableEval, LeanVM.Prover.mleK_eq,
    LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum V _ _ (by simp [hsz]) hp, Completeness.tableEvalN]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < 2 ^ V := Finset.mem_range.1 hi
  have h2 : (A.toList.map ofK).getD i 0 = ofK (A.getD i 0) := by
    simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, hi', hsz]
  rw [h2, hA]

/-- An array read as a table on `V` digits. -/
def arrTable {V : ℕ} (A : Array K) : (Fin V → Bool) → K := fun b ↦ A.getD (Completeness.idx b) 0

theorem getD_eq_natTable_arr {V : ℕ} (A : Array K) (hsz : A.size = 2 ^ V) (i : ℕ) :
    A.getD i 0 = Completeness.natTable (arrTable (V := V) A) i := by
  unfold Completeness.natTable arrTable
  split_ifs with h
  · rw [Completeness.idx_bitsOf V i h]
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl

/-- **An array's claim is F1's `mle` of the array read on the cube.** -/
theorem tableEval_eq_mle_arr {V : ℕ} (A : Array K) (hsz : A.size = 2 ^ V) (p : List E)
    (hp : p.length = V) :
    PcsQuotient.tableEval A p = mle (fun b ↦ ofK (arrTable (V := V) A b)) (fun k : Fin V ↦ p.getD k 0) :=
  tableEval_eq_mle A hsz _ (getD_eq_natTable_arr A hsz) p hp

end Shared.PcsTableEval
