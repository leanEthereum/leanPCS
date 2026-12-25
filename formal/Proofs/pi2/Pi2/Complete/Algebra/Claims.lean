module

public import Pi2.Complete.Algebra.BadT
import Pi2.Complete.Algebra.Honest
public import Pi2.Complete.Algebra.QPoly
import Pi2.Sound.CircuitSetup

/-!
# The honest fold values, `σ(t)` and the claims on `W` and the setup

The prover's fold values (`Spec.Pi2.foldValues`) are the true ones of `W`'s committed table (`Pi2.Sound.foldValues`,
`foldValues_honest`), its `σ(t)` the setup's polynomial at `t` (`sigmaAt_honest`); so D8t's claims on `W` and the setup
hold on the committed words (`witness_claim_honest`, `setup_claim_honest`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial Spec.Field Spec.Verifier LeanPcs.Protocol.Verifier Spec Spec.Pi2 Pi2.Piop Pi2.Sound

local notation "sq" => QuotientSecurity.sq

/-- **A claim value on words given by a function** is `mleAt` of them. -/
theorem multilinearEval_range {n : Nat} (f : Nat → K) (pt : List E) (hp : pt.length = n) :
    multilinearEval ((List.range (2 ^ n)).map fun j ↦ ofK (f j)) pt =
      mleAt n (fun j ↦ ofK (f j)) (fun l ↦ pt.getD l 0) := by
  have h := multilinearEval_eq_mleAt (Vector.ofFn fun i : Fin (2 ^ n) ↦ f i) pt hp
  have hl : (Vector.ofFn fun i : Fin (2 ^ n) ↦ f i).toList.map ofK = (List.range (2 ^ n)).map fun j ↦ ofK (f j) := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp
  rw [hl] at h
  rw [h]
  refine mleAt_congr _ (fun k hk ↦ ?_) _
  simp [tableOf, List.getD_eq_getElem?_getD, hk]

/-- `W`'s shape has `logN` variables. -/
theorem witnessShape_n {c : Circuit} (h16 : minLogStack ≤ c.logN) : c.witnessShape.n = c.logN := by
  show max _ _ = _; omega

/-- `W`'s committed table. -/
def wTable (c : Circuit) (w : Array K) : List K := (stackOf c.witnessShape.n (wWordsOf c w)).toList

theorem wTable_getD {c : Circuit} (h16 : minLogStack ≤ c.logN) (w : Array K) {j : Nat} (hj : j < 2 ^ c.logN) :
    (wTable c w).getD j 0 = (wWordsOf c w).getD j 0 :=
  stackOf_getD _ _ (by rw [witnessShape_n h16]; exact hj)

theorem high_getD (t : E) {m r : Nat} (hr : r ≤ m) {l : Nat} (hl : l < m - r) :
    (((digits t m).toList.drop r).take (m - r)).getD l 0 = sq^[r + l] t := by
  rw [digits_toList, digits_drop_take t hr]
  simp [List.getD_eq_getElem?_getD, hl]

/-- **The prover's fold values are the true ones.** -/
theorem foldValues_honest {c : Circuit} (hrm : c.logRow ≤ c.logN) (h16 : minLogStack ≤ c.logN) (w : Array K) (t : E)
    {k : Nat} (hk : k < 2 ^ c.logRow) :
    at! (foldValues (foldInputsOf c w t)).toArray k =
      Pi2.Sound.foldValues c.logN c.logRow (tableOf (wTable c w)) t k := by
  set m := c.logN
  set r := c.logRow
  have hk' : k < (Spec.Pi2.foldValues (foldInputsOf c w t)).length := by
    simpa [Spec.Pi2.foldValues, foldInputsOf] using hk
  simp only [at!, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hk', Option.getD_some]
  simp only [Spec.Pi2.foldValues, foldInputsOf, List.getElem_map, List.getElem_range]
  rw [multilinearEval_range _ _ (by simp [digits_size]; omega)]
  unfold Pi2.Sound.foldValues
  refine (mleAt_congr_x _ _ fun l hl ↦ high_getD t hrm hl).trans (mleAt_congr _ (fun j hj ↦ ?_) _)
  have hb : k + 2 ^ r * j < 2 ^ m := by
    have h1 : 2 ^ r * (j + 1) ≤ 2 ^ r * 2 ^ (m - r) := Nat.mul_le_mul_left _ hj
    rw [← pow_add, Nat.add_sub_cancel' hrm] at h1
    rw [mul_add, mul_one] at h1
    omega
  simp only [tableOf]
  rw [wTable_getD h16 w hb, show j * 2 ^ r + k = k + 2 ^ r * j by ring]

/-- **The prover's `σ(t)` is the setup's polynomial at `t`.** -/
theorem sigmaAt_honest (c : Circuit) (w : Array K) (t : E) :
    sigmaAt (foldInputsOf c w t) = (sigmaPoly c).eval t := by
  unfold sigmaAt foldInputsOf sigmaPoly
  dsimp only
  rw [multilinearEval_range _ _ (by simp [digits_size]), eval_mlePoly]
  refine (mleAt_congr_x _ _ fun l hl ↦ ?_).trans (mleAt_congr _ (fun j hj ↦ ?_) _)
  · rw [digits_toList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hl, List.getElem?_map,
      List.getElem?_range (by omega)]
    rfl
  · simp [tableOf, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-- **D8t's claim on `W` holds on the committed words** at the true fold values. -/
theorem witness_claim_honest {c : Circuit} (hrm : c.logRow ≤ c.logN) (h16 : minLogStack ≤ c.logN) (w : Array K)
    (a : Array E) (rho t : E) (ha : ∀ k < 2 ^ c.logRow, at! a k = Pi2.Sound.foldValues c.logN c.logRow
      (tableOf (wTable c w)) t k) :
    (witnessByValues a rho (digits t c.logN) c.logRow c.logN).2 =
      multilinearEval ((stackOf c.witnessShape.n (wWordsOf c w)).toList.map ofK)
        (witnessByValues a rho (digits t c.logN) c.logRow c.logN).1 := by
  rw [witnessByValues_value, witness_claim_fold_of (witnessShape_n h16) hrm h16 _ a rho t, foldAt_eq_mleAt,
    foldAt_eq_mleAt]
  exact mleAt_congr _ ha _

/-- **D8t's claim on the setup holds on its words.** -/
theorem setup_claim_honest (c : Circuit) (h16 : minLogStack ≤ c.logN) (w : Array K) (t : E) :
    sigmaAt (foldInputsOf c w t) =
      multilinearEval ((setupWords c).toList.map ofK)
        (padded ((digits t c.logN).toList.take c.logN) (stackVars c.logN).2.2) := by
  rw [sigmaAt_honest c, setup_claim_eval_of (Pi2.Sound.setupShape_n h16) h16 (setupWords c) t]
  rfl

/-- **`W`'s polynomial is its committed table's.** -/
theorem wPoly_eq_table {c : Circuit} (h16 : minLogStack ≤ c.logN) (w : Array K) :
    wPoly c.logN w = mlePoly c.logN (tableOf (wTable c w)) := by
  unfold wPoly mlePoly
  refine sum_congr rfl fun k hk ↦ ?_
  simp only [tableOf]
  rw [wTable_getD h16 w (mem_range.mp hk)]
  congr 3
  simp [wWordsOf, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

end Pi2.Complete.Alg

end
