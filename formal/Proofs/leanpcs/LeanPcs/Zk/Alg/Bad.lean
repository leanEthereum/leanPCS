module

public import LeanPcs.Zk.Alg.Cancel
public import LeanPcs.Zk.Alg.BadConds
public import LeanPcs.Zk.Alg.BadCount

/-!
# The cancelling mask exists outside a small set of challenges

For data in the zero-knowledge layout, a point that hides the data and fold challenges of level `0`
with no coordinate in `K`, every data difference that is zero at the point is cancelled by a mask
difference (`exists_cancelling_masks`), unless the challenges are bad (`Bad`). Few challenges are
bad (`card_bad_le`): at most `15 / |E|` of them.

The same construction moves the last `17` words (the lanes `47 … 63`) of a row that is not opened
by any amount, with no data difference and a view that stays zero (`exists_masks_moving_row`).
-/

@[expose] public section

open Spec.LeanPcs.Zk Spec.LeanPcs

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanPcs.ZkAlg
open LeanVM.Prover (stackWordFast)

/-- A list of `n` elements is the list of its entries. -/
theorem ofFn_getD {n : ℕ} (l : List E) (h : l.length = n) :
    List.ofFn (fun k : Fin n ↦ l.getD k 0) = l := by
  subst h
  refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h₂]

/-- **A mask difference cancels a data difference.** For data of `2^(e+5)` words in the layout, a
point `p` that hides the data, fold challenges `αs` of level `0` with no coordinate in `K`, and
challenges that are not bad: for every data difference `δ` that is zero at `p` there are masks
`ρ`, zero where the layout holds the data, such that the view of the table of `δ` and `ρ`
vanishes. -/
theorem exists_cancelling_masks {e R : ℕ} (he : 11 ≤ e) (he' : e + 7 ≤ 64)
    (p : Vector E (e + 5)) (hp : hides p = true) (αs : List E) (hα : αs.length = 6)
    (hαK : ∀ x ∈ αs, inK x = false) (Q : List ℕ) (hQ : Q.length + 2 ≤ 2 ^ lowBits)
    (hbad : ¬ Bad p αs) (δ : Vector K (2 ^ (e + 5)))
    (hδ : multilinearEval (δ.toList.map ofK) p.toList = 0) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (∀ i : Fin (2 ^ (e + 5 + 2)), (dataWord (e + 5) i).isSome → ρ[i] = 0) ∧
        ViewVanishes (e + 5 + 2) R (point p).toList αs Q (table δ ρ) := by
  have hN := conds_of_not_bad he he' p hp αs hα hαK Q hQ hbad
  obtain ⟨ρ, h0, hv⟩ := exists_masks_of_conds (R := R) he' p Q hN δ hδ
  rw [ofFn_getD αs hα] at hv
  exact ⟨ρ, h0, hv⟩

/-- **A mask difference moves a row that is not opened.** Under the hypotheses of
`exists_cancelling_masks`, for a position `π` that is not queried: for every `τ` there are masks
`ρ` such that the view of the table of zero data and `ρ` vanishes and the last `17` words of its
row at `π`, the lanes `47 … 63`, are `τ`. -/
theorem exists_masks_moving_row {e R : ℕ} (he : 11 ≤ e) (he' : e + 7 ≤ 64)
    (hR : e + 1 + R ≤ 64) (p : Vector E (e + 5)) (hp : hides p = true) (αs : List E)
    (hα : αs.length = 6) (hαK : ∀ x ∈ αs, inK x = false) (Q : List ℕ) (π : ℕ)
    (hπ : π < 2 ^ (e + 1 + R)) (hQπ : ∀ q ∈ Q, q < 2 ^ (e + 1 + R) ∧ q ≠ π)
    (hQ : Q.length + 3 ≤ 2 ^ lowBits) (hbad : ¬ Bad p αs) (τ : Fin 17 → K) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (∀ i : Fin (2 ^ (e + 5 + 2)), (dataWord (e + 5) i).isSome → ρ[i] = 0) ∧
        ViewVanishes (e + 5 + 2) R (point p).toList αs Q (table (Vector.replicate _ 0) ρ) ∧
        (stackWordFast (e + 5 + 2) R 64 (table (Vector.replicate _ 0) ρ).toArray π).drop 47 =
          List.ofFn τ := by
  have hN := conds_of_not_bad he he' p hp αs hα hαK (π :: Q)
    (by rw [List.length_cons]; omega) hbad
  obtain ⟨ρ, h0, hv, hτ⟩ := exists_masks_moving_row_of_conds he' hR p Q π hπ hQπ hN τ
  rw [ofFn_getD αs hα] at hv
  exact ⟨ρ, h0, hv, hτ⟩

end LeanPcs.Zk

end
