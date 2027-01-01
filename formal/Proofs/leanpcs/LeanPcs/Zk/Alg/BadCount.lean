module

public import LeanPcs.Zk.Alg.Conds
public import LeanPcs.Zk.Alg.Count

/-!
# Few challenges are bad

The bad challenges (`Bad`) are counted among the fold challenges of level `0`: a bad challenge
has one coordinate fixed to one of `15` values, a conjugate of a lane coordinate of the point.
-/

open LeanPCS

@[expose] public section

namespace LeanPcs.Zk

open Spec.Field LeanPcs.Protocol.Whir LeanPcs.ZkAlg Finset LeanPcs.Field

private theorem getD_ofFn {n : ℕ} (f : Fin n → E) (i : ℕ) (h : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

open Classical in
/-- **Few challenges are bad**: among the fold challenges of level `0`, at most `15 |E|^5` of the
`|E|^6` are bad. -/
theorem card_bad_le {e : ℕ} (p : Vector E (e + 5)) :
    (Finset.univ.filter fun c : Fin 6 → E ↦ Bad p (List.ofFn c)).card ≤
      15 * Fintype.card E ^ 5 := by
  classical
  have hΩ : Fintype.card (Fin 6 → E) = Fintype.card E ^ 5 * Fintype.card E := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    ring
  have hpos : 0 < Fintype.card E := Fintype.card_pos
  -- a fold challenge is a conjugate of a lane coordinate of the point
  let SA : Fin 5 × Fin 3 → (Fin 6 → E) → Prop := fun i c ↦
    c ⟨i.1 + 1, by omega⟩ = frob^[i.2] (p.toList.getD (e + i.1) 0)
  have hA : ∀ i ∈ (univ : Finset (Fin 5 × Fin 3)), (univ.filter (SA i)).card * Fintype.card E ≤
      1 * Fintype.card (Fin 6 → E) := fun i _ ↦ by
    have h := card_filter_update (F := E) (ι := Fin 6) (R := Unit) ⟨i.1 + 1, by omega⟩
      (fun c ↦ SA i c.1) 1 fun f q ↦ by
        refine Finset.card_le_one.2 fun x hx y hy ↦ ?_
        simp only [SA, mem_filter, mem_univ, true_and, Function.update_self] at hx hy
        rw [hx, hy]
    have e1 : (univ.filter fun c : (Fin 6 → E) × Unit ↦ SA i c.1).card =
        (univ.filter (SA i)).card :=
      Finset.card_equiv (Equiv.prodPUnit _) (fun x ↦ by simp)
    rwa [e1, Fintype.card_prod, Fintype.card_unit, mul_one] at h
  have hA' := card_filter_exists_mul_le (univ : Finset (Fin 5 × Fin 3)) SA (Fintype.card E)
    (fun _ ↦ 1) hA
  have hBad : ∀ c : Fin 6 → E, Bad p (List.ofFn c) →
      ∃ i ∈ (univ : Finset (Fin 5 × Fin 3)), SA i c := by
    rintro c ⟨b, t, ht⟩
    refine ⟨(b, t), mem_univ _, ?_⟩
    rw [getD_ofFn c _ (show (b : ℕ) + 1 < 6 by omega)] at ht
    exact ht
  have hfin : (univ.filter fun c : Fin 6 → E ↦ Bad p (List.ofFn c)).card * Fintype.card E ≤
      (∑ _i ∈ (univ : Finset (Fin 5 × Fin 3)), 1) * Fintype.card (Fin 6 → E) :=
    (Nat.mul_le_mul_right _ (Finset.card_le_card fun c hc ↦ by
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      simpa using hBad c hc)).trans hA'
  have h15 : (∑ _i ∈ (univ : Finset (Fin 5 × Fin 3)), 1) = 15 := by simp
  rw [h15, hΩ] at hfin
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc _ ≤ _ := hfin
    _ = _ := by ring

end LeanPcs.Zk

end
