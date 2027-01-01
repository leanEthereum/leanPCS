module

public import Pi1.Proof.HonestFront

/-!
# The honest `Q_W` makes `I_0` zero

`I_0` is `R + w_G Q_W`, where `R` is the batch of the gate table's relations (`relationsP`). `R` reads no column of
`C2`. It is zero on `V_G` if the relations and the lanes hold (`eval_relationsP_tag`), and its degree is below
`2^(G+1)` if the gate table's columns have at most `G` variables (`natDegree_relationsP_lt`). The honest `Q_W` takes
the values of `I_0` on `β_G + V_G` with a zero `C2`, where `w_G` is `1`. These values are `R`, so `R + w_G Q_W` is zero
on `V_(G+1)` and has degree below `2^(G+1)`. Thus it is zero (`gateIdentity_honest`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset Polynomial
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- `R`, the batch of the gate table's relations, `I_0` without `w_G Q_W`. -/
noncomputable def relationsP (T : ℕ → ℕ → E) (L : Layout) (γ : E) : E[X] :=
  ∑ k ∈ range 59, C (γ ^ k) * (Pi1.Ids.digitP L.gateVars /ₘ divisorP L k) * relationP T L k

theorem gateP_eq (T : ℕ → ℕ → E) (L : Layout) (γ : E) :
    gateP T L γ = relationsP T L γ + Pi1.Ids.digitP L.gateVars * limbsP T L.quotient := rfl

variable {L : Layout} (T : ℕ → ℕ → E)

/-- **`R` has degree below `2^(G+1)`** if the operands, the masks and the lanes have at most `G` variables. -/
theorem natDegree_relationsP_lt (hshape : SetupShape L) (hraw : L.raw.length = 50)
    (hvars : ∀ c ∈ L.operands.flatten ++ L.masks ++ L.lanes, c.vars ≤ L.gateVars)
    (hlanes : (L.packs.log + 2) * 2 ^ (L.packs.log + 3) < 2 ^ L.gateVars) (hhG : L.packs.log + 4 ≤ L.gateVars)
    (γ : E) : (relationsP T L γ).natDegree < 2 ^ (L.gateVars + 1) := by
  have hrawv := hshape.raw_vars hraw
  have hop (x : ℕ) : ∀ c ∈ L.operands.getD x [], c.vars ≤ L.gateVars := fun c hc ↦
    hvars c (List.mem_append_left _ (List.mem_append_left _ (mem_flatten_of_getD hc)))
  have hmasks : ∀ c ∈ L.masks, c.vars ≤ L.gateVars := fun c hc ↦
    hvars c (List.mem_append_left _ (List.mem_append_right _ hc))
  have hlanev : ∀ c ∈ L.lanes, c.vars ≤ L.gateVars := fun c hc ↦ hvars c (List.mem_append_right _ hc)
  have hG1 : 2 ^ (L.gateVars + 1) = 2 * 2 ^ L.gateVars := by rw [pow_succ, mul_comm]
  have hh : 2 ^ (L.packs.log + 4) = 2 * 2 ^ (L.packs.log + 3) := by rw [pow_succ, mul_comm]
  have hhG' : 2 ^ (L.packs.log + 4) ≤ 2 ^ L.gateVars := Nat.pow_le_pow_right two_pos hhG
  refine Nat.lt_of_le_sub_one (by positivity) (natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)
  have hk : k < 59 := mem_range.mp hk
  refine (natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_C_mul_le _ _) _)).trans ?_
  rw [natDegree_divByMonic _ (divisorP_monic L k), natDegree_digitP_eq]
  by_cases h9 : k < 9
  · rw [divisorP, ite_eq_left h9, natDegree_digitP_eq, Nat.sub_self, zero_add]
    by_cases h0 : k = 0
    · subst h0
      simp only [relationP, ↓reduceIte]
      have h0 := natDegree_limbsP_lt T (hop 0)
      have h1 := natDegree_limbsP_lt T (hop 1)
      have h2 := natDegree_limbsP_lt T (hop 2)
      have h3 := natDegree_limbsP_lt T (hop 3)
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans ?_) ?_)) ?_) <;> omega
    · simp only [relationP]
      rw [ite_eq_right h0, ite_eq_left h9]
      have hmask := natDegree_columnP_lt T (vars_getD_le hmasks ((k - 1) / 2))
      have hcol := natDegree_columnP_lt T (vars_getD_le (hop ((k - 1) / 2)) (1 + (k - 1) % 2))
      exact natDegree_mul_le.trans (by omega)
  · rw [divisorP, ite_eq_right h9, natDegree_digitP_eq]
    simp only [relationP]
    rw [ite_eq_right (by omega), ite_eq_right h9]
    have hlane := natDegree_columnP_lt T (vars_getD_le hlanev (k - 9))
    have hvalues := natDegree_valuesP_le T (c := L.raw.getD (k - 9) default) (n := L.packs.log + 3)
      (by rw [hrawv _ (getD_mem_of_lt _ (by omega))])
    have hsum := natDegree_add_le (columnP T (L.lanes.getD (k - 9) default)) (valuesP T (L.raw.getD (k - 9) default))
    have hsplit : (L.packs.log + 3 + 1) * 2 ^ (L.packs.log + 3) =
        (L.packs.log + 2) * 2 ^ (L.packs.log + 3) + 2 * 2 ^ (L.packs.log + 3) := by ring
    omega

/-- `Π_(h ≤ j < G) (1 + w_j)` is zero at `ω_i` for `2^h ≤ i < 2^G`. -/
theorem eval_ratioP_tag {h G i : ℕ} (hG : G ≤ 36) (hi : 2 ^ h ≤ i) (hiG : i < 2 ^ G) :
    (ratioP h G).eval (ofK (tag i)) = 0 := by
  have hi0 : i ≠ 0 := by have := Nat.one_le_two_pow (n := h); omega
  have hlog : h ≤ i.log2 ∧ i.log2 < G := ⟨(Nat.le_log2 hi0).mpr hi, (Nat.log2_lt hi0).mpr hiG⟩
  have hlt : i < (1 + 1) * 2 ^ i.log2 := by rw [one_add_one_eq_two, ← pow_succ']; exact Nat.lt_log2_self
  rw [eval_ratioP]
  refine prod_eq_zero (mem_Ico.mpr hlog) ?_
  rw [digitAt_tag (hiG.trans_le (Nat.pow_le_pow_right two_pos hG)), Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt_le (by rw [one_mul]; exact Nat.log2_self_le hi0) hlt, ofK_tag_one]
  exact CharTwo.add_self_eq_zero 1

/-- **`R` is zero on `V_G`** if the gate table's relations and the lanes hold. -/
theorem eval_relationsP_tag (hshape : SetupShape L) (hl : L.lanes.length = 50) (hraw : L.raw.length = 50)
    (hhG : L.packs.log + 4 ≤ L.gateVars) (hG : L.gateVars ≤ 36) (hgate : GateHolds L T) (hlanes : LanesHold L T)
    (γ : E) {i : ℕ} (hi : i < 2 ^ L.gateVars) : (relationsP T L γ).eval (ofK (tag i)) = 0 := by
  rw [relationsP, eval_finsetSum]
  refine sum_eq_zero fun k hk ↦ ?_
  have hk : k < 59 := mem_range.mp hk
  rw [Polynomial.eval_mul, Polynomial.eval_mul]
  by_cases h9 : k < 9
  · obtain ⟨hg, hm⟩ := hgate i hi
    refine mul_eq_zero_of_right _ ?_
    by_cases h0 : k = 0
    · subst h0
      simp only [relationP, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul, eval_limbsP]
      exact hg
    · simp only [relationP, h0, h9, ↓reduceIte, Polynomial.eval_mul, eval_columnP]
      exact hm _ (by omega) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · rw [divByMonic_divisorP_of_ge L hhG h9]
    rcases lt_or_ge i (2 ^ (L.packs.log + 4)) with hih | hih
    · refine mul_eq_zero_of_right _ ?_
      have hr := hshape.raw_vars hraw _ (getD_mem_of_lt default (show k - 9 < L.raw.length by omega))
      simp only [relationP, show k ≠ 0 by omega, h9, ↓reduceIte, Polynomial.eval_add, eval_columnP,
        eval_valuesP]
      rw [hlanes (k - 9) (by omega) i hih, valuesAt_tag T (by omega) (by rw [hr]; exact hih)]
      exact CharTwo.add_self_eq_zero _
    · rw [eval_ratioP_tag hG hih hi, mul_zero, zero_mul]

/-- `I_0` is `R + w_G Q_W`. -/
theorem gateIdentity_eq (hshape : SetupShape L) (hl : L.lanes.length = 50) (hraw : L.raw.length = 50)
    (hhG : L.packs.log + 4 ≤ L.gateVars) (α ζ γ t η : E) : gateIdentity T L ⟨α, ζ, γ, t, η⟩ =
      (relationsP T L γ).eval t + digitAt t L.gateVars * limbsAt T L.quotient t := by
  rw [← eval_gateP T L hshape.masks hshape.operands hl hraw hhG α ζ γ t η, gateP_eq, Polynomial.eval_add,
    Polynomial.eval_mul, eval_limbsP, ← digitAt_eq_eval]

/-- **`I_0` has degree below `2^(G+1)`** if the gate table's columns and `Q_W` have at most `G` variables. -/
theorem natDegree_gateP_lt_succ (hshape : SetupShape L) (hraw : L.raw.length = 50)
    (hvars : ∀ c ∈ L.operands.flatten ++ L.masks ++ L.lanes, c.vars ≤ L.gateVars)
    (hlanes : (L.packs.log + 2) * 2 ^ (L.packs.log + 3) < 2 ^ L.gateVars) (hhG : L.packs.log + 4 ≤ L.gateVars)
    (hq : ∀ c ∈ L.quotient, c.vars = L.gateVars) (γ : E) : (gateP T L γ).natDegree < 2 ^ (L.gateVars + 1) := by
  have hG1 : 2 ^ (L.gateVars + 1) = 2 * 2 ^ L.gateVars := by rw [pow_succ, mul_comm]
  have hQ := natDegree_limbsP_lt T (v := L.gateVars) fun c hc ↦ (hq c hc).le
  rw [gateP_eq]
  refine (natDegree_add_le _ _).trans_lt (max_lt (natDegree_relationsP_lt T hshape hraw hvars hlanes hhG γ)
    (natDegree_mul_le.trans_lt ?_))
  rw [natDegree_digitP_eq]
  omega

end Pi1.Proof.Honest

end
