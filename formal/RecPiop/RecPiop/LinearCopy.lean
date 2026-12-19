-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v7's linear copy argument with virtual pushes
-- (`docs/night/rlcvp.md` §1, §3), the analogue of `Copy.lean` for the rational function with poles at the tags.
import RecPiop.Copy
import RecPiop.Dataflow
import RecPiop.Ports
import RecPiop.Pole

/-!
# π2v7: the linear copy argument (the rational function and its residues)

Every position `i < N` pulls its own value at its own tag `ω_i`, and pushes `push w γ i` (`P_v + κ`, the ports'
fingerprints at the holes) to the tag `ω_{σ i}`, `σ i ∈ [0, N + nP)` (the outside tag `ω_{N+j}` at port `j`'s hole).
The public side of port `j` pulls its public fingerprint `F_j` at the outside tag `ω_{N+j}`. As rational functions of
`α`,

`lcSum + cOf = Σ_{k < N + nP} residue k / (α + ω_k)`,

with the residue at a tag the sum of what is pulled and what is pushed there. **The residues are all zero exactly when
the circuit's relation holds** (`residue_zero_iff`): every non-hole's pull is the push meant for it, every hole is
zero (nothing pushes to a hole), every port's fingerprint is its public one.
-/

set_option linter.unusedSectionVars false

namespace RecPiop

open Finset

namespace Circuit

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F] (G : Circuit F) (ω : ℕ → F)

/-- **The relation of π2v7**: π2v4's (`Satisfies`) and **the holes are zero**. -/
structure Satisfies7 (pub : ℕ → List F) (w : ℕ → F) : Prop where
  sat : G.Satisfies pub w
  holes : ∀ i < G.N, G.IsHole i → w i = 0

/-- **The public side's sum** `c(α) = Σ_j F_j / (α + τ_j)`, `τ_j = ω_{N+j}`. -/
def cOf (pub : ℕ → List F) (γ α : F) : F := ∑ j ∈ range G.nP, G.pubFp γ pub j / (α + ω (G.N + j))

/-- **The positions' sum**. -/
def lcSum (w : ℕ → F) (γ α : F) : F :=
  ∑ i ∈ range G.N, (w i / (α + ω i) + G.push w γ i / (α + ω (G.sigma i)))

/-- **The residue at tag `k`**. -/
def residue (pub : ℕ → List F) (w : ℕ → F) (γ : F) (k : ℕ) : F :=
  (if k < G.N then w k else 0) + ∑ i ∈ range G.N, (if G.sigma i = k then G.push w γ i else 0) +
    (if G.N ≤ k then G.pubFp γ pub (k - G.N) else 0)

variable {G ω}

theorem sigma_lt_nTags (hV : G.Valid) {i : ℕ} (hi : i < G.N) : G.sigma i < G.N + G.nP := by
  by_cases hh : G.IsHole i
  · obtain ⟨j, hj, rfl⟩ := exists_port_of_hole hV hi hh
    rw [hV.sigma_port j hj]
    omega
  · have := (hV.sigma_inside i hi hh).1
    omega

theorem sigma_hole (hV : G.Valid) {i : ℕ} (hi : i < G.N) (hh : G.IsHole i) : ∃ j < G.nP, i = G.port j ∧
    G.sigma i = G.N + j := by
  obtain ⟨j, hj, rfl⟩ := exists_port_of_hole hV hi hh
  exact ⟨j, hj, rfl, hV.sigma_port j hj⟩

/-- **The regrouping**: as one sum over the tags. -/
theorem lcSum_add_cOf (hV : G.Valid) (pub : ℕ → List F) (w : ℕ → F) (γ α : F) :
    G.lcSum ω w γ α + G.cOf ω pub γ α =
      ∑ k ∈ range (G.N + G.nP), G.residue pub w γ k / (α + ω k) := by
  unfold residue
  simp only [add_div, Finset.sum_add_distrib]
  have hA : ∑ k ∈ range (G.N + G.nP), (if k < G.N then w k else 0) / (α + ω k) =
      ∑ i ∈ range G.N, w i / (α + ω i) := by
    rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ range G.nP, (if G.N + x < G.N then w (G.N + x) else 0) / (α + ω (G.N + x)) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp
    rw [h1, add_zero]
    exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
  have hB : ∑ k ∈ range (G.N + G.nP), (∑ i ∈ range G.N, if G.sigma i = k then G.push w γ i else 0) / (α + ω k) =
      ∑ i ∈ range G.N, G.push w γ i / (α + ω (G.sigma i)) := by
    simp only [Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hs : G.sigma i ∈ range (G.N + G.nP) := Finset.mem_range.mpr (sigma_lt_nTags hV (Finset.mem_range.mp hi))
    simp only [ite_div, zero_div]
    rw [Finset.sum_ite_eq (range (G.N + G.nP)) (G.sigma i) (fun k => G.push w γ i / (α + ω k)), if_pos hs]
  have hC : ∑ k ∈ range (G.N + G.nP), (if G.N ≤ k then G.pubFp γ pub (k - G.N) else 0) / (α + ω k) =
      G.cOf ω pub γ α := by
    rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ range G.N, (if G.N ≤ x then G.pubFp γ pub (x - G.N) else 0) / (α + ω x) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [if_neg (by have := Finset.mem_range.mp hx; omega), zero_div]
    rw [h1, zero_add]
    unfold cOf
    exact Finset.sum_congr rfl fun j _ => by simp
  rw [hA, hB, hC]
  unfold lcSum
  rw [Finset.sum_add_distrib]

/-! ## The residues -/

theorem residue_nonhole (hV : G.Valid) (pub : ℕ → List F) (w : ℕ → F) (γ : F) {k : ℕ} (hk : k < G.N)
    (hh : ¬ G.IsHole k) : G.residue pub w γ k = w k + G.push w 0 (G.producer k) := by
  unfold residue
  obtain ⟨hp, hpe⟩ := producer_spec hV hk hh
  rw [if_pos hk, if_neg (by omega), add_zero, Finset.sum_eq_single (G.producer k)]
  · rw [if_pos hpe, G.push_gamma w (producer_not_hole hV hk hh) γ 0]
  · intro i hi hne
    rw [if_neg]
    intro hik
    exact hne (hV.sigma_inj i (Finset.mem_range.mp hi) _ hp (hik.trans hpe.symm))
  · intro h
    exact absurd (Finset.mem_range.mpr hp) h

theorem residue_hole (hV : G.Valid) (pub : ℕ → List F) (w : ℕ → F) (γ : F) {k : ℕ} (hk : k < G.N)
    (hh : G.IsHole k) : G.residue pub w γ k = w k := by
  unfold residue
  rw [if_pos hk, if_neg (by omega), add_zero, Finset.sum_eq_zero, add_zero]
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [if_neg]
  intro hik
  by_cases hih : G.IsHole i
  · obtain ⟨j, hj, -, hs⟩ := sigma_hole hV hi' hih
    omega
  · have := hV.sigma_inside i hi' hih
    rw [hik] at this
    exact this.2 hh

theorem residue_port (hV : G.Valid) (pub : ℕ → List F) (w : ℕ → F) (γ : F) {j : ℕ} (hj : j < G.nP) :
    G.residue pub w γ (G.N + j) = G.push w γ (G.port j) + G.pubFp γ pub j := by
  unfold residue
  have hpl := port_lt hV hj
  rw [if_neg (by omega), zero_add, if_pos (by omega), Nat.add_sub_cancel_left,
    Finset.sum_eq_single (G.port j)]
  · rw [if_pos (hV.sigma_port j hj)]
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    rw [if_neg]
    intro hik
    by_cases hih : G.IsHole i
    · obtain ⟨j', hj', rfl, hs⟩ := sigma_hole hV hi' hih
      have : j' = j := by omega
      subst this
      exact hne rfl
    · have := (hV.sigma_inside i hi' hih).1
      omega
  · intro h
    exact absurd (Finset.mem_range.mpr hpl.1) h

/-- **The residues are all zero exactly when the relation holds**, with the ports' fingerprints at `γ`. -/
theorem residue_zero_iff (hV : G.Valid) (pub : ℕ → List F) (w : ℕ → F) (γ : F) :
    (∀ k < G.N + G.nP, G.residue pub w γ k = 0) ↔
      (∀ i < G.N, ¬ G.IsHole i → w (G.sigma i) = G.push w 0 i) ∧ (∀ i < G.N, G.IsHole i → w i = 0) ∧
        ∀ j < G.nP, G.push w γ (G.port j) = G.pubFp γ pub j := by
  constructor
  · intro h
    refine ⟨fun i hi hh => ?_, fun i hi hh => ?_, fun j hj => ?_⟩
    · obtain ⟨hs, hsh⟩ := hV.sigma_inside i hi hh
      have := h (G.sigma i) (by omega)
      rw [residue_nonhole hV pub w γ hs hsh, producer_sigma hV hi hh] at this
      exact CharTwo.add_eq_zero.mp this
    · have := h i (by omega)
      rwa [residue_hole hV pub w γ hi hh] at this
    · have := h (G.N + j) (by omega)
      rw [residue_port hV pub w γ hj] at this
      exact CharTwo.add_eq_zero.mp this
  · rintro ⟨h1, h2, h3⟩ k hk
    by_cases hkN : k < G.N
    · by_cases hh : G.IsHole k
      · rw [residue_hole hV pub w γ hkN hh]
        exact h2 k hkN hh
      · rw [residue_nonhole hV pub w γ hkN hh]
        obtain ⟨hp, hpe⟩ := producer_spec hV hkN hh
        have := h1 _ hp (producer_not_hole hV hkN hh)
        rw [hpe] at this
        rw [this]
        exact CharTwo.add_self_eq_zero _
    · obtain ⟨j, rfl⟩ : ∃ j, k = G.N + j := ⟨k - G.N, by omega⟩
      rw [residue_port hV pub w γ (by omega), h3 j (by omega)]
      exact CharTwo.add_self_eq_zero _


/-! ## The state after `α, γ` and its counting -/

variable (ω) in
/-- **The state after `α, γ`** (π2v7): some `h` on `V_m` meets `h D = w (α + σ) + push (α + x)` at every position
and sums to the public side's `c(α)`, or `α` is a pole (a tag). -/
def LCOK (pub : ℕ → List F) (w : ℕ → F) (α γ : F) : Prop :=
  (∃ h : ℕ → F, (∀ i < G.N, h i * ((α + ω i) * (α + ω (G.sigma i))) =
      w i * (α + ω (G.sigma i)) + G.push w γ i * (α + ω i)) ∧ ∑ i ∈ range G.N, h i = G.cOf ω pub γ α) ∨
    ∃ k < G.N + G.nP, α = ω k

/-- Away from the poles, the state's `h` gives `lcSum = c(α)`. -/
theorem lcSum_eq_of_ok (hV : G.Valid) {pub : ℕ → List F} {w : ℕ → F} {α γ : F}
    (hα : ∀ k < G.N + G.nP, α + ω k ≠ 0)
    (h : ∃ h : ℕ → F, (∀ i < G.N, h i * ((α + ω i) * (α + ω (G.sigma i))) =
      w i * (α + ω (G.sigma i)) + G.push w γ i * (α + ω i)) ∧ ∑ i ∈ range G.N, h i = G.cOf ω pub γ α) :
    G.lcSum ω w γ α = G.cOf ω pub γ α := by
  obtain ⟨hv, hid, hsum⟩ := h
  rw [← hsum]
  unfold lcSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h1 := hα i (by omega)
  have h2 := hα _ (sigma_lt_nTags hV hi')
  have := hid i hi'
  rw [div_add_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2)]
  linear_combination (-1 : F) * this

omit [CharP F 2] [DecidableEq F] in
/-- Pairs counted by their second coordinate. -/
theorem card_pair_le [Fintype F] (P : F × F → Prop) [DecidablePred P] (c : ℕ)
    (h : ∀ γ : F, (Finset.univ.filter fun α : F => P (α, γ)).card ≤ c) :
    (Finset.univ.filter P).card ≤ c * Fintype.card F := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : F × F => v.2) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _]
  calc ∑ γ : F, ((Finset.univ.filter P).filter fun v => v.2 = γ).card ≤ ∑ _γ : F, c := by
        refine Finset.sum_le_sum fun γ _ => ?_
        have hsub : ((Finset.univ.filter P).filter fun v => v.2 = γ) ⊆
            (Finset.univ.filter fun α : F => P (α, γ)).image fun α => (α, γ) := by
          intro v hv
          rw [Finset.mem_filter, Finset.mem_filter] at hv
          refine Finset.mem_image.mpr ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [← hv.2]; exact hv.1.2
          · rw [← hv.2]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (h γ))
    _ = c * Fintype.card F := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

open Classical in
/-- **The linear copy argument's soundness, counting form** (`rlcvp.md` §3 step 4). If the witness does not satisfy
the relation (π2v7), at most `(2N + 2 nP − 1 + Σ_j d_j)·|F|` pairs `(α, γ)` reach `LCOK`: `(N + nP)|F|` where `α` is a
pole, `(N + nP − 1)|F|` where the rational function is zero but not identically, `d_j |F|` where port `j`'s limbs
differ but their fingerprints agree at `γ` (`hbind`). -/
theorem card_lcOK_le [Fintype F] (hV : G.Valid)
    (hω : ∀ a < G.N + G.nP, ∀ b < G.N + G.nP, ω a = ω b → a = b) (pub : ℕ → List F) (w : ℕ → F) (d : ℕ → ℕ)
    (hbind : ∀ j < G.nP, G.limbVals w j ≠ pub j →
      (Finset.univ.filter fun γ : F => G.push w γ (G.port j) = G.pubFp γ pub j).card ≤ d j)
    (hns : ¬ G.Satisfies7 pub w) :
    (Finset.univ.filter fun v : F × F => G.LCOK ω pub w v.1 v.2).card ≤
      (2 * G.N + 2 * G.nP - 1 + ∑ j ∈ range G.nP, d j) * Fintype.card F := by
  set Bad : F → Prop := fun γ => ∃ j < G.nP, G.limbVals w j ≠ pub j ∧ G.push w γ (G.port j) = G.pubFp γ pub j
    with hBad
  set E1 := Finset.univ.filter fun v : F × F => ∃ k < G.N + G.nP, v.1 = ω k
  set E2 := Finset.univ.filter fun v : F × F => Bad v.2
  set E3 := Finset.univ.filter fun v : F × F => (∀ k < G.N + G.nP, v.1 + ω k ≠ 0) ∧ ¬ Bad v.2 ∧
    ∑ k ∈ range (G.N + G.nP), G.residue pub w v.2 k / (v.1 + ω k) = 0
  have hsub : (Finset.univ.filter fun v : F × F => G.LCOK ω pub w v.1 v.2) ⊆ E1 ∪ E2 ∪ E3 := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨-, hv⟩ := hv
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hb : Bad v.2
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
    by_cases hpole : ∃ k < G.N + G.nP, v.1 = ω k
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpole⟩))
    right
    have hα : ∀ k < G.N + G.nP, v.1 + ω k ≠ 0 := fun k hk h0 => hpole ⟨k, hk, CharTwo.add_eq_zero.mp h0⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα, hb, ?_⟩
    rcases hv with hv | hv
    · have := lcSum_eq_of_ok hV hα hv
      rw [← lcSum_add_cOf hV pub w, this]
      exact CharTwo.add_self_eq_zero _
    · exact absurd hv hpole
  have c1 : E1.card ≤ (G.N + G.nP) * Fintype.card F := by
    have : E1 ⊆ ((range (G.N + G.nP)).image ω) ×ˢ (Finset.univ : Finset F) := by
      intro v hv
      obtain ⟨k, hk, he⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, he.symm⟩,
        Finset.mem_univ _⟩
    refine (Finset.card_le_card this).trans ?_
    rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans (Finset.card_range _).le)
  have c2 : E2.card ≤ (∑ j ∈ range G.nP, d j) * Fintype.card F := by
    set B := (range G.nP).biUnion fun j => Finset.univ.filter fun γ : F =>
      G.limbVals w j ≠ pub j ∧ G.push w γ (G.port j) = G.pubFp γ pub j
    have hB : B.card ≤ ∑ j ∈ range G.nP, d j := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j hj => ?_)
      by_cases hne : G.limbVals w j ≠ pub j
      · exact (Finset.card_le_card fun γ hγ => by
          have := (Finset.mem_filter.mp hγ).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2⟩).trans (hbind j (Finset.mem_range.mp hj) hne)
      · rw [Finset.filter_false_of_mem fun γ _ h => hne h.1]
        exact Nat.zero_le _
    have : E2 ⊆ (Finset.univ : Finset F) ×ˢ B := by
      intro v hv
      obtain ⟨j, hj, hne⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩⟩
    refine (Finset.card_le_card this).trans ?_
    rw [Finset.card_product, Finset.card_univ, mul_comm]
    exact Nat.mul_le_mul_right _ hB
  have c3 : E3.card ≤ (G.N + G.nP - 1) * Fintype.card F := by
    refine card_pair_le _ _ fun γ => ?_
    by_cases hb : Bad γ
    · rw [Finset.filter_false_of_mem fun α _ h => h.2.1 hb]
      exact Nat.zero_le _
    have hex : ∃ k ∈ range (G.N + G.nP), G.residue pub w γ k ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨h1, h2, h3⟩ := (residue_zero_iff hV pub w γ).mp fun k hk => hall k (Finset.mem_range.mpr hk)
      refine hns ⟨⟨h1, fun j hj => ?_⟩, h2⟩
      by_contra hne
      exact hb ⟨j, hj, hne, h3 j hj⟩
    have hinj : Set.InjOn ω ((range (G.N + G.nP) : Finset ℕ) : Set ℕ) := fun a ha b hb' h =>
      hω a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb') h
    refine (Finset.card_le_card fun α hα => ?_).trans
      ((card_poleSum_eq_zero_le (range (G.N + G.nP)) ω (G.residue pub w γ) hinj hex).trans
        (by rw [Finset.card_range]))
    obtain ⟨h1, -, h3⟩ := (Finset.mem_filter.mp hα).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => h1 k (Finset.mem_range.mp hk),
      h3⟩
  calc _ ≤ (E1 ∪ E2 ∪ E3).card := Finset.card_le_card hsub
    _ ≤ E1.card + E2.card + E3.card := (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ (G.N + G.nP) * Fintype.card F + (∑ j ∈ range G.nP, d j) * Fintype.card F +
        (G.N + G.nP - 1) * Fintype.card F := Nat.add_le_add (Nat.add_le_add c1 c2) c3
    _ = _ := by
      have : 1 ≤ G.N := Nat.one_le_two_pow
      rw [← add_mul, ← add_mul]
      congr 1
      omega

end Circuit

end RecPiop
