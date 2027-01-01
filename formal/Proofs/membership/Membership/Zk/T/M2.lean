module

public import Membership.Zk.T.Facts

/-!
# Rows of `T`'s tables with uniform masks are distinct

As `LeanPcs.Zk.Step.M2Rows`, with the shifts on the free words of the slot
`(0, 0)` of the partner lanes of the groups `0 … 4` (in `G`), at their first or second cell
(`shiftT`): two leaves are equal with probability at most `1 / |K|^5`, and two planted leaves with
probability at most `m2Error` (`t_m2`).
-/

@[expose] public section

namespace Membership.Zk.T

open LeanPcs Security.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier LeanPcs.Protocol.Whir
  LeanVM.Protocol LeanVM.Protocol.Whir
  LeanPcs.Field
open Base.Ntt (bitsOf)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover LeanPcs LeanPcs.Zk LeanPcs.ZkAlg Membership.Zk.W
open LeanVM.Prover (stackWordFast)
open LeanPcs.Zk.Masked (tDataLen)
open OracleComp
open scoped ENNReal

/-- The bytes of the row of `T`'s table at a position. -/
def leafAtT (δ : Vector K tDataLen) (ρ : Vector K (2 ^ (20 + 6 + 2))) (π : ℕ) : Bytes :=
  (stackWordFast (20 + 6 + 2) 1 64 (tTab (n := 20 + 6) δ ρ).toArray π).flatMap K.toBytes

/-- `T`'s leaves `π` and `π'` of the masks are equal. -/
def CollideT (δ : Vector K tDataLen) (π π' : ℕ) (masks : Vector K (2 ^ (20 + 6 + 2))) : Prop :=
  leafAtT δ masks π = leafAtT δ masks π'

section M2

theorem plantedLeaves_eqT (δ : Vector K tDataLen) (ρ : Vector K (2 ^ (20 + 6 + 2))) :
    Masked.plantedLeaves tZkLayout (20 + 6) 1 δ ρ = (List.range (2 ^ (20 + 6 - 4 + 1))).map (leafAtT δ ρ) :=
  rfl

theorem exists_collideT (δ : Vector K tDataLen) (masks : Vector K (2 ^ (20 + 6 + 2)))
    (h : Masked.PlantedCollide tZkLayout (20 + 6) 1 δ masks) :
    ∃ g ∈ M2.pairs (2 ^ (20 + 6 - 4 + 1)), g.1 ≠ g.2 ∧ CollideT δ g.1 g.2 masks := by
  unfold Masked.PlantedCollide at h
  obtain ⟨π, hπ, π', hπ', hh, hne⟩ : ∃ π ∈ List.range (2 ^ (20 + 6 - 4 + 1)),
      ∃ π' ∈ List.range (2 ^ (20 + 6 - 4 + 1)), leafAtT δ masks π = leafAtT δ masks π' ∧ π ≠ π' := by
    by_contra hc
    push Not at hc
    rw [plantedLeaves_eqT] at h
    exact h (List.Nodup.map_on hc List.nodup_range)
  refine ⟨(π, π'), ?_, hne, hh⟩
  simp only [M2.pairs, List.mem_product]
  exact ⟨hπ, hπ'⟩

/-- A lane of a sum of tables is the sum of the lanes. -/
theorem laneAt_addWords {e : ℕ} (a b : Vector K (2 ^ (e + 7))) (u : Fin 6 → Bool) (y : K) :
    laneAt (addWords a b) u y = laneAt a u y + laneAt b u y := by
  have hc : ∀ h, (fun x ↦ cell (addWords a b) x h u) = (fun x ↦ cell a x h u) + fun x ↦ cell b x h u :=
    fun h ↦ funext fun x ↦ addWords_getElem a b _ _
  simp only [laneAt, laneEval, hc, novel_add]
  ring

/-- The groups `0 … 4`, in `G`. -/
def gFive (i : Fin 5) : Fin 5 → Bool := bitsOf 5 i.val

theorem bitsToNat_gFive (i : Fin 5) : bitsToNat (gFive i) = i.val :=
  bitsToNat_testBit (by have := i.isLt; omega)

/-- Free words `t i` on the slot `(0, 0)` of the partner lane of group `i < 5`, at the cell `x₀`. -/
noncomputable def shiftS (x₀ : Fin 20 → Bool) (t : Fin 5 → K) :
    (Fin 5 → Bool) → (Fin 20 → Bool) → Bool → Bool → K := fun v x'' f₀ f₁ ↦
  if h : f₀ = false ∧ f₁ = false ∧ x'' = x₀ ∧ bitsToNat v < 5 then t ⟨bitsToNat v, h.2.2.2⟩ else 0

theorem shiftS_supp (x₀ : Fin 20 → Bool) (hx₀ : bitsToNat x₀ < 64) (t : Fin 5 → K)
    (v : Fin 5 → Bool) (x'' : Fin 20 → Bool) (f₀ f₁ : Bool) (h : shiftS x₀ t v x'' f₀ f₁ ≠ 0) :
    inD v = true ∨ (inS v = true ∧ bitsToNat x'' < 2 ^ hRunBits) := by
  unfold shiftS at h
  split_ifs at h with hc
  · obtain ⟨-, -, rfl, hv⟩ := hc
    by_cases h4 : bitsToNat v < 4
    · exact .inl (by simp [inD, gD, h4])
    · exact .inr ⟨by simp [inS, gS, show bitsToNat v = 4 by omega], by simpa [hRunBits] using hx₀⟩
  · exact absurd rfl h

/-- **The shift masks**: uniform tables whose `T`-table of no data has the cells `shiftS`. -/
noncomputable def shiftT (x₀ : Fin 20 → Bool) (hx₀ : bitsToNat x₀ < 64) (t : Fin 5 → K) :
    Vector K (2 ^ (20 + 6 + 2)) :=
  (exists_masks_cells (shiftS x₀ t) (fun _ _ ↦ 0) (shiftS_supp x₀ hx₀ t)
    (fun _ _ h ↦ absurd rfl h)).choose

/-- **A shift moves the partner lane of group `i < 5`** by `t i` times the cell's basis
polynomial. -/
theorem laneAt_shiftT (x₀ : Fin 20 → Bool) (hx₀ : bitsToNat x₀ < 64) (t : Fin 5 → K) (i : Fin 5)
    (y : K) :
    laneAt (tTab (n := 20 + 1 + 5) (Vector.replicate _ 0) (shiftT x₀ hx₀ t))
      (Fin.cons true (gFive i)) y = t i * prodW (fun b ↦ hatW 20 b y) 1 x₀ := by
  have hc : ∀ x h u, cell (tTab (n := 20 + 1 + 5) (Vector.replicate _ 0) (shiftT x₀ hx₀ t)) x h u =
      tCells (fun _ _ _ _ ↦ 0) (shiftS x₀ t) (fun _ _ ↦ 0) x h u := fun x h u ↦ by
    unfold shiftT
    rw [(exists_masks_cells (shiftS x₀ t) (fun _ _ ↦ 0) (shiftS_supp x₀ hx₀ t)
      (fun _ _ h ↦ absurd rfl h)).choose_spec, tD_zero]
  rw [laneAt_tCells _ _ _ _ hc]
  have hz : ∀ y', laneEval (hatW 20) (fun _ : Fin 20 → Bool ↦ (0 : K)) y' = 0 := fun y' ↦
    laneEval_zero _ y'
  have hv : bitsToNat (gFive i) < 5 := by rw [bitsToNat_gFive]; exact i.isLt
  have hS : ∀ f₀ f₁, (fun x'' ↦ shiftS x₀ t (gFive i) x'' f₀ f₁) =
      fun x'' ↦ if f₀ = false ∧ f₁ = false ∧ x'' = x₀ then t i else 0 := fun f₀ f₁ ↦ by
    funext x''
    unfold shiftS
    by_cases hc : f₀ = false ∧ f₁ = false ∧ x'' = x₀
    · rw [dite_eq_left ⟨hc.1, hc.2.1, hc.2.2, hv⟩, ite_eq_left hc]
      congr 1; exact Fin.ext (bitsToNat_gFive i)
    · rw [dite_eq_right (fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1⟩), ite_eq_right hc]
  simp only [rowDS, dsPart, Fin.cons_zero, Bool.true_eq_false, ↓reduceIte, Fin.tail_cons, hS,
    hz, mul_zero, add_zero]
  simp only [laneEval, LeanPcs.ZkAlg.novel, sum_bool]
  rw [Finset.sum_eq_single x₀ (fun x'' _ hx ↦ by simp [hx]) (by simp)]
  simp

/-- `T`'s table of shifted masks: the table and the shift's table of no data. -/
theorem tTab_shift (δ : Vector K tDataLen) (ρ b : Vector K (2 ^ (20 + 6 + 2))) :
    tTab (n := 20 + 6) δ (addWords ρ b) =
      addWords (tTab (n := 20 + 6) δ ρ) (tTab (n := 20 + 6) (Vector.replicate _ 0) b) := by
  rw [← tTab_add, addWords_zero]

/-- **Two leaves of `T`'s table are equal rarely**: with probability at most one over the shifts of five partner
lanes. -/
theorem collide_pair_le_T (δ : Vector K tDataLen) {π π' : ℕ} (hπ : π < 2 ^ (20 + 1 + 1 + 1))
    (hπ' : π' < 2 ^ (20 + 1 + 1 + 1)) (hππ : π ≠ π') :
    Pr{let masks ← LeanPcs.Zk.masksLaw (20 + 6 + 2)}[CollideT δ π π' masks] ≤
      ((Fintype.card (Fin 5 → K) : ℝ≥0∞))⁻¹ := by
  have hsec : bitsToNat (M2.second 20) < 64 := by
    have : bitsToNat (M2.second 20) = 1 := by
      unfold bitsToNat M2.second
      rw [Finset.sum_eq_single ⟨0, by norm_num⟩ (fun b _ hb ↦ by
        have : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
        simp [this]) (by simp)]
      simp
    omega
  have hbij : ∀ (x₀ : Fin 20 → Bool) (hx₀ : bitsToNat x₀ < 64) (t : Fin 5 → K),
      Function.Bijective fun ρ : Vector K (2 ^ (20 + 6 + 2)) ↦ addWords ρ (shiftT x₀ hx₀ t) :=
    fun x₀ hx₀ t ↦ Function.Involutive.bijective fun ρ ↦ addWords_cancel_right ρ _
  have hlane : ∀ (ρ b : Vector K (2 ^ (20 + 6 + 2))) u y,
      laneAt (tTab (n := 20 + 1 + 5) δ (addWords ρ b)) u y =
        laneAt (tTab (n := 20 + 1 + 5) δ ρ) u y +
          laneAt (tTab (n := 20 + 1 + 5) (Vector.replicate _ 0) b) u y := fun ρ b u y ↦ by
    rw [tTab_shift, laneAt_addWords]
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  have hy : K.ofBits π ≠ K.ofBits π' := fun h ↦ hππ (K.ofBits_injOn
    (lt_of_lt_of_le hπ (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (lt_of_lt_of_le hπ' (Nat.pow_le_pow_right (by norm_num) (by norm_num))) h)
  refine M2.prEvent_shift_le _ (fun t ρ ↦ addWords ρ (shiftT (M2.second 20) hsec t))
    (fun t ↦ LeanPcs.Zk.masksLaw_map_evalDistEq (hbij _ _ _)) _ fun ρ t t' h h' ↦ ?_
  funext k
  have hl := M2.laneAt_eq_of_bytes_eq (e := 20 + 1) (by norm_num) 1 _ _ hπ hπ' h
    (Fin.cons true (gFive k))
  have hl' := M2.laneAt_eq_of_bytes_eq (e := 20 + 1) (by norm_num) 1 _ _ hπ hπ' h'
    (Fin.cons true (gFive k))
  rw [hlane, hlane, laneAt_shiftT, laneAt_shiftT, M2.prodW_second (by norm_num),
    M2.prodW_second (by norm_num)] at hl hl'
  exact M2.shift_unique (fun hp ↦ hy (M2.normVanishingAt_zero_injective hp)) hl hl'

/-- The number of shifts, `|K|^5 = 2^320`. -/
theorem card_shifts : Fintype.card (Fin 5 → K) = 2 ^ (64 * 5) := by
  rw [Fintype.card_fun, K.card, Fintype.card_fin, ← pow_mul]

/-- **Some pair of leaves of `T`'s tables is equal rarely**: the union bound over the pairs. -/
theorem pairs_collide_le_T (data : Vector K tDataLen) (N : ℕ) (hN : N ≤ 2 ^ (20 + 1 + 1 + 1)) :
    Pr{let masks ← LeanPcs.Zk.masksLaw (20 + 6 + 2)}[∃ g ∈ M2.pairs N,
        g.1 ≠ g.2 ∧ CollideT data g.1 g.2 masks] ≤ ENNReal.ofReal LeanPcs.Zk.m2Error := by
  refine (Common.Interactive.prEvent_exists_mem_list_le _ _ _
    (ε := ((Fintype.card (Fin 5 → K) : ℝ≥0∞))⁻¹) fun g hg ↦ ?_).trans ?_
  · by_cases hne : g.1 = g.2
    · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun masks h ↦ h.1 hne) zero_le
    · obtain ⟨π, π'⟩ := g
      simp only [M2.pairs, List.mem_product, List.mem_range] at hg
      exact (prEvent_mono _ _ _ fun masks h ↦ h.2).trans
        (collide_pair_le_T data (lt_of_lt_of_le hg.1 hN) (lt_of_lt_of_le hg.2 hN) hne)
  · have hlen : (M2.pairs N).length * 2 ^ 200 ≤ Fintype.card (Fin 5 → K) := by
      have hp : N ≤ 2 ^ 30 := hN.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      rw [card_shifts]
      simp only [M2.pairs, List.length_product, List.length_range]
      calc N * N * 2 ^ 200
          ≤ 2 ^ 30 * 2 ^ 30 * 2 ^ 200 := by gcongr
        _ = 2 ^ (30 + 30 + 200) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (64 * 5) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hm : ENNReal.ofReal LeanPcs.Zk.m2Error = ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
      unfold LeanPcs.Zk.m2Error
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [hm, ENNReal.le_inv_iff_mul_le]
    calc ((M2.pairs N).length : ℝ≥0∞) *
          (Fintype.card (Fin 5 → K) : ℝ≥0∞)⁻¹ * 2 ^ 200
        = (((M2.pairs N).length * 2 ^ 200 : ℕ) : ℝ≥0∞) *
            (Fintype.card (Fin 5 → K) : ℝ≥0∞)⁻¹ := by
          push_cast
          ring
      _ ≤ (Fintype.card (Fin 5 → K) : ℝ≥0∞) * (Fintype.card (Fin 5 → K) : ℝ≥0∞)⁻¹ := by
          gcongr
      _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)

/-- **Two planted leaves of `T`'s tables are equal rarely** (`ZkLayoutM2` for `tZkLayout`). -/
instance t_m2 : Masked.ZkLayoutM2 tZkLayout where
  plantedCollide {n logInvRate} hv data := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact (prEvent_mono _ _ _ fun masks hc ↦ exists_collideT data masks hc).trans
      (pairs_collide_le_T data _ (by norm_num))

end M2

end Membership.Zk.T

end
