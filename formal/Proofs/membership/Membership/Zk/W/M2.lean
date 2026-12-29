module

public import Membership.Zk.W.Extra

/-!
# Rows of `W`'s tables with uniform masks are distinct

As `LeanPcs.Zk.Step.M2Rows` and `LeanPcs.Zk.Step.M1Leaf` (`free_family`), with the
shifts (`M2.bump`) on the data lanes only, whose halves `h = 0` keep masks on their first `2^12`
cells in `W`'s pruned layout: adding `t v` to the first (or second) cell of the half `h = 0` of the
data lane of group `v` adds `t v` times a basis polynomial to the lane (`laneAt_table_bump_W`).

* `collide_pair_le_W`: two leaves, at two positions of one table or of two tables, are equal with
  probability at most `1 / |K|^32`.
* `plantedCollide_le_W`: two planted leaves are equal with probability at most `m2Error`.
* `free_family_W`: `2^2048` masks of no data whose rows at a leaf are pairwise different.
-/

@[expose] public section

namespace Membership.Zk.W

open LeanPcs Security.LeanPcs Spec.Field LeanPcs.Protocol Spec.Verifier LeanPcs.Protocol.Whir LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Prover LeanPcs LeanPcs.Zk Spec.LeanPcs.Zk LeanPcs.ZkAlg LeanPcs.Zk.M2
open Spec.Prover (stackWordFast)
open OracleComp
open scoped ENNReal

variable {e : ℕ}

/-- A shift on the data lanes: `t v` on the data lane of group `v`, zero on the partner lanes. -/
def dataShift (t : (Fin 5 → Bool) → K) : (Fin 6 → Bool) → K := fun u ↦
  if u 0 = false then t (Fin.tail u) else 0

/-- **A lane of `W`'s table of data and shifted masks**: the lane, and `c u` times the basis
polynomial of the cell, for a shift `c` on the lanes of `L` at a cell below `2^12`. -/
theorem laneAt_table_bump_W (δ : Vector K (2 ^ (e + 5))) (ρ : Vector K (2 ^ (e + 5 + 2)))
    (x₀ : Fin e → Bool) (hx₀ : bitsToNat x₀ < 2 ^ runBits) (c : (Fin 6 → Bool) → K)
    (hc : ∀ u, inL u = false → c u = 0) (u : Fin 6 → Bool) (y : K) :
    laneAt (table δ (pruneW (addWords ρ (bump x₀ c)))) u y =
      laneAt (table δ (pruneW ρ)) u y + c u * prodW (fun b ↦ hatW e b y) 1 x₀ := by
  have hcell : ∀ x h, ¬ (h = true ∧ u 0 = false) →
      cell (pruneW (addWords ρ (bump x₀ c))) x h u =
        cell (pruneW ρ) x h u + if x = x₀ ∧ h = false then c u else 0 := fun x h hd ↦ by
    rw [cell_pruneW, cell_pruneW, cell_addWords, cell_bump x₀ c x h u hd]
    by_cases hs : wSupp x h u = true
    · simp only [hs, ↓reduceIte]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, zero_add]
      split_ifs with h1
      · obtain ⟨rfl, rfl⟩ := h1
        have hL : inL u = false := by
          by_contra hL
          exact hs (by simp [wSupp, Bool.not_eq_false _ ▸ hL, hx₀])
        exact (hc u hL).symm
      · rfl
  have h0 : (fun x ↦ cell (table δ (pruneW (addWords ρ (bump x₀ c)))) x false u) =
      (fun x ↦ cell (table δ (pruneW ρ)) x false u) + fun x ↦ if x = x₀ then c u else 0 := by
    funext x
    rw [Pi.add_apply, cell_table, cell_table]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    rw [hcell x false (by simp)]
    simp
  have h1 : (fun x ↦ cell (table δ (pruneW (addWords ρ (bump x₀ c)))) x true u) =
      fun x ↦ cell (table δ (pruneW ρ)) x true u := by
    funext x
    rw [cell_table, cell_table]
    split_ifs with hd
    · rfl
    · rw [hcell x true hd]; simp
  have hs : LeanPcs.ZkAlg.novel (fun b ↦ hatW e b y) (fun x ↦ if x = x₀ then c u else 0) =
      c u * prodW (fun b ↦ hatW e b y) 1 x₀ := by
    simp [LeanPcs.ZkAlg.novel]
  simp only [laneAt, laneEval, h0, h1, novel_add, hs]
  ring

/-- A data shift is zero off `L`. -/
theorem dataShift_of_not_inL (t : (Fin 5 → Bool) → K) (u : Fin 6 → Bool) (hu : inL u = false) :
    dataShift t u = 0 := by
  have : u 0 = true := by
    cases h : u 0
    · simp [inL, h] at hu
    · rfl
  simp [dataShift, this]

/-- The first and the second cells are below `2^12`. -/
theorem bitsToNat_first : bitsToNat (fun _ : Fin e ↦ false) < 2 ^ runBits := by
  simp [bitsToNat]

/-- The second cell is below `2^12`. -/
theorem bitsToNat_second (he0 : 0 < e) : bitsToNat (second e) < 2 ^ runBits := by
  have : bitsToNat (second e) = 1 := by
    unfold bitsToNat second
    rw [Finset.sum_eq_single ⟨0, he0⟩ (fun b _ hb ↦ by
      have : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [this]) (by simp)]
    simp
  rw [this]; simp [runBits, lowBits]

/-- Two data shifts that make two lanes equal at every data lane are one. -/
theorem dataShift_unique {t t' : (Fin 5 → Bool) → K}
    (h : ∀ u, u 0 = false → dataShift t u = dataShift t' u) : t = t' := by
  funext v
  have := h (Fin.cons false v) (by simp)
  simpa [dataShift] using this

/-- `W`'s leaf `π` of the masks `i` and leaf `π'` of the masks `i'` are equal. -/
def CollideW (R : ℕ) (δ : Vector K (2 ^ (e + 5))) (i π i' π' : ℕ)
    (masks : List (Vector K (2 ^ (e + 5 + 2)))) : Prop :=
  Collide R δ i π i' π' (masks.map pruneW)

/-- A collision of masks of which one table is replaced. -/
theorem collideW_modify (R : ℕ) (δ : Vector K (2 ^ (e + 5))) (i π i' π' j : ℕ)
    (g : Vector K (2 ^ (e + 5 + 2)) → Vector K (2 ^ (e + 5 + 2)))
    (masks : List (Vector K (2 ^ (e + 5 + 2)))) :
    CollideW R δ i π i' π' (masks.modify j g) ↔ ∃ ρ ρ', masks[i]? = some ρ ∧
      masks[i']? = some ρ' ∧ leafAt R δ (pruneW (if j = i then g ρ else ρ)) π =
        leafAt R δ (pruneW (if j = i' then g ρ' else ρ')) π' := by
  unfold CollideW Collide
  simp only [List.getElem?_map, List.getElem?_modify]
  cases masks[i]? <;> cases masks[i']? <;> simp

/-- **Two leaves of `W`'s tables are equal rarely**: at two positions of one table, or of two
tables, with probability at most one over the number of shifts of the data lanes. -/
theorem collide_pair_le_W (he : e + 7 ≤ 64) (he0 : 0 < e) {R : ℕ} (hR : e + 1 + R ≤ 64)
    (δ : Vector K (2 ^ (e + 5))) {i π i' π' : ℕ} (hπ : π < 2 ^ (e + 1 + R))
    (hπ' : π' < 2 ^ (e + 1 + R)) (hne : (i, π) ≠ (i', π')) :
    Pr{let masks ← masksLaw (e + 5 + 2)}[CollideW R δ i π i' π' masks] ≤
      ((Fintype.card ((Fin 5 → Bool) → K) : ℝ≥0∞))⁻¹ := by
  have hbij : ∀ (x₀ : Fin e → Bool) (c : (Fin 6 → Bool) → K),
      Function.Bijective fun ρ : Vector K (2 ^ (e + 5 + 2)) ↦ addWords ρ (bump x₀ c) :=
    fun x₀ c ↦ Function.Involutive.bijective fun ρ ↦ addWords_cancel_right ρ _
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  by_cases hi : i = i'
  · subst hi
    have hππ : π ≠ π' := fun h ↦ hne (by rw [h])
    have hy : K.ofBits π ≠ K.ofBits π' := fun h ↦ hππ (K.ofBits_injOn
      (lt_of_lt_of_le hπ (Nat.pow_le_pow_right (by norm_num) hR))
      (lt_of_lt_of_le hπ' (Nat.pow_le_pow_right (by norm_num) hR)) h)
    refine prEvent_shift_le _
      (fun t masks ↦ masks.modify i fun ρ ↦ addWords ρ (bump (second e) (dataShift t)))
      (fun t ↦ masksLaw_modify_evalDistEq i (hbij _ _)) _ fun masks t t' ht ht' ↦ ?_
    rw [collideW_modify] at ht ht'
    obtain ⟨ρ, ρ', h1, h2, h⟩ := ht
    obtain ⟨ρ₂, ρ₂', h3, h4, h'⟩ := ht'
    rw [h1] at h2 h3 h4
    cases h2
    cases h3
    cases h4
    simp only [↓reduceIte] at h h'
    refine dataShift_unique fun u _ ↦ ?_
    have hl := laneAt_eq_of_bytes_eq he R _ _ hπ hπ' h u
    have hl' := laneAt_eq_of_bytes_eq he R _ _ hπ hπ' h' u
    rw [laneAt_table_bump_W δ ρ _ (bitsToNat_second he0) _ (dataShift_of_not_inL t),
      laneAt_table_bump_W δ ρ _ (bitsToNat_second he0) _ (dataShift_of_not_inL t),
      prodW_second he0, prodW_second he0] at hl
    rw [laneAt_table_bump_W δ ρ _ (bitsToNat_second he0) _ (dataShift_of_not_inL t'),
      laneAt_table_bump_W δ ρ _ (bitsToNat_second he0) _ (dataShift_of_not_inL t'),
      prodW_second he0, prodW_second he0] at hl'
    exact shift_unique (fun hp ↦ hy (normVanishingAt_zero_injective hp)) hl hl'
  · refine prEvent_shift_le _
      (fun t masks ↦ masks.modify i' fun ρ ↦ addWords ρ (bump (fun _ ↦ false) (dataShift t)))
      (fun t ↦ masksLaw_modify_evalDistEq i' (hbij _ _)) _ fun masks t t' ht ht' ↦ ?_
    rw [collideW_modify] at ht ht'
    obtain ⟨ρ, ρ', h1, h2, h⟩ := ht
    obtain ⟨ρ₂, ρ₂', h3, h4, h'⟩ := ht'
    rw [h1] at h3
    rw [h2] at h4
    cases h3
    cases h4
    simp only [Ne.symm hi, ↓reduceIte] at h h'
    refine dataShift_unique fun u _ ↦ ?_
    have hl := laneAt_eq_of_bytes_eq he R _ _ hπ hπ' h u
    have hl' := laneAt_eq_of_bytes_eq he R _ _ hπ hπ' h' u
    rw [laneAt_table_bump_W δ ρ' _ bitsToNat_first _ (dataShift_of_not_inL t), prodW_first] at hl
    rw [laneAt_table_bump_W δ ρ' _ bitsToNat_first _ (dataShift_of_not_inL t'), prodW_first] at hl'
    rw [← add_zero (laneAt (table δ (pruneW ρ)) u (K.ofBits π)), ← mul_zero (dataShift t u)] at hl
    rw [← add_zero (laneAt (table δ (pruneW ρ)) u (K.ofBits π)), ← mul_zero (dataShift t' u)] at hl'
    exact shift_unique zero_ne_one hl hl'

/-- The number of data-lane shifts, `|K|^32 = 2^2048`. -/
theorem card_dataShifts : Fintype.card ((Fin 5 → Bool) → K) = 2 ^ (64 * 2 ^ 5) := by
  rw [Fintype.card_fun, K.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]

/-- **Two planted leaves of `W`'s tables are equal rarely**: the leanPCS layout's planted leaves
of `W`'s pruned masks, with probability at most `m2Error` over the masks. -/
theorem plantedCollide_le_W (he : e + 7 ≤ 64) (he0 : 0 < e) {R : ℕ} (hR : e + 1 + R ≤ 30)
    (data : Vector K (2 ^ (e + 5))) :
    Pr{let masks ← masksLaw (e + 5 + 2)}[PlantedCollide (e + 5) R data (masks.map pruneW)] ≤
      ENNReal.ofReal m2Error := by
  have hN : e + 5 - 4 + R = e + 1 + R := by omega
  refine (prEvent_mono_of_support _ _ (fun masks ↦
    ∃ g ∈ M2.pairs zkAttempts (2 ^ (e + 5 - 4 + R)),
      g.1 ≠ g.2 ∧ CollideW R data g.1.1 g.1.2 g.2.1 g.2.2 masks)
    fun masks hm hc ↦ ?_).trans ?_
  · have := M2.exists_collide R data (masks.map pruneW) hc
    rwa [List.length_map, length_of_mem_support_masksLaw hm] at this
  refine (Common.Interactive.prEvent_exists_mem_list_le _ _ _
    (ε := ((Fintype.card ((Fin 5 → Bool) → K) : ℝ≥0∞))⁻¹) fun g hg ↦ ?_).trans ?_
  · by_cases hne : g.1 = g.2
    · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun masks h ↦ h.1 hne) zero_le
    · obtain ⟨⟨i, π⟩, ⟨i', π'⟩⟩ := g
      simp only [M2.pairs, List.mem_product, List.mem_range, hN] at hg
      exact (prEvent_mono _ _ _ fun masks h ↦ h.2).trans
        (collide_pair_le_W he he0 (by omega) data hg.1.2 hg.2.2 hne)
  · have hlen : (M2.pairs zkAttempts (2 ^ (e + 5 - 4 + R))).length * 2 ^ 200 ≤
        Fintype.card ((Fin 5 → Bool) → K) := by
      have hp : 2 ^ (e + 5 - 4 + R) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [card_dataShifts]
      simp only [M2.pairs, List.length_product, List.length_range, zkAttempts]
      calc 2 * 2 ^ (e + 5 - 4 + R) * (2 * 2 ^ (e + 5 - 4 + R)) * 2 ^ 200
          ≤ 2 * 2 ^ 30 * (2 * 2 ^ 30) * 2 ^ 200 := by gcongr
        _ = 2 ^ (30 + 1 + (30 + 1) + 200) := by rw [← pow_succ', ← pow_add, ← pow_add]
        _ ≤ 2 ^ (64 * 2 ^ 5) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hm : ENNReal.ofReal m2Error = ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
      unfold m2Error
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [hm, ENNReal.le_inv_iff_mul_le]
    calc ((M2.pairs zkAttempts (2 ^ (e + 5 - 4 + R))).length : ℝ≥0∞) *
          (Fintype.card ((Fin 5 → Bool) → K) : ℝ≥0∞)⁻¹ * 2 ^ 200
        = (((M2.pairs zkAttempts (2 ^ (e + 5 - 4 + R))).length * 2 ^ 200 : ℕ) : ℝ≥0∞) *
            (Fintype.card ((Fin 5 → Bool) → K) : ℝ≥0∞)⁻¹ := by
          push_cast
          ring
      _ ≤ (Fintype.card ((Fin 5 → Bool) → K) : ℝ≥0∞) *
            (Fintype.card ((Fin 5 → Bool) → K) : ℝ≥0∞)⁻¹ := by
          gcongr
      _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2100 in
/-- **Shifts by masks of no data, free, in `W`'s layout**: a family of `2^2048` masks no two of
which have tables of no data with one row at a given leaf. -/
theorem free_family_W (he : e + 7 ≤ 64) {R : ℕ} (x : ℕ) (hx : x < 2 ^ (e + 1 + R)) :
    ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (e + 5 + 2))),
      2 ^ 1088 ≤ Fintype.card T ∧
        ∀ t t', stackWordFast (e + 5 + 2) R
            (table (Vector.replicate _ 0) (pruneW (κ t))).toArray x =
          stackWordFast (e + 5 + 2) R (table (Vector.replicate _ 0) (pruneW (κ t'))).toArray x →
            t = t' := by
  refine ⟨(Fin 5 → Bool) → K, inferInstance, fun t ↦ bump (fun _ ↦ false) (dataShift t), ?_,
    fun t t' h ↦ ?_⟩
  · rw [card_dataShifts]
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  · refine dataShift_unique fun u _ ↦ ?_
    have hl := laneAt_eq_of_bytes_eq he R _ _ hx hx (congrArg (List.flatMap K.toBytes) h) u
    simp only at hl
    rw [← zero_addWords (bump (fun _ ↦ false) (dataShift t)),
      ← zero_addWords (bump (fun _ ↦ false) (dataShift t')),
      laneAt_table_bump_W _ _ _ bitsToNat_first _ (dataShift_of_not_inL t),
      laneAt_table_bump_W _ _ _ bitsToNat_first _ (dataShift_of_not_inL t'), prodW_first,
      mul_one, mul_one] at hl
    exact add_left_cancel hl

end Membership.Zk.W

end
