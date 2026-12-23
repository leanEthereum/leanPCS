-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E with WP-C's `MaskHA`; `docs/ZK_PLAIN_WHIR.md` §3).
import MaskBad.Layouts
import MaskHA

/-!
# `W`'s `BadBound` with WP-C's conditions: `GoodW → NCondsAt`, so Lemma 3 holds off `9 / 2^128`

WP-C (`MaskHA`, `e = 19`) proves `NConds c p → wLayout.Cancels c p` (`wLayout_cancels`) and, with `BlockSpan`,
`NCondsAt c.α c.z (Qset c ∪ {y_π}) p → BlockFree c p π` (`blockFree`). Here the coordinate conditions of the
deployed shape (`GoodW wShape1`, one out-of-domain point) give them:

* `interp` (N0): WP-C's `qset_interp`, `qset_insert_interp` (no coin);
* `span` (N1): `Good.n1`; `sepP` (N3), `sepZ` (N5): `Good.n3`, `Good.n5` (`R'pt`, `Rpt` are `linePt`);
* `odd` (N4): `U ⊗ V ⊗ 0` (`odd_of_good`): `U = Uof` on the bits `0–7`, `V` on `8, 9` from the separated
  conjugates, the indicator of `0` on `10–18` (`z_b ≠ 1` there);
* `zh` (`z^h ≠ 1`, bit `19`), `lineP`, `lineZ`: `Good.one`, `Good.line_P`, `Good.line_z`;
* `BlockSpan` (the lanes `< 32` already span `E`): `blockSpan_of_good`, from `α_0, α_1 ∉ K` and `α_5 ≠ 1`;
* `claim` (N2) is the claim point's own condition: a hypothesis (`MaskBad.ClaimPoints` bounds it at v5z's points).

**`wLayout_badBound_deployed`**: `wLayout.BadBound 1 nq p (9 / 2^128)` for `|Q| ≤ 254`, given (N2) at `p`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MaskBad

open Finset V5zCore ZkAlg LeanVM.Parameters LeanVM.Protocol MaskHA
open scoped ENNReal

noncomputable section

/-! ## mumbai's digits and leaf points for `W` -/

/-- `Ŵ_0 … Ŵ_7` (`U`'s bits). -/
def wLoW : Fin 8 → K → K := fun b y ↦ Wlo 19 ⟨b.val, by omega⟩ y

/-- `Ŵ_8`, `Ŵ_9` (`V`'s bits). -/
def wHiW : Fin 2 → K → K := fun b y ↦ Wlo 19 ⟨8 + b.val, by omega⟩ y

/-- `Ŵ_10 … Ŵ_18` (fixed to `0`). -/
def wRestW : Fin 9 → K → K := fun b y ↦ Wlo 19 ⟨10 + b.val, by omega⟩ y

/-- The domain point of leaf `π` of `W`. -/
def leafPtW : Fin (2 ^ 21) → K := fun π ↦ K.ofBits π

theorem wAllW : (Fin.append (Fin.append wLoW wHiW) wRestW : Fin 19 → K → K) = Wlo 19 := by
  funext b y
  fin_cases b <;> rfl

theorem zLo_split (w : Fin (19 + 7) → E) :
    (zLo w : Fin (8 + 2 + 9) → E) = Fin.append (Fin.append (fun j : Fin 8 ↦ w ⟨j.val, by omega⟩)
      (fun j : Fin 2 ↦ w ⟨8 + j.val, by omega⟩)) (fun j : Fin 9 ↦ w ⟨10 + j.val, by omega⟩) := by
  funext b
  fin_cases b <;> rfl

/-- The indicator of `0`. -/
def zIndW (s : ℕ) : (Fin s → Bool) → K := fun x ↦ if x = fun _ ↦ false then 1 else 0

theorem mleK_zIndW {s : ℕ} (q : Fin s → E) : mleK (zIndW s) q = cubeEq q (fun _ ↦ false) := by
  classical
  unfold mleK mle zIndW
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp

theorem cubeEq_false_ne_zero_W {s : ℕ} (q : Fin s → E) (hq : ∀ b, q b ≠ 1) :
    cubeEq q (fun _ ↦ false) ≠ 0 := by
  unfold cubeEq
  exact Finset.prod_ne_zero_iff.2 fun b _ ↦ by simpa [sub_eq_zero] using (hq b).symm

/-! ## (N4): `U ⊗ V ⊗ 0` -/

/-- **(N4) for `W` at one out-of-domain point**: `G = U ⊗ V ⊗ 0 ∈ G_Y` (for `Y` among the queries and the extra
leaf) takes any value at `z`'s low coordinates. -/
theorem odd_of_good {m nq : ℕ} (hm : m ≤ 1) {c : OpenCoins (19 + 7) m nq} {P : Fin 6 → E}
    (hc : Good wShape1 (Uof wLoW leafPtW) P c) (o : Option (Fin (2 ^ 21))) (Y : Set K)
    (hY : Y ⊆ ↑(pts leafPtW c.Q o)) (v : Fin m → E) :
    ∃ G ∈ GQ (Wlo 19) Y, ∀ k, mleK G (zLo (c.z k)) = v k := by
  classical
  have hUQ := Uof_mem wLoW leafPtW c.Q o
  have hsep := hc.n4hi (hi := fun j : Fin 2 ↦ (⟨8 + j.val, by omega⟩ : Fin 26)) univ
    (by rw [card_univ, Fintype.card_fin]; omega) (fun b _ ↦ by fin_cases b <;> simp [wShape1])
  let zrest : Fin m → Fin 9 → E := fun k j ↦ c.z k ⟨10 + j.val, by omega⟩
  have hrest : ∀ k, cubeEq (zrest k) (fun _ ↦ false) ≠ 0 := fun k ↦
    cubeEq_false_ne_zero_W _ fun j ↦ hc.one k _ (by simp [wShape1]; omega)
  obtain ⟨G0, hG0, hval⟩ := exists_GQ_values_of_separated wHiW hUQ
    (fun k j ↦ c.z k (wShape1.lo j)) (fun k j ↦ c.z k ⟨8 + j.val, by omega⟩) (fun k ↦ hc.lo o k) hsep
    (fun k ↦ v k / cubeEq (zrest k) (fun _ ↦ false))
  have hGQ := tensor_mem_GQ (Whi := wRestW) hG0 (zIndW 9)
  rw [wAllW] at hGQ
  refine ⟨tensor G0 (zIndW 9), mem_GQ.2 fun y hy ↦ (mem_GQ.1 hGQ) y (hY hy), fun k ↦ ?_⟩
  rw [zLo_split, mleK_tensor, mleK_zIndW]
  exact (congrArg (fun t ↦ t * cubeEq (zrest k) (fun _ ↦ false)) (hval k)).trans (div_mul_cancel₀ _ (hrest k))

/-! ## (V5)'s `BlockSpan`: the lanes below `32` span `E` -/

theorem nat_lt_47 (u : Fin 6 → Bool) (hu : u ⟨5, by omega⟩ = false) : ¬ 47 ≤ nat u := by
  intro h
  have ht := testBit_nat u ⟨5, by omega⟩
  rw [hu] at ht
  have hlt := nat_lt u
  generalize nat u = n at h ht hlt
  simp only [Fin.val_mk] at ht
  interval_cases n <;> simp_all (config := { decide := true })

theorem blockSpan_of_good {m nq : ℕ} {S : Shape 26} {U : (Fin nq → Fin (2 ^ (26 - 5))) →
    Option (Fin (2 ^ (26 - 5))) → (Fin S.r → Bool) → K} {P : Fin 6 → E} {c : OpenCoins 26 m nq}
    (hc : Good S U P c) : BlockSpan c.α := by
  classical
  intro x
  have h5 : c.α 5 ≠ 1 := fun h ↦ hc.alpha_notK 5 (by rw [h]; exact ⟨1, map_one _⟩)
  have h5' : (1 : E) - c.α 5 ≠ 0 := sub_ne_zero.2 (Ne.symm h5)
  obtain ⟨V, hV⟩ := mleK_surjective_of_two (K := K) (fun b : Fin 5 ↦ c.α (Fin.castAdd 1 b))
    (show (0 : Fin 5) ≠ 1 by decide) (hc.alpha_notK _) (hc.alpha_notK _) (x / (1 - c.α 5))
  simp only at hV
  refine ⟨fun u ↦ if u (Fin.natAdd 5 (0 : Fin 1)) = false then V (fun b ↦ u (Fin.castAdd 1 b)) else 0,
    fun u hu ↦ ?_, ?_⟩
  · have : u (Fin.natAdd 5 (0 : Fin 1)) ≠ false := fun h ↦ nat_lt_47 u h hu
    dsimp only
    split_ifs with h
    · exact absurd h this
    · rfl
  · have hα : c.α = Fin.append (fun b : Fin 5 ↦ c.α (Fin.castAdd 1 b)) (fun _ : Fin 1 ↦ c.α 5) := by
      funext b; fin_cases b <;> rfl
    rw [show (∑ u : Fin 6 → Bool, _) = ∑ u : Fin (5 + 1) → Bool,
        algebraMap K E (if u (Fin.natAdd 5 (0 : Fin 1)) = false then V (fun b ↦ u (Fin.castAdd 1 b)) else 0) *
          cubeEq (Fin.append (fun b : Fin 5 ↦ c.α (Fin.castAdd 1 b)) (fun _ : Fin 1 ↦ c.α 5)) u by
      rw [← hα]]
    rw [sum_cube_append]
    simp only [Fin.append_right, Fin.append_left, cubeEq_append]
    rw [Finset.sum_eq_single (fun _ ↦ false) (fun y _ hy ↦ ?_) (by simp)]
    · simp only [↓reduceIte]
      have hq : cubeEq (fun _ : Fin 1 ↦ c.α 5) (fun _ ↦ false) = 1 - c.α 5 := by simp [cubeEq]
      rw [hq]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      rw [show (∑ x : Fin 5 → Bool, algebraMap K E (V x) * cubeEq (fun b : Fin 5 ↦ c.α (Fin.castAdd 1 b)) x) =
        mleK V (fun b : Fin 5 ↦ c.α (Fin.castAdd 1 b)) from rfl, hV]
      exact div_mul_cancel₀ _ h5'
    · have hy0 : y 0 = true := by
        by_contra h
        exact hy (funext fun i ↦ by rw [Subsingleton.elim i 0]; simpa using h)
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [hy0]

/-! ## `NCondsAt` -/

/-- **`W`'s coordinate conditions give WP-C's `NCondsAt`** at any `Y` among the queries and the extra leaf, given
(N0) on `Y` and (N2) at the claim point. -/
theorem nCondsAt_of_goodW {m nq : ℕ} (hm : m ≤ 1) {p : Fin (19 + 7 - 2) → E} {c : OpenCoins (19 + 7) m nq}
    (hc : GoodW wShape1 wLoW leafPtW p c)
    (hN2 : Function.Surjective (fun H : (Fin 19 → Bool) → K ↦ mleK H (pLo p)))
    (o : Option (Fin (2 ^ 21))) (Y : Set K) (hY : Y ⊆ ↑(pts leafPtW c.Q o))
    (hI : ∀ t : K → K, ∃ A : (Fin 19 → Bool) → K, ∀ y ∈ Y, laneEval (Wlo 19) A y = t y) :
    NCondsAt (e := 19) c.α c.z Y p := by
  have hg : Good wShape1 (Uof wLoW leafPtW) (fun i ↦ wLayout.point p (wShape1.lane i)) c := hc
  have hP : ∀ b : Fin 5, wLayout.point p (wShape1.lane b.succ) = pB p b := fun b ↦ haPoint_laneS (e := 19) p b
  refine {
    interp := hI
    span := hg.n1
    claim := hN2
    sepP := ?_
    odd := odd_of_good hm hg o Y hY
    sepZ := fun k ↦ ?_
    zh := fun k ↦ hg.one k _ (by simp [wShape1, hC])
    lineP := fun b ↦ hg.line_P b
    lineZ := fun k b ↦ hg.line_z k b }
  · have h := hg.n3
    have heq : (fun i ↦ cubeEq (linePts K (fun b : Fin 5 ↦ wLayout.point p (wShape1.lane b.succ))
        (fun b ↦ c.α b.succ) i)) = Sum.elim (fun i : Fin 5 ↦ cubeEq (R'pt c.α p i))
          (fun t : Fin 3 ↦ cubeEq (fun b ↦ (frob K E)^[t] (αB c.α b))) := by
      funext i
      rcases i with i | t
      · simp only [linePts, linePt, Sum.elim_inl]
        congr 1
        funext b
        simp only [R'pt, hP, linePt]
      · rfl
    rw [heq] at h
    exact h
  · have h := hg.n5 k
    have heq : (fun i ↦ cubeEq (linePts K (fun b : Fin 6 ↦ c.z k (wShape1.lane b)) c.α i)) =
        Sum.elim (fun j : Fin 6 ↦ cubeEq (Rpt c.α (c.z k) j))
          (fun t : Fin 3 ↦ cubeEq (fun b ↦ (frob K E)^[t] (c.α b))) := by
      funext i
      rcases i with i | t <;> rfl
    rw [heq] at h
    exact h

theorem qset_sub_pts {nq : ℕ} {m : ℕ} (c : OpenCoins (19 + 7) m nq) (o : Option (Fin (2 ^ 21))) :
    Qset c ⊆ ↑(pts leafPtW c.Q o) := by
  classical
  rintro _ ⟨j, rfl⟩
  unfold pts
  exact mem_coe.2 (mem_union_left _ (mem_image.2 ⟨j, mem_univ _, rfl⟩))

/-- **`W`'s `BadBound`, deployed, with WP-C's Lemma 3**: one out-of-domain point, `|Q| ≤ 254`, the claim point
meeting (N2): off `9 / 2^128` of the coins, Lemma 3's construction and (V5)'s hold. -/
theorem wLayout_badBound_deployed {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (p : Fin wLayout.dv → E)
    (hN2 : Function.Surjective (fun H : (Fin 19 → Bool) → K ↦ mleK H (pLo (e := 19) p))) :
    wLayout.BadBound 1 nq p (9 / 2 ^ 128) := by
  refine wLayout_badBound hq wLoW leafPtW p fun c hc ↦ ⟨?_, fun π hπ ↦ ?_⟩
  · exact wLayout_cancels c p (nCondsAt_of_goodW le_rfl hc hN2 none (Qset c) (qset_sub_pts c none)
      (qset_interp (e := 19) (by norm_num) c (by norm_num; omega)))
  · refine blockFree (e := 19) (by norm_num) c p π (nCondsAt_of_goodW le_rfl hc hN2 (some π) _ ?_
      (qset_insert_interp (e := 19) (by norm_num) c π (by norm_num; omega))) (blockSpan_of_good hc)
      (lt_of_lt_of_le π.isLt (by show (2 : ℕ) ^ 21 ≤ _; norm_num)) (fun j h ↦ hπ j (Fin.ext h))
    classical
    rintro y (hy | hy)
    · exact qset_sub_pts c (some π) hy
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      unfold pts
      exact mem_coe.2 (mem_union_right _ (mem_singleton_self _))

end

end MaskBad

/-- info: 'MaskBad.wLayout_badBound_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.wLayout_badBound_deployed

/-- info: 'MaskBad.nCondsAt_of_goodW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.nCondsAt_of_goodW
