module

public import Membership.Zk.W.Sep
public import Membership.Zk.W.Basic
public import LeanVM.Pcs.Zk.Alg.Cancel
import LeanVM.Pcs.Zk.Alg.Steer
import LeanVM.Parameters.Field

/-!
# `W`'s pruned masks cancel a data difference (Lemma 3′)

The three stages of leanPCS's construction (vendored `LeanVM/Pcs/Zk/Alg/Cancel.lean`), on the lanes
`W`'s pruned layout masks (`docs/membership.md` §6.4), under the conditions `WConds`:

* `stage1W`: the halves `h = 1` of the partner lanes of `G`: dense on `D` (the span of the
  weights of `D`, (N1′)), on the first `2^6` cells elsewhere in `G` (the claim's moves, steered on
  `G` by (N3′)).
* `stage2W`: the halves `h = 0` of the lanes of `L`, on their first `2^12` cells, with prescribed
  values on the opened rows and a zero combination (the weights of `L` span `E` through `D`).
* `stage3W`: a correction of the halves `h = 0` on their first `2^12` cells, which the rows and the
  folded table do not see, steered on `L` by (N5′) to set the out-of-domain point's lines.

`exists_masks_of_wconds`: the masks, `W`'s pruned masks (`pruneW`), cancel the data difference;
`exists_masks_moving_row_of_wconds`: with no data, they move the words of `wBlock` (17 data lanes)
of a row that is not opened.
-/

@[expose] public section

namespace Membership.Zk.W

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanPcs.Zk LeanPcs.ZkAlg

noncomputable section

variable {e : ℕ}

/-! ## Sums over a subset -/

/-- A sum of a function defined on a subset, extended by zero, is the sum over the subset. -/
theorem sum_dite_subtype {α M : Type*} [Fintype α] [AddCommMonoid M] (P : α → Prop)
    [DecidablePred P] (f : {a // P a} → M) :
    ∑ a, (if h : P a then f ⟨a, h⟩ else 0) = ∑ a : {a // P a}, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  have h2 : ∑ a : {a // ¬ P a}, (if h : P a.val then f ⟨a.val, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp [a.2]
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [a.2]

/-- A sum of a function that vanishes off a subset is the sum over the subset. -/
theorem sum_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M] (P : α → Prop)
    [DecidablePred P] (f : α → M) (hf : ∀ a, ¬ P a → f a = 0) :
    ∑ a, f a = ∑ a : {a // P a}, f a.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun a : {a // ¬ P a} ↦ f a.val)
    (fun a _ ↦ hf a.val a.2), add_zero]

/-- The lane of the zero table is zero. -/
theorem laneEval_zero' {m : ℕ} (Wh : Fin m → K → K) (y : K) :
    laneEval Wh (0 : (Fin m → Bool) → K) y = 0 := laneEval_zero Wh y

/-! ## The conditions -/

/-- **The conditions of `W`'s pruned cancelling masks** at the fold challenges `α` of level `0`,
the out-of-domain point `z`, the points `Y` of the opened rows and the data's point `p`: leanPCS's
(`Conds`, for the lines' two points and the folded table), and (N1′), (N2), (N3′), the opened rows
on the first `2^12` cells, the out-of-domain point on the first `2^12` cells, (N5′). -/
structure WConds (α : Fin 6 → E) (z : Fin (e + 7) → E) (Y : Set K) (p : Fin (e + 5) → E) :
    Prop where
  /-- leanPCS's conditions. -/
  base : Conds α z Y p
  /-- The run of `2^12` cells fits a lane. -/
  r12 : runBits ≤ e
  /-- The run of `2^6` cells fits a lane. -/
  r6 : hRunBits ≤ e
  /-- Lanes of `2^12` cells take any values on `Y`. -/
  interp : ∀ t : K → K, ∃ A : (Fin runBits → Bool) → K, ∀ y ∈ Y, laneEval (hatW runBits) A y = t y
  /-- (N1′): the weights `eq(α_B, ·)` of the groups of `D` span `E` over `K`. -/
  spanD : ∀ x : E, ∃ V : (Fin 5 → Bool) → K, (∀ v, inD v = false → V v = 0) ∧ mleK V (αB α) = x
  /-- (N2): tables of the first `2^6` cells reach `E` at the cell coordinates of the data's point. -/
  claim : ∀ x : E, ∃ H : (Fin hRunBits → Bool) → K, mleK (lowExt hRunBits r6 H) (pLo p) = x
  /-- (N3′): the lines of the data's point against the conjugates of `α_B`, on `G`. -/
  sepP : LinearIndependent E (Sum.elim
    (fun i : Fin 5 ↦ fun v : {v // inG v = true} ↦ cubeEq (R'pt α p i) v.val)
    (fun t : Fin 3 ↦ fun v : {v // inG v = true} ↦ cubeEq (fun b ↦ frob^[t] (αB α b)) v.val))
  /-- Lanes of `2^12` cells that vanish on `Y` reach every value at the cell coordinates of `z`. -/
  odd : ∀ v : E, ∃ G ∈ GQ (hatW runBits) Y, mleK (lowExt runBits r12 G) (zLo z) = v
  /-- (N5′): the lines of the out-of-domain point against the conjugates of `α`, on `L`. -/
  sepZ : LinearIndependent E (Sum.elim
    (fun j : Fin 6 ↦ fun u : {u // inL u = true} ↦ cubeEq (Rpt α z j) u.val)
    (fun t : Fin 3 ↦ fun u : {u // inL u = true} ↦ cubeEq (fun b ↦ frob^[t] (α b)) u.val))

/-- **The weights of the partner lanes of `D` reach `E`** (from (N1′) and `α₀ ≠ 0`):
`Σ_u λ_u eq(α, u) = x`, `λ` zero off the partner lanes of `D`. -/
theorem spanL_of {α : Fin 6 → E} (hα0 : α 0 ≠ 0)
    (spanD : ∀ x : E, ∃ V : (Fin 5 → Bool) → K, (∀ v, inD v = false → V v = 0) ∧
      mleK V (αB α) = x) (x : E) :
    ∃ lam : (Fin 6 → Bool) → K, (∀ u, ¬ (u 0 = true ∧ inD (Fin.tail u) = true) → lam u = 0) ∧
      ∑ u, algebraMap K E (lam u) * cubeEq α u = x := by
  obtain ⟨V, hV0, hV⟩ := spanD (x / α 0)
  refine ⟨fun u ↦ if u 0 = true then V (Fin.tail u) else 0, fun u hu ↦ ?_, ?_⟩
  · by_cases h0 : u 0 = true
    · simp only [h0, ↓reduceIte]
      exact hV0 _ (by simpa [h0] using hu)
    · simp [h0]
  · rw [sum_cons, sum_bool]
    simp only [Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte, map_zero, zero_mul,
      Finset.sum_const_zero, zero_add, cubeEq_cons, eqb_true]
    have : ∑ v, algebraMap K E (V v) * (α 0 * cubeEq (αB α) v) = α 0 * mleK V (αB α) := by
      rw [mleK_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [this, hV, mul_div_cancel₀ _ hα0]

/-- The weights of the partner lanes of `D` reach `E`: `Σ_u λ_u eq(α, u) = x`, `λ` zero off the
partner lanes of `D`. -/
theorem spanL {α : Fin 6 → E} {z : Fin (e + 7) → E} {Y : Set K} {p : Fin (e + 5) → E}
    (hN : WConds α z Y p) (x : E) :
    ∃ lam : (Fin 6 → Bool) → K, (∀ u, ¬ (u 0 = true ∧ inD (Fin.tail u) = true) → lam u = 0) ∧
      ∑ u, algebraMap K E (lam u) * cubeEq α u = x :=
  spanL_of hN.base.lineP0 hN.spanD x

/-! ## Stage 1 -/

/-- **Moves steered on `G`** (N3′): cell values `X v` in the image of `ext` on the groups of `G`,
zero elsewhere, whose combination weighed by `eq(α_B, ·)` vanishes on every cell and whose reads
by `rd` on each line `R' i` of the claim sum to any `τ i`. -/
theorem exists_steered_G {C M : Type*} [AddCommGroup M] [Module K M] {α : Fin 6 → E}
    (R' : Fin 5 → Fin 5 → E)
    (sepP : LinearIndependent E (Sum.elim
      (fun i : Fin 5 ↦ fun v : {v // inG v = true} ↦ cubeEq (R' i) v.val)
      (fun t : Fin 3 ↦ fun v : {v // inG v = true} ↦ cubeEq (fun b ↦ frob^[t] (αB α b)) v.val)))
    (ext : M →ₗ[K] (C → K)) (rd : (C → K) →ₗ[K] E) (hev : Function.Surjective (rd.comp ext))
    (τ : Fin 5 → E) :
    ∃ Xf : (Fin 5 → Bool) → C → K,
      (∀ v c, Xf v c ≠ 0 → inG v = true ∧ ∃ m, ext m c ≠ 0) ∧
      (∀ c, ∑ v, algebraMap K E (Xf v c) * cubeEq (αB α) v = 0) ∧
      ∀ i, ∑ v, cubeEq (R' i) v * rd (Xf v) = τ i := by
  classical
  let U := {v : Fin 5 → Bool // inG v = true}
  let ev : M →ₗ[K] (Unit → E) := LinearMap.pi fun _ ↦ rd.comp ext
  have hev' : Function.Surjective ev := fun f ↦ by
    obtain ⟨m, hm⟩ := hev (f ())
    exact ⟨m, funext fun _ ↦ hm⟩
  have hli : ∀ k : Unit, LinearIndependent E (Sum.elim
      ((fun (_ : Unit) (i : Fin 5) (v : U) ↦ cubeEq (R' i) v.val) k)
      (fun t : Fin 3 ↦ fun v : U ↦ frob^[t] ((fun v : U ↦ cubeEq (αB α) v.val) v))) := fun _ ↦ by
    convert sepP using 1
    funext s v
    rcases s with i | t
    · rfl
    · exact frob_iter_cubeEq t _ _
  obtain ⟨X, hXrel, hXτ⟩ := steer_pairing (U := U) (fun v ↦ cubeEq (αB α) v.val) ev hev'
    (fun _ i v ↦ cubeEq (R' i) v.val) hli fun _ ↦ τ
  let Xf : (Fin 5 → Bool) → C → K := fun v ↦ if h : inG v = true then ext (X ⟨v, h⟩) else 0
  refine ⟨Xf, fun v c hX ↦ ?_, fun c ↦ ?_, fun i ↦ ?_⟩
  · by_cases hv : inG v = true
    · exact ⟨hv, X ⟨v, hv⟩, by simpa [Xf, hv] using hX⟩
    · exact absurd (by simp [Xf, hv]) hX
  · have h := hXrel ((LinearMap.proj c).comp ext)
    rw [← sum_dite_subtype (fun v ↦ inG v = true) (fun v : U ↦
      algebraMap K E (((LinearMap.proj c).comp ext) (X v)) * cubeEq (αB α) v.val)] at h
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans h
    by_cases hv : inG v = true
    · simp only [Xf, hv, ↓reduceDIte]; rfl
    · simp only [Xf, hv, ↓reduceDIte, Pi.zero_apply, map_zero, zero_mul, Bool.false_eq_true]
  · rw [← hXτ () i, ← sum_dite_subtype (fun v ↦ inG v = true)
      (fun v : U ↦ cubeEq (R' i) v.val * ev (X v) ())]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : inG v = true
    · simp only [Xf, hv, ↓reduceDIte]; rfl
    · simp only [Xf, hv, ↓reduceDIte, Bool.false_eq_true, map_zero, mul_zero]

/-- **Stage 1 on any cells**, read by a `K`-linear map `rd`, steered by the moves `ext` that `rd`
reaches all of `E` with: free words `S` dense on `D` (N1′) and, elsewhere in `G`, in the image of
`ext` (moved under (N3′)), such that every cell's data and free words, weighed by `1 − α₀` and
`α₀` times `eq(α_B, ·)`, sum to zero, and every line `R' i` of the claim reads zero. -/
theorem stage1_core {C M : Type*} [AddCommGroup M] [Module K M] {α : Fin 6 → E}
    (hα0 : α 0 ≠ 0)
    (spanD : ∀ x : E, ∃ V : (Fin 5 → Bool) → K, (∀ v, inD v = false → V v = 0) ∧
      mleK V (αB α) = x)
    (R' : Fin 5 → Fin 5 → E)
    (sepP : LinearIndependent E (Sum.elim
      (fun i : Fin 5 ↦ fun v : {v // inG v = true} ↦ cubeEq (R' i) v.val)
      (fun t : Fin 3 ↦ fun v : {v // inG v = true} ↦ cubeEq (fun b ↦ frob^[t] (αB α b)) v.val)))
    (ext : M →ₗ[K] (C → K)) (rd : (C → K) →ₗ[K] E) (hev : Function.Surjective (rd.comp ext))
    (D : (Fin 5 → Bool) → C → K) :
    ∃ S : (Fin 5 → Bool) → C → K,
      (∀ v c, S v c ≠ 0 →
        inD v = true ∨ (inD v = false ∧ inG v = true ∧ ∃ m, ext m c ≠ 0)) ∧
      (∀ c, ∑ v, (1 - α 0) * cubeEq (αB α) v * algebraMap K E (D v c) +
        ∑ v, α 0 * cubeEq (αB α) v * algebraMap K E (S v c) = 0) ∧
      ∀ i, ∑ v, cubeEq (R' i) v * ((1 - α 0) * rd (D v) + α 0 * rd (S v)) = 0 := by
  classical
  set eB : (Fin 5 → Bool) → E := cubeEq (αB α)
  let Dc : C → E := fun c ↦ ∑ v, eB v * algebraMap K E (D v c)
  choose S0 hS00 hS0 using fun c ↦ spanD (-((1 - α 0) * Dc c) / α 0)
  obtain ⟨Xf, hXs, hXf0, hXsum⟩ := exists_steered_G R' sepP ext rd hev fun i ↦
    -(∑ v, cubeEq (R' i) v * ((1 - α 0) * rd (D v) + α 0 * rd (fun c ↦ S0 c v))) / α 0
  refine ⟨fun v c ↦ S0 c v + Xf v c, fun v c hS ↦ ?_, fun c ↦ ?_, fun i ↦ ?_⟩
  · by_cases hD : inD v = true
    · exact .inl hD
    · have hXv : Xf v c ≠ 0 := by simpa [hS00 c v (by simpa using hD)] using hS
      exact .inr ⟨by simpa using hD, hXs v c hXv⟩
  · have h2 : ∑ v, α 0 * eB v * algebraMap K E (S0 c v + Xf v c) =
        α 0 * ∑ v, algebraMap K E (S0 c v) * eB v +
          α 0 * ∑ v, algebraMap K E (Xf v c) * eB v := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [map_add]; ring
    rw [h2, show ∑ v, algebraMap K E (S0 c v) * eB v = _ from hS0 c, hXf0, mul_zero, add_zero,
      mul_div_assoc', mul_div_cancel_left₀ _ hα0]
    simp only [Dc, Finset.mul_sum, ← mul_assoc]
    ring
  · have hS : ∀ v, rd (fun c ↦ S0 c v + Xf v c) = rd (fun c ↦ S0 c v) + rd (Xf v) := fun v ↦
      (congrArg rd rfl).trans (map_add rd (fun c ↦ S0 c v) (Xf v))
    simp only [hS]
    calc _ = ∑ v, cubeEq (R' i) v * ((1 - α 0) * rd (D v) + α 0 * rd (fun c ↦ S0 c v)) +
          α 0 * ∑ v, cubeEq (R' i) v * rd (Xf v) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ = 0 := by
          rw [hXsum]
          rw [mul_div_assoc', mul_div_cancel_left₀ _ hα0]
          ring

/-- The lines `1 … 5` of the data point: the first fold challenge, then `R'pt`. -/
theorem Rpt_pointFn {α : Fin 6 → E} (p : Vector E (e + 5)) (j : ℕ) (hj1 : 1 ≤ j) (hj6 : j < 6) :
    Rpt α (pointFn p) j 0 = α 0 ∧
      αB (Rpt α (pointFn p) j) = R'pt α (dataFn p) ⟨j - 1, by omega⟩ := by
  refine ⟨?_, ?_⟩
  · have : (0 : Fin 6).val < j := by simp only [Fin.val_zero]; omega
    simp only [Rpt, this, ↓reduceIte]
  · funext b
    simp only [αB, Rpt, R'pt, Fin.val_succ]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · exact pointFn_laneC_succ p b

/-- **Stage 1 in `W`'s layout.** Halves `S` of the partner lanes, dense on `D`, on the first `2^6`
cells elsewhere in `G`, zero outside `G`, such that the lanes' halves `h = 1`, weighed by
`eq(α, ·)`, sum to zero cell by cell, and the table is zero on the lines `1` to `5` of the data's
point. `stage1_core` on the cells of a lane, read at the data point, moved on the first `2^6`. -/
theorem stage1W {α : Fin 6 → E} {z : Fin (e + 7) → E} {Y : Set K} {p : Vector E (e + 5)}
    (hN : WConds α z Y (dataFn p)) (δ : Vector K (2 ^ (e + 5))) :
    ∃ S : (Fin 5 → Bool) → (Fin e → Bool) → K,
      (∀ v x, S v x ≠ 0 → inD v = true ∨ (inS v = true ∧ bitsToNat x < 2 ^ hRunBits)) ∧
      (∀ x, ∑ u, cubeEq α u * algebraMap K E (Bt δ S u x) = 0) ∧
      ∀ j, 1 ≤ j → j < 6 →
        ∑ u, cubeEq (Rpt α (pointFn p) j) u * mleK (Bt δ S u) (pLo (dataFn p)) = 0 := by
  obtain ⟨S, hsupp, hcell, hline⟩ := stage1_core hN.base.lineP0 hN.spanD (R'pt α (dataFn p))
    hN.sepP (lowExtLin hRunBits hN.r6) (mleKLin (pLo (dataFn p))) (fun x ↦ hN.claim x)
    fun v x ↦ dcell δ x v
  refine ⟨S, fun v x hS ↦ ?_, fun x ↦ ?_, fun j hj1 hj6 ↦ ?_⟩
  · rcases hsupp v x hS with hD | ⟨hD, hv, m, hm⟩
    · exact .inl hD
    · have hD' : gD (bitsToNat v) = false := by simpa [inD] using hD
      exact .inr ⟨by simpa [inS, inG, gG, hD'] using hv, lt_of_lowExt_ne_zero hm⟩
  · rw [sum_cons, sum_bool]
    simp only [cubeEq_cons, Bt_cons_false, Bt_cons_true, eqb_false, eqb_true]
    exact hcell x
  · obtain ⟨hR0, hRS⟩ := Rpt_pointFn (α := α) p j hj1 hj6
    rw [sum_cons, sum_bool]
    simp only [cubeEq_cons, hR0, hRS, Bt_cons_false, Bt_cons_true, eqb_false, eqb_true]
    rw [← hline ⟨j - 1, by omega⟩, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simp only [mleKLin, LinearMap.coe_mk, AddHom.coe_mk]; ring

/-! ## Stage 2 -/

/-- **Stage 2 in `W`'s layout.** For targets `T` on `Y`, zero off `L`, whose `eq(α, ·)`-combination
vanishes on `Y`: halves `A` of the lanes of `L` on their first `2^12` cells, zero off `L`, with the
values `T` on `Y` and a zero combination. -/
theorem stage2W {α : Fin 6 → E} {z : Fin (e + 7) → E} {Y : Set K} {p : Fin (e + 5) → E}
    (hN : WConds α z Y p) (T : (Fin 6 → Bool) → K → K) (hT0 : ∀ u, inL u = false → ∀ y, T u y = 0)
    (hT : ∀ y ∈ Y, ∑ u, algebraMap K E (T u y) * cubeEq α u = 0) :
    ∃ A : (Fin 6 → Bool) → (Fin e → Bool) → K,
      (∀ u x, A u x ≠ 0 → inL u = true ∧ bitsToNat x < 2 ^ runBits) ∧
      (∀ u, ∀ y ∈ Y, laneEval (hatW e) (A u) y = T u y) ∧
      ∀ x, ∑ u, cubeEq α u * algebraMap K E (A u x) = 0 := by
  classical
  let U := {u : Fin 6 → Bool // inL u = true}
  have hc : ∀ x : E, ∃ lam : U → K, ∑ u : U, algebraMap K E (lam u) * cubeEq α u.val = x := by
    intro x
    obtain ⟨lam, hlam0, hlam⟩ := spanL hN x
    refine ⟨fun u ↦ lam u.val, ?_⟩
    rw [← hlam, sum_eq_sum_subtype (fun u ↦ inL u = true) _ fun u hu ↦ by
      have hl : lam u = 0 := hlam0 u fun h ↦ hu (by
        have h2 : gD (bitsToNat (Fin.tail u)) = true := h.2
        simp [inL, inG, gG, h.1, h2])
      rw [hl, map_zero, zero_mul]]
  obtain ⟨A', hA'row, hA'F⟩ := exists_lanes (hatW runBits) Y hN.interp (fun u : U ↦ cubeEq α u.val)
    hc (fun u ↦ T u.val) fun y hy ↦ by
      rw [← sum_eq_sum_subtype (fun u ↦ inL u = true) (fun u ↦ algebraMap K E (T u y) * cubeEq α u)
        fun u hu ↦ by rw [hT0 u (by simpa using hu), map_zero, zero_mul]]
      exact hT y hy
  let A : (Fin 6 → Bool) → (Fin e → Bool) → K := fun u ↦
    if h : inL u = true then lowExt runBits hN.r12 (A' ⟨u, h⟩) else 0
  refine ⟨A, fun u x hA ↦ ?_, fun u y hy ↦ ?_, fun x ↦ ?_⟩
  · by_cases hu : inL u = true
    · refine ⟨hu, lt_of_lowExt_ne_zero (h := hN.r12) (A := A' ⟨u, hu⟩) ?_⟩
      simpa [A, hu] using hA
    · exact absurd (by simp [A, hu]) hA
  · by_cases hu : inL u = true
    · simp only [A, hu, ↓reduceDIte]
      rw [laneEval_lowExt]
      exact hA'row ⟨u, hu⟩ y hy
    · simp only [A, hu, ↓reduceDIte, Bool.false_eq_true]
      rw [laneEval_zero', hT0 u (by simpa using hu)]
  · rw [sum_eq_sum_subtype (fun u ↦ inL u = true) _ fun u hu ↦ by
      simp [A, hu]]
    by_cases hx : ∀ b : Fin e, runBits ≤ b.val → x b = false
    · have := hA'F (fun b ↦ x (Fin.castLE hN.r12 b))
      refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans this
      simp only [A, u.2, ↓reduceDIte, lowExt]
      rw [ite_eq_left hx, mul_comm]
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp only [A, u.2, ↓reduceDIte, lowExt, hx, ↓reduceIte, map_zero, mul_zero]

/-! ## Stage 3 -/

/-- **Moves steered on the lanes `inP`** (N5′): lanes of the first `2^12` cells that vanish on
`Y`, on the lanes where `inP` holds, zero elsewhere, with a zero combination weighed by
`eq(α, ·)`, whose values at `w` read on each line `R j` sum to any `τ j`. -/
theorem exists_steered_L {m : ℕ} {α : Fin 6 → E} {Y : Set K} (inP : (Fin 6 → Bool) → Bool)
    (R : ℕ → Fin 6 → E) (w : Fin m → E) (r12 : runBits ≤ m)
    (odd : ∀ v : E, ∃ G ∈ GQ (hatW runBits) Y, mleK (lowExt runBits r12 G) w = v)
    (sepZ : LinearIndependent E (Sum.elim
      (fun j : Fin 6 ↦ fun u : {u // inP u = true} ↦ cubeEq (R j) u.val)
      (fun t : Fin 3 ↦ fun u : {u // inP u = true} ↦ cubeEq (fun b ↦ frob^[t] (α b)) u.val)))
    (τ : Fin 6 → E) :
    ∃ Xf : (Fin 6 → Bool) → (Fin m → Bool) → K,
      (∀ u x, Xf u x ≠ 0 → inP u = true ∧ bitsToNat x < 2 ^ runBits) ∧
      (∀ x, ∑ u, algebraMap K E (Xf u x) * cubeEq α u = 0) ∧
      (∀ u, ∀ y ∈ Y, laneEval (hatW m) (Xf u) y = 0) ∧
      ∀ j : Fin 6, ∑ u, cubeEq (R j) u * mleK (Xf u) w = τ j := by
  classical
  let U := {u : Fin 6 → Bool // inP u = true}
  let G := GQ (hatW runBits) Y
  let ext : ((Fin runBits → Bool) → K) →ₗ[K] ((Fin m → Bool) → K) := lowExtLin runBits r12
  let ev : G →ₗ[K] (Unit → E) := LinearMap.pi fun _ ↦ (mleKLin w).comp (ext.comp G.subtype)
  have hev : Function.Surjective ev := fun v ↦ by
    obtain ⟨g, hg, hgv⟩ := odd (v ())
    exact ⟨⟨g, hg⟩, funext fun _ ↦ hgv⟩
  have hli : ∀ k : Unit, LinearIndependent E (Sum.elim
      ((fun (_ : Unit) (j : Fin 6) (u : U) ↦ cubeEq (R j) u.val) k)
      (fun t : Fin 3 ↦ fun u : U ↦ frob^[t] ((fun u : U ↦ cubeEq α u.val) u))) := fun _ ↦ by
    convert sepZ using 1
    funext s u
    rcases s with j | t
    · rfl
    · exact frob_iter_cubeEq t _ _
  obtain ⟨X, hXrel, hXτ⟩ := steer_pairing (U := U) (J := Fin 6) (fun u ↦ cubeEq α u.val) ev hev
    (fun _ j u ↦ cubeEq (R j) u.val) hli fun _ ↦ τ
  let Xf : (Fin 6 → Bool) → (Fin m → Bool) → K := fun u ↦
    if h : inP u = true then ext (X ⟨u, h⟩ : (Fin runBits → Bool) → K) else 0
  refine ⟨Xf, fun u x hX ↦ ?_, fun x ↦ ?_, fun u y hy ↦ ?_, fun j ↦ ?_⟩
  · by_cases hu : inP u = true
    · exact ⟨hu, lt_of_lowExt_ne_zero (h := r12) (by simpa [Xf, hu, ext, lowExtLin] using hX)⟩
    · exact absurd (by simp [Xf, hu]) hX
  · have h := hXrel ((LinearMap.proj x).comp (ext.comp G.subtype))
    rw [← sum_dite_subtype (fun u ↦ inP u = true) (fun u : U ↦
      algebraMap K E (((LinearMap.proj x).comp (ext.comp G.subtype)) (X u)) * cubeEq α u.val)]
      at h
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans h
    by_cases hu : inP u = true
    · simp only [Xf, hu, ↓reduceDIte]; rfl
    · simp only [Xf, hu, ↓reduceDIte, Pi.zero_apply, map_zero, zero_mul, Bool.false_eq_true]
  · by_cases hu : inP u = true
    · simp only [Xf, hu, ↓reduceDIte]
      show laneEval (hatW m) (lowExt runBits r12 _) y = 0
      rw [laneEval_lowExt]
      exact mem_GQ.1 (X ⟨u, hu⟩).2 y hy
    · simp only [Xf, hu, ↓reduceDIte, Bool.false_eq_true]
      exact laneEval_zero' _ y
  · rw [← hXτ () j, ← sum_dite_subtype (fun u ↦ inP u = true)
      (fun u : U ↦ cubeEq (R j) u.val * ev (X u) ())]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : inP u = true
    · simp only [Xf, hu, ↓reduceDIte]; rfl
    · simp only [Xf, hu, ↓reduceDIte, Bool.false_eq_true]
      rw [show mleK 0 w = 0 from mleK_zero w, mul_zero]

/-- **Stage 3 on any lanes**: on the lanes where `inP` holds, `A₂` plus lanes of their first
`2^12` cells that vanish on `Y` (which reach every value at `w`, `odd`) with a zero combination,
steered by the lines `R j` against the conjugates of `α` (`sepZ`), such that every line `R j`,
`j < 6`, reads zero from `B u + κ · mle(A u)(w)`, `κ ≠ 0`. -/
theorem stage3_core {m : ℕ} {α : Fin 6 → E} {Y : Set K} (inP : (Fin 6 → Bool) → Bool)
    (R : ℕ → Fin 6 → E) (w : Fin m → E) (r12 : runBits ≤ m)
    (odd : ∀ v : E, ∃ G ∈ GQ (hatW runBits) Y, mleK (lowExt runBits r12 G) w = v)
    (sepZ : LinearIndependent E (Sum.elim
      (fun j : Fin 6 ↦ fun u : {u // inP u = true} ↦ cubeEq (R j) u.val)
      (fun t : Fin 3 ↦ fun u : {u // inP u = true} ↦ cubeEq (fun b ↦ frob^[t] (α b)) u.val)))
    {κ : E} (hκ : κ ≠ 0) (B : (Fin 6 → Bool) → E) (A₂ : (Fin 6 → Bool) → (Fin m → Bool) → K)
    (hA₂ : ∀ x, ∑ u, cubeEq α u * algebraMap K E (A₂ u x) = 0) :
    ∃ A : (Fin 6 → Bool) → (Fin m → Bool) → K,
      (∀ u x, A u x ≠ A₂ u x → inP u = true ∧ bitsToNat x < 2 ^ runBits) ∧
      (∀ x, ∑ u, cubeEq α u * algebraMap K E (A u x) = 0) ∧
      (∀ u, ∀ y ∈ Y, laneEval (hatW m) (A u) y = laneEval (hatW m) (A₂ u) y) ∧
      ∀ j < 6, ∑ u, cubeEq (R j) u * (B u + κ * mleK (A u) w) = 0 := by
  obtain ⟨Xf, hXs, hX0, hXY, hXτ⟩ := exists_steered_L inP R w r12 odd sepZ fun j ↦
    -(∑ u, cubeEq (R j) u * (B u + κ * mleK (A₂ u) w)) / κ
  refine ⟨fun u ↦ A₂ u + Xf u, fun u x hA ↦ hXs u x fun h ↦ hA (by simp [h]), fun x ↦ ?_,
    fun u y hy ↦ by rw [laneEval_add, hXY u y hy, add_zero], fun j hj ↦ ?_⟩
  · simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, hA₂, zero_add]
    exact (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans (hX0 x)
  · have hτ := hXτ ⟨j, hj⟩
    calc _ = ∑ u, cubeEq (R j) u * (B u + κ * mleK (A₂ u) w) +
          κ * ∑ u, cubeEq (R j) u * mleK (Xf u) w := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [mleK_add]; ring
      _ = 0 := by
          rw [hτ, mul_div_assoc', mul_div_cancel_left₀ _ hκ]
          ring

/-- **Stage 3 in `W`'s layout.** Halves `h = 0`, `A₂` plus lanes of `L` on their first `2^12`
cells that vanish on `Y` with a zero combination, such that the table is zero on the lines `0` to
`5` of the out-of-domain point. -/
theorem stage3W {α : Fin 6 → E} {z : Fin (e + 7) → E} {Y : Set K} {p : Fin (e + 5) → E}
    (hN : WConds α z Y p) (B A₂ : (Fin 6 → Bool) → (Fin e → Bool) → K)
    (hA₂ : ∀ x, ∑ u, cubeEq α u * algebraMap K E (A₂ u x) = 0) :
    ∃ A : (Fin 6 → Bool) → (Fin e → Bool) → K,
      (∀ u x, A u x ≠ A₂ u x → inL u = true ∧ bitsToNat x < 2 ^ runBits) ∧
      (∀ x, ∑ u, cubeEq α u * algebraMap K E (A u x) = 0) ∧
      (∀ u, ∀ y ∈ Y, laneEval (hatW e) (A u) y = laneEval (hatW e) (A₂ u) y) ∧
      ∀ j < 6, ∑ u, cubeEq (Rpt α z j) u *
        (eqb (z hC) false * mleK (A u) (zLo z) + eqb (z hC) true * mleK (B u) (zLo z)) = 0 := by
  obtain ⟨A, h1, h2, h3, h4⟩ := stage3_core inL (Rpt α z) (zLo z) hN.r12 hN.odd hN.sepZ
    (κ := eqb (z hC) false) (by simp only [eqb_false]; exact sub_ne_zero.2 hN.base.zh.symm)
    (fun u ↦ eqb (z hC) true * mleK (B u) (zLo z)) A₂ hA₂
  refine ⟨A, h1, h2, h3, fun j hj ↦ (Finset.sum_congr rfl fun u _ ↦ ?_).trans (h4 j hj)⟩
  ring

/-! ## The cancelling masks -/

/-- Stage 3's correction of stage 2's cells keeps their support's property. -/
theorem supp_of_correction {m : ℕ} {P : (Fin 6 → Bool) → (Fin m → Bool) → Prop}
    {A A₂ : (Fin 6 → Bool) → (Fin m → Bool) → K} (h₂ : ∀ u x, A₂ u x ≠ 0 → P u x)
    (h : ∀ u x, A u x ≠ A₂ u x → P u x) : ∀ u x, A u x ≠ 0 → P u x := fun u x hA ↦ by
  by_cases h2 : A u x = A₂ u x
  · exact h₂ u x (h2 ▸ hA)
  · exact h u x h2

/-- The cells of the constructed table are where `W`'s layout has masks. -/
theorem cellsOf_supp (B A : (Fin 6 → Bool) → (Fin e → Bool) → K)
    (S : (Fin 5 → Bool) → (Fin e → Bool) → K)
    (hB : ∀ v, B (Fin.cons true v) = S v)
    (hS : ∀ v x, S v x ≠ 0 → inD v = true ∨ (inS v = true ∧ bitsToNat x < 2 ^ hRunBits))
    (hA : ∀ u x, A u x ≠ 0 → inL u = true ∧ bitsToNat x < 2 ^ runBits) :
    ∀ x h u, ¬ (h = true ∧ u 0 = false) → wSupp x h u = false → cellsOf B A x h u = 0 := by
  intro x h u hc hs
  by_contra hne
  cases h
  · have := hA u x hne
    simp [wSupp, this.1, this.2] at hs
  · have hu0 : u 0 = true := by simpa using hc
    have hBu : B u x = S (Fin.tail u) x := by
      have hu : u = Fin.cons true (Fin.tail u) := by rw [← hu0, Fin.cons_self_tail]
      rw [hu, hB, Fin.tail_cons]
    have hS' : S (Fin.tail u) x ≠ 0 := by rw [← hBu]; exact hne
    rcases hS _ x hS' with h1 | ⟨h1, h2⟩
    · simp [wSupp, hu0, h1] at hs
    · simp [wSupp, hu0, h1, h2] at hs

/-- The halves `h = 1` of the lanes outside `L` are zero: their groups are outside `G`. -/
theorem Bt_eq_zero_of_not_inL (δ : Vector K (2 ^ (e + 5)))
    (S : (Fin 5 → Bool) → (Fin e → Bool) → K)
    (hS : ∀ v x, S v x ≠ 0 → inD v = true ∨ (inS v = true ∧ bitsToNat x < 2 ^ hRunBits))
    (u : Fin 6 → Bool) (hu : inL u = false) : Bt δ S u = fun _ ↦ 0 := by
  have hu0 : u 0 = true := by
    cases h : u 0
    · simp [inL, h] at hu
    · rfl
  have hG : inG (Fin.tail u) = false := by simpa [inL, hu0] using hu
  funext x
  simp only [Bt, hu0, Bool.true_eq_false, ↓reduceIte]
  by_contra hne
  have hG' : inD (Fin.tail u) = false ∧ inS (Fin.tail u) = false := by
    simpa [inG, gG, inD, inS] using hG
  rcases hS _ x hne with h1 | ⟨h1, _⟩
  · simp [hG'.1] at h1
  · simp [hG'.2] at h1

/-- **A mask of `W`'s pruned layout cancels a data difference.** Under the conditions `WConds` at
the points of the rows at `Q`, for every data difference `δ` that is zero at the data's point there
are masks `ρ` such that the view of the table of `δ` and `W`'s pruned masks `pruneW ρ` vanishes. -/
theorem exists_masks_of_wconds {R : ℕ} (he : e + 7 ≤ 64) (p : Vector E (e + 5)) {α : Fin 6 → E}
    {z : Fin (e + 7) → E} (Q : List ℕ) (hN : WConds α z (rowPoints Q) (dataFn p))
    (δ : Vector K (2 ^ (e + 5))) (hδ : multilinearEval (δ.toList.map ofK) p.toList = 0) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      ViewVanishes (e + 5 + 2) R (point p).toList (List.ofFn z) (List.ofFn α) Q
        (table δ (pruneW ρ)) := by
  classical
  obtain ⟨S, hSsupp, hC1, hC4⟩ := stage1W hN δ
  let T : (Fin 6 → Bool) → K → K := fun u y ↦
    -(normVanishingAt e y * laneEval (hatW e) (Bt δ S u) y)
  have hT0 : ∀ u, inL u = false → ∀ y, T u y = 0 := fun u hu y ↦ by
    simp only [T, Bt_eq_zero_of_not_inL δ S hSsupp u hu, laneEval_zero, mul_zero, neg_zero]
  have hT : ∀ y ∈ rowPoints Q, ∑ u, algebraMap K E (T u y) * cubeEq α u = 0 := fun y _ ↦ by
    have hsum : ∑ u, algebraMap K E (laneEval (hatW e) (Bt δ S u) y) * cubeEq α u = 0 := by
      simp only [laneEval, LeanPcs.ZkAlg.novel, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      calc ∑ u, algebraMap K E (Bt δ S u x) *
              algebraMap K E (prodW (fun b ↦ hatW e b y) 1 x) * cubeEq α u
          = algebraMap K E (prodW (fun b ↦ hatW e b y) 1 x) *
              ∑ u, cubeEq α u * algebraMap K E (Bt δ S u x) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
        _ = 0 := by rw [hC1 x, mul_zero]
    simp only [T, map_neg, map_mul, neg_mul, Finset.sum_neg_distrib, mul_assoc,
      ← Finset.mul_sum, hsum, mul_zero, neg_zero]
  obtain ⟨A₂, hA₂supp, hA₂row, hA₂F⟩ := stage2W hN T hT0 hT
  obtain ⟨A, hAsupp, hAF, hArow, hAz⟩ := stage3W hN (Bt δ S) A₂ hA₂F
  have hA := supp_of_correction hA₂supp hAsupp
  obtain ⟨ρ, hρ⟩ := exists_masks_W (cellsOf (Bt δ S) A)
    (cellsOf_supp (Bt δ S) A S (Bt_cons_true δ S) hSsupp hA)
  have hcell : ∀ x h u, cell (table δ (pruneW ρ)) x h u = cellsOf (Bt δ S) A x h u :=
    fun x h u ↦ by
      rw [cell_table]
      split_ifs with hc
      · simp [cellsOf, Bt, hc.1, hc.2]
      · exact hρ x h u hc
  refine ⟨ρ, ?_⟩
  rw [toList_point]
  refine viewVanishes_of_cells he p Q hN.base (table δ (pruneW ρ)) (Bt δ S) A hcell ?_ hC1 hAF
    (fun u y hy ↦ ?_) hC4 hAz
  · rw [tableEval_table_pointFn, hδ]
  · rw [hArow u y hy, hA₂row u y hy]
    simp only [T]; ring

/-! ## Moving a row that is not opened -/

/-- **The opened rows apart from the moved one**: positions below `2^N ≤ 2^64` other than `π` have
points other than `π`'s. -/
theorem ofBits_ne_of_ne {N : ℕ} (hN : N ≤ 64) {Q : List ℕ} {π : ℕ} (hπ : π < 2 ^ N)
    (hQπ : ∀ q ∈ Q, q < 2 ^ N ∧ q ≠ π) : ∀ q ∈ Q, K.ofBits q ≠ K.ofBits π := fun q hq h ↦ by
  have h64 : (2 : ℕ) ^ N ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hN
  exact (hQπ q hq).2 (K.ofBits_injOn (lt_of_lt_of_le (hQπ q hq).1 h64) (lt_of_lt_of_le hπ h64) h)

/-- **Lane values set on one row**: with `λ` cancelling the combination of the targets `tv`
weighed by `eq(α, ·)`, the values `tv + λ` on the row `y₀` and zero on the others have a zero
combination on every row. -/
theorem sum_rowTarget {α : Fin 6 → E} (tv lam : (Fin 6 → Bool) → K)
    (hlam : ∑ u, algebraMap K E (lam u) * cubeEq α u = -(∑ u, algebraMap K E (tv u) * cubeEq α u))
    (y₀ y : K) :
    ∑ u, algebraMap K E (if y = y₀ then tv u + lam u else 0) * cubeEq α u = 0 := by
  by_cases hy : y = y₀
  · simp only [hy, ↓reduceIte, map_add, add_mul, Finset.sum_add_distrib, hlam, add_neg_cancel]
  · simp [hy]

/-- **Every other word of a stacked row from `o`**: the words `o + 2k`, `k < 17`, of the stacked
row `π` (in range) are the table's lanes `63 - (o + 2k)` at the row's point. -/
theorem block_stackWordFast {m : ℕ} (he : m + 7 ≤ 64) (R : ℕ) (t : Vector K (2 ^ (m + 7)))
    {π : ℕ} (hπ : π < 2 ^ (m + 1 + R)) (o : ℕ) (ho : o + 32 < 64) (f : Fin 17 → K)
    (h : ∀ k : Fin 17,
      laneAt t (fun b : Fin 6 ↦ (64 - 1 - (o + 2 * k)).testBit b) (K.ofBits π) = f k) :
    (List.range 17).map (fun k ↦ (LeanVM.Prover.stackWordFast (m + 7) R t.toArray π).getD
      (o + 2 * k) 0) = List.ofFn f := by
  rw [stackWordFast_eq_laneAt he]
  refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
  have hk : k < 17 := by simpa using h₂
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse, List.getElem_map,
    List.getElem_range]
  simp only [List.length_map, List.length_range, hπ, ↓reduceIte]
  exact h ⟨k, hk⟩


/-- **The words of a row that `W`'s masks move**: words `1, 3, …, 33` of the row, those of the
data lanes `62, 60, …, 30` (a row holds the lanes in reverse order). -/
def wBlock (row : List K) : List K := (List.range 17).map fun k ↦ row.getD (2 * k + 1) 0

/-- **The lane values that `wBlock` reads as `τ`**: `τ`'s words on the data lanes `62, 60, …, 30` (`u_0 = 0`,
`30 ≤ u`), zero on the other lanes. -/
def rowTarget (τ : Fin 17 → K) (u : Fin 6 → Bool) : K :=
  if h : u 0 = false ∧ 30 ≤ bitsToNat u then
    τ ⟨(62 - bitsToNat u) / 2, by have : bitsToNat u < 64 := (by simpa using bitsToNat_lt u); omega⟩
  else 0

/-- A lane off `L` is a partner lane: `u_0 = 1`. -/
theorem partner_of_inL_false {u : Fin 6 → Bool} (hu : inL u = false) : u 0 = true := by
  cases h : u 0
  · simp [inL, h] at hu
  · rfl

/-- A lane off `L` is not a partner lane of a group of `D` (where `spanL`'s values may be nonzero). -/
theorem not_partnerD_of_inL_false {u : Fin 6 → Bool} (hu : inL u = false) :
    ¬ (u 0 = true ∧ inD (Fin.tail u) = true) := fun h ↦ by
  simp [inL, inG, gG, inD, partner_of_inL_false hu] at hu h
  simp_all

/-- `rowTarget` vanishes off `L`. -/
theorem rowTarget_of_inL_false (τ : Fin 17 → K) {u : Fin 6 → Bool} (hu : inL u = false) :
    rowTarget τ u = 0 := by
  simp [rowTarget, partner_of_inL_false hu]

/-- **A row whose data lanes hold `rowTarget τ`**: then the words `wBlock` of the stacked row (`π` in range) are
`τ`. -/
theorem wBlock_of_rowTarget {m : ℕ} (he : m + 7 ≤ 64) (R : ℕ) (t : Vector K (2 ^ (m + 7))) {π : ℕ}
    (hπ : π < 2 ^ (m + 1 + R)) (τ : Fin 17 → K)
    (h : ∀ u : Fin 6 → Bool, u 0 = false → laneAt t u (K.ofBits π) = rowTarget τ u) :
    wBlock (LeanVM.Prover.stackWordFast (m + 7) R t.toArray π) = List.ofFn τ := by
  unfold wBlock
  simp only [show ∀ k, 2 * k + 1 = 1 + 2 * k from fun k ↦ Nat.add_comm _ _]
  refine block_stackWordFast he R t hπ 1 (by norm_num) τ fun ⟨k, hk⟩ ↦ ?_
  have hs : 64 - 1 - (1 + 2 * k) = 62 - 2 * k := by omega
  have hnat : bitsToNat (fun b : Fin 6 ↦ (64 - 1 - (1 + 2 * k)).testBit b) = 62 - 2 * k := by
    rw [hs]; exact nat_bits_lt64 _ (by omega)
  have hc : (64 - 1 - (1 + 2 * k)).testBit (0 : Fin 6) = false ∧
      30 ≤ bitsToNat (fun b : Fin 6 ↦ (64 - 1 - (1 + 2 * k)).testBit b) := by
    refine ⟨?_, by rw [hnat]; omega⟩
    rw [hs]; simp only [Fin.val_zero, Nat.testBit_zero]; simp; omega
  rw [h (fun b : Fin 6 ↦ (64 - 1 - (1 + 2 * k)).testBit b) hc.1, rowTarget, dite_eq_left hc]
  congr 1
  apply Fin.ext
  simp only [hnat]
  omega

/-- **A mask of `W`'s pruned layout moves a row that is not opened.** Under the conditions
`WConds` at the points of the rows at `Q` and at a position `π` that is not in `Q`, for every `τ`
there are masks `ρ` such that the view of the table of zero data and `pruneW ρ` vanishes and the
words `wBlock` of its row at `π` are `τ`. The construction: the lanes' values `rowTarget τ` on the row at `π`,
completed by `spanL` to a zero combination, set by `stage2W` and corrected by `stage3W`. -/
theorem exists_masks_moving_row_of_wconds {R : ℕ} (he : e + 7 ≤ 64) (hR : e + 1 + R ≤ 64)
    (p : Vector E (e + 5)) {α : Fin 6 → E} {z : Fin (e + 7) → E} (Q : List ℕ) (π : ℕ)
    (hπ : π < 2 ^ (e + 1 + R)) (hQπ : ∀ q ∈ Q, q < 2 ^ (e + 1 + R) ∧ q ≠ π)
    (hN : WConds α z (rowPoints (π :: Q)) (dataFn p)) (τ : Fin 17 → K) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      ViewVanishes (e + 5 + 2) R (point p).toList (List.ofFn z) (List.ofFn α) Q
          (table (Vector.replicate _ 0) (pruneW ρ)) ∧
        wBlock (LeanVM.Prover.stackWordFast (e + 5 + 2) R
          (table (Vector.replicate _ 0) (pruneW ρ)).toArray π) = List.ofFn τ := by
  classical
  have hyπ := ofBits_ne_of_ne hR hπ hQπ
  have hmemQ : ∀ y ∈ rowPoints Q, y ∈ rowPoints (π :: Q) := fun y ⟨q, hq, hy⟩ ↦
    ⟨q, List.mem_cons_of_mem _ hq, hy⟩
  have hmemπ : K.ofBits π ∈ rowPoints (π :: Q) := ⟨π, List.mem_cons_self, rfl⟩
  have hneQ : ∀ y ∈ rowPoints Q, y ≠ K.ofBits π := fun y ⟨q, hq, hy⟩ ↦ hy ▸ hyπ q hq
  -- the lanes' values on the row at `π`, of zero combination
  obtain ⟨lam, hlam0, hlam⟩ := spanL hN (-(∑ u, algebraMap K E (rowTarget τ u) * cubeEq α u))
  let T : (Fin 6 → Bool) → K → K := fun u y ↦ if y = K.ofBits π then rowTarget τ u + lam u else 0
  have hT0 : ∀ u, inL u = false → ∀ y, T u y = 0 := fun u hu y ↦ by
    simp [T, rowTarget_of_inL_false τ hu, hlam0 u (not_partnerD_of_inL_false hu)]
  -- the masks: stage 2 sets the values, stage 3 corrects the out-of-domain lines
  obtain ⟨A₂, hA₂supp, hA₂row, hA₂F⟩ :=
    stage2W hN T hT0 fun y _ ↦ sum_rowTarget (rowTarget τ) lam hlam (K.ofBits π) y
  let B : (Fin 6 → Bool) → (Fin e → Bool) → K := fun _ _ ↦ 0
  obtain ⟨A, hAsupp, hAF, hArow, hAz⟩ := stage3W hN B A₂ hA₂F
  have hA := supp_of_correction hA₂supp hAsupp
  obtain ⟨ρ, hρ⟩ := exists_masks_W (cellsOf B A)
    (cellsOf_supp B A (fun _ _ ↦ 0) (fun _ ↦ rfl) (fun _ _ h ↦ absurd rfl h) hA)
  set Δ : Vector K (2 ^ (e + 7)) := table (Vector.replicate (2 ^ (e + 5)) 0) (pruneW ρ) with hΔ
  have hcell : ∀ x h u, cell Δ x h u = cellsOf B A x h u := fun x h u ↦ by
    rw [hΔ, cell_table]
    split_ifs with hc
    · simp [cellsOf, B, hc.1, dcell_replicate_zero]
    · exact hρ x h u hc
  have hA' : ∀ u, (fun x ↦ cell Δ x false u) = A u := fun u ↦ funext fun x ↦ by
    rw [hcell]; rfl
  have hB' : ∀ u, (fun x ↦ cell Δ x true u) = B u := fun u ↦ funext fun x ↦ by
    rw [hcell]; rfl
  have hBz : ∀ u y, laneEval (hatW e) (B u) y = 0 := fun u y ↦ laneEval_zero _ y
  refine ⟨ρ, ?_, ?_⟩
  · rw [toList_point]
    refine viewVanishes_of_cells he p Q hN.base Δ B A hcell ?_ (fun x ↦ by simp [B]) hAF
      (fun u y hy ↦ ?_) (fun j _ _ ↦ ?_) hAz
    · rw [eval_cells', sum_bool, pointFn_hC]
      simp only [eqb_true, eqb_false, sub_self, zero_mul, zero_add, hB', B, mleK_zero,
        mul_zero, Finset.sum_const_zero]
    · rw [hArow u y (hmemQ y hy), hA₂row u y (hmemQ y hy), hBz u y, mul_zero, add_zero]
      simp only [T, hneQ y hy, ↓reduceIte]
    · simp only [B, mleK_zero, mul_zero, Finset.sum_const_zero]
  · refine wBlock_of_rowTarget he R Δ hπ τ fun u hu0 ↦ ?_
    have hl : lam u = 0 := hlam0 u fun h ↦ by rw [hu0] at h; exact Bool.false_ne_true h.1
    rw [laneAt, hA', hB', hBz u (K.ofBits π), mul_zero, add_zero, hArow _ _ hmemπ, hA₂row _ _ hmemπ]
    simp only [T, ↓reduceIte, hl, add_zero]

end

end Membership.Zk.W

end
