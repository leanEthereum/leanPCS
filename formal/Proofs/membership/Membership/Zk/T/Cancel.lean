module

public import Membership.Zk.T.View

/-!
# `T`'s pruned masks cancel a data difference (Lemma 6′)

`docs/ZK_PLAIN_WHIR.md` §9.3 on the lanes `T`'s pruned layout masks (`docs/night/mmask.md` §2):
the lanes `L_T` (`inLT`): the lanes `a = 0` of the groups `0 … 24`, the partner lanes `a = 1` of
`G`. The three stages, under `TConds`:

* `stage1T`: the free words `S` of the partner lanes of `G`, slot by slot: dense on `D` (N1′), on
  the first `2^6` cells of the slot `(0, 0)` elsewhere in `G` (the claim's moves, steered by (N3′)),
  so that every slot of the lanes, weighed by `eq(α, ·)`, sums to zero and the claim's lines `1 … 5`
  are zero.
* `stage2T`: the `κ`-masks `A` of the lanes of `L_T` on their first `2^12` cells, with the rows on
  `Y` (`A(y) = −row(y) / c2(y)`, (C2)) and a zero combination.
* `stage3T`: a correction of the `κ`-masks on their first `2^12` cells that vanish on `Y`, steered
  on `L_T` by (N5′) to set the out-of-domain point's lines, weighed by `eKap` of its slot
  coordinates.

`exists_cells_cancelling`, `exists_cells_moving_row`: the cells, for a data difference zero at the
claim and for no data with a row moved.
-/

@[expose] public section

namespace Membership.Zk.T

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanPcs LeanPcs.Zk LeanPcs.ZkAlg
open Membership.Zk.W

noncomputable section

variable {d : ℕ}

/-- The extension of the zero table is zero. -/
theorem mleK_zero' {r : ℕ} (p : Fin r → E) : mleK (0 : (Fin r → Bool) → K) p = 0 := mleK_zero p

/-! ## The lanes and the conditions -/

/-- `L_T`: the lanes `a = 0` of the groups below `25` and the partner lanes of `G`. -/
def inLT (u : Fin 6 → Bool) : Bool :=
  (!u 0 && decide (bitsToNat (Fin.tail u) < 25)) || (u 0 && inG (Fin.tail u))

/-- **`L_T` holds the supports of (N5′)'s separating products.** -/
theorem sepSupp_inLT (u : Fin 6 → Bool) (h : SepSupp 6 u) : inLT u = true := by
  have hG := sepSupp_inG (Fin.tail u) (by
    rcases h with h | h
    · refine .inl fun b hb1 hb2 ↦ ?_
      have := h b.succ (by simp; omega) (by simp; omega)
      simpa [Fin.tail] using this
    · exact .inr fun b b' hb hb' ↦ Fin.succ_injective _ (h b.succ b'.succ hb hb'))
  unfold inLT
  cases hu : u 0
  · have : bitsToNat (Fin.tail u) < 25 := by
      have h' : gG (bitsToNat (Fin.tail u)) = true := hG
      simp only [gG, gD, gS, Bool.or_eq_true, decide_eq_true_eq, List.contains_cons,
        List.contains_nil, Bool.or_false, beq_iff_eq] at h'
      omega
    simp [this]
  · simp [hG]

/-- The lines of the data point's groups, `R'_i = (α_{B,<i}, q_{G,≥i})`. -/
def R'q (α : Fin 6 → E) (q : Fin (d + 6) → E) (i : Fin 5) : Fin 5 → E := fun b ↦
  if b.val < i.val then α b.succ else qG q b

/-- **The conditions of `T`'s pruned cancelling masks** at the slot constants `c₁, c₂`, the fold
challenges `α`, the out-of-domain point `z`, the points `Y` of the opened rows and the data point
`q`. -/
structure TConds (c₁ c₂ : E) (α : Fin 6 → E) (z : Fin (d + 1 + 7) → E) (Y : Set K)
    (q : Fin (d + 6) → E) : Prop where
  r12 : runBits ≤ d
  r6 : hRunBits ≤ d
  /-- The `κ`-part is invisible at the slot constants (C1). -/
  kc : eKap c₁ c₂ = 0
  /-- The claim reads the slot `(0, 0)` (stage 1's moves). -/
  fstar : eqb c₂ false * eqb c₁ false ≠ 0
  lineP0 : α 0 ≠ 0
  lineP : ∀ b : Fin 5, α b.succ ≠ qG q b
  lineZ : ∀ b, α b ≠ z (laneC b)
  /-- Lanes of `2^12` cells take any values on `Y`. -/
  interp : ∀ t : K → K, ∃ A : (Fin runBits → Bool) → K, ∀ y ∈ Y, laneEval (hatW runBits) A y = t y
  /-- (C2): the `κ`-part reaches the rows on `Y`. -/
  c2ne : ∀ y ∈ Y, cTwo d y ≠ 0
  /-- (N1′). -/
  spanD : ∀ x : E, ∃ V : (Fin 5 → Bool) → K, (∀ v, inD v = false → V v = 0) ∧ mleK V (αB α) = x
  /-- (N2). -/
  claim : ∀ x : E, ∃ H : (Fin hRunBits → Bool) → K, mleK (lowExt hRunBits r6 H) (qPos q) = x
  /-- (N3′). -/
  sepP : LinearIndependent E (Sum.elim
    (fun i : Fin 5 ↦ fun v : {v // inG v = true} ↦ cubeEq (R'q α q i) v.val)
    (fun t : Fin 3 ↦ fun v : {v // inG v = true} ↦ cubeEq (fun b ↦ frob^[t] (αB α b)) v.val))
  /-- Lanes of `2^12` cells that vanish on `Y` reach every value at the in-lane coordinates of
  `z`. -/
  odd : ∀ v : E, ∃ G ∈ GQ (hatW runBits) Y, mleK (lowExt runBits r12 G) (wPos z) = v
  /-- The `κ`-part is visible at the out-of-domain point. -/
  kz : eKap (z ⟨d, by omega⟩) (z hC) ≠ 0
  /-- (N5′). -/
  sepZ : LinearIndependent E (Sum.elim
    (fun j : Fin 6 ↦ fun u : {u // inLT u = true} ↦ cubeEq (Rpt α z j) u.val)
    (fun t : Fin 3 ↦ fun u : {u // inLT u = true} ↦ cubeEq (fun b ↦ frob^[t] (α b)) u.val))

variable {c₁ c₂ : E} {α : Fin 6 → E} {z : Fin (d + 1 + 7) → E} {Y : Set K} {q : Fin (d + 6) → E}

/-- The weights of the partner lanes of `D` reach `E`. -/
theorem spanLT (hN : TConds c₁ c₂ α z Y q) (x : E) :
    ∃ lam : (Fin 6 → Bool) → K, (∀ u, ¬ (u 0 = true ∧ inD (Fin.tail u) = true) → lam u = 0) ∧
      ∑ u, algebraMap K E (lam u) * cubeEq α u = x := by
  have hα0 : α 0 ≠ 0 := hN.lineP0
  obtain ⟨V, hV0, hV⟩ := hN.spanD (x / α 0)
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

/-- A partner lane of `D` is in `L_T`. -/
theorem inLT_of_inD {u : Fin 6 → Bool} (h0 : u 0 = true) (hD : inD (Fin.tail u) = true) :
    inLT u = true := by
  have : gD (bitsToNat (Fin.tail u)) = true := hD
  simp [inLT, h0, inG, gG, this]

/-! ## Stage 1 -/

/-- The lines of the claim's point: the first fold challenge, then `R'q`. -/
theorem Rpt_tPointFn (j : ℕ) (hj1 : 1 ≤ j) (hj6 : j < 6) :
    Rpt α (tPointFn c₁ c₂ q) j 0 = α 0 ∧
      αB (Rpt α (tPointFn c₁ c₂ q) j) = R'q α q ⟨j - 1, by omega⟩ := by
  refine ⟨?_, ?_⟩
  · have : (0 : Fin 6).val < j := by simp only [Fin.val_zero]; omega
    simp only [Rpt, this, ↓reduceIte]
  · funext b
    simp only [αB, Rpt, R'q, Fin.val_succ]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · exact tPointFn_laneC_succ b

/-- **Stage 1 in `T`'s layout.** Free words `S` of the partner lanes, dense on `D`, on the first
`2^6` cells of the slot `(0, 0)` elsewhere in `G`, zero outside `G`, such that every slot of the
lanes, weighed by `eq(α, ·)`, sums to zero, and the table is zero on the lines `1` to `5` of the
claim's point. -/
theorem stage1T (hN : TConds c₁ c₂ α z Y q) (D : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K) :
    ∃ S : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K,
      (∀ v x'' f₀ f₁, S v x'' f₀ f₁ ≠ 0 →
        inD v = true ∨ (inS v = true ∧ bitsToNat x'' < 2 ^ hRunBits)) ∧
      (∀ x'' f₀ f₁, ∑ u, cubeEq α u * algebraMap K E (dsPart D S u x'' f₀ f₁) = 0) ∧
      ∀ j, 1 ≤ j → j < 6 →
        ∑ u, cubeEq (Rpt α (tPointFn c₁ c₂ q) j) u * dsAt D S u (tPointFn c₁ c₂ q) = 0 := by
  classical
  have hα0 : α 0 ≠ 0 := hN.lineP0
  set eB : (Fin 5 → Bool) → E := cubeEq (αB α)
  set wf : E := eqb c₂ false * eqb c₁ false with hwf
  have hwf0 : wf ≠ 0 := hN.fstar
  let Ds : (Fin d → Bool) → Bool → Bool → E := fun x'' f₀ f₁ ↦
    ∑ v, eB v * algebraMap K E (D v x'' f₀ f₁)
  choose S0 hS00 hS0 using fun (p : (Fin d → Bool) × Bool × Bool) ↦
    hN.spanD (-((1 - α 0) * Ds p.1 p.2.1 p.2.2) / α 0)
  -- the claim's reading of a lane's slots
  let rd : ((Fin d → Bool) → Bool → Bool → K) → E := fun F ↦
    ∑ f₁ : Bool, eqb c₂ f₁ * ∑ f₀ : Bool, eqb c₁ f₀ * mleK (fun x'' ↦ F x'' f₀ f₁) (qPos q)
  let dP : (Fin 5 → Bool) → E := fun v ↦ rd (D v)
  let σ0 : (Fin 5 → Bool) → E := fun v ↦ rd (fun x'' f₀ f₁ ↦ S0 (x'', f₀, f₁) v)
  let U := {v : Fin 5 → Bool // inG v = true}
  let M := (Fin hRunBits → Bool) → K
  let ext : M →ₗ[K] ((Fin d → Bool) → K) := lowExtLin hRunBits hN.r6
  let ev : M →ₗ[K] (Unit → E) := LinearMap.pi fun _ ↦ wf • (mleKLin (qPos q)).comp ext
  have hev : Function.Surjective ev := fun f ↦ by
    obtain ⟨H, hH⟩ := hN.claim (f () / wf)
    refine ⟨H, funext fun _ ↦ ?_⟩
    show wf • mleK (lowExt hRunBits hN.r6 H) (qPos q) = f ()
    rw [hH, smul_eq_mul, mul_div_cancel₀ _ hwf0]
  let τ : Unit → Fin 5 → E := fun _ i ↦
    -(∑ v, cubeEq (R'q α q i) v * ((1 - α 0) * dP v + α 0 * σ0 v)) / α 0
  have hli : ∀ k : Unit, LinearIndependent E (Sum.elim
      ((fun (_ : Unit) (i : Fin 5) (v : U) ↦ cubeEq (R'q α q i) v.val) k)
      (fun t : Fin 3 ↦ fun v : U ↦ frob^[t] ((fun v : U ↦ eB v.val) v))) := fun _ ↦ by
    convert hN.sepP using 1
    funext s v
    rcases s with i | t
    · rfl
    · exact frob_iter_cubeEq t _ _
  obtain ⟨X, hXrel, hXτ⟩ := steer_pairing (U := U) (fun v ↦ eB v.val) ev hev
    (fun _ i v ↦ cubeEq (R'q α q i) v.val) hli τ
  let Xf : (Fin 5 → Bool) → (Fin d → Bool) → K := fun v ↦
    if h : inG v = true then ext (X ⟨v, h⟩) else 0
  let S : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K := fun v x'' f₀ f₁ ↦
    S0 (x'', f₀, f₁) v + if f₀ = false ∧ f₁ = false then Xf v x'' else 0
  have hXf0 : ∀ x'', ∑ v, algebraMap K E (Xf v x'') * eB v = 0 := fun x'' ↦ by
    have h := hXrel ((LinearMap.proj x'').comp ext)
    rw [← sum_dite_subtype (fun v ↦ inG v = true)
      (fun v : U ↦ algebraMap K E (((LinearMap.proj x'').comp ext) (X v)) * eB v.val)] at h
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans h
    by_cases hv : inG v = true
    · simp only [Xf, hv, ↓reduceDIte]; rfl
    · simp only [Xf, hv, ↓reduceDIte, Pi.zero_apply, map_zero, zero_mul, Bool.false_eq_true]
  have hXslot : ∀ x'' f₀ f₁, ∑ v, algebraMap K E (if f₀ = false ∧ f₁ = false then Xf v x'' else 0) *
      eB v = 0 := fun x'' f₀ f₁ ↦ by
    by_cases hf : f₀ = false ∧ f₁ = false
    · simp only [hf, and_self, ↓reduceIte]; exact hXf0 x''
    · simp only [hf, ↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero]
  refine ⟨S, fun v x'' f₀ f₁ hS ↦ ?_, fun x'' f₀ f₁ ↦ ?_, fun j hj1 hj6 ↦ ?_⟩
  · by_cases hD : inD v = true
    · exact .inl hD
    · have hS0' : S0 (x'', f₀, f₁) v = 0 := hS00 _ v (by simpa using hD)
      have hXv : Xf v x'' ≠ 0 := by
        by_contra hX
        apply hS
        simp only [S, hS0', zero_add]
        split_ifs <;> simp [hX]
      by_cases hv : inG v = true
      · have hlt := lt_of_lowExt_ne_zero (h := hN.r6) (A := X ⟨v, hv⟩) (x := x'')
          (by simpa [Xf, hv, ext, lowExtLin] using hXv)
        have hD' : gD (bitsToNat v) = false := by simpa [inD] using hD
        exact .inr ⟨by simpa [inS, inG, gG, hD'] using hv, hlt⟩
      · exact absurd (by simp [Xf, hv]) hXv
  · rw [sum_cons, sum_bool]
    simp only [cubeEq_cons, dsPart, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
      Bool.true_eq_false, eqb_false, eqb_true]
    have h1 : ∑ v, (1 - α 0) * eB v * algebraMap K E (D v x'' f₀ f₁) = (1 - α 0) * Ds x'' f₀ f₁ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    have hS : ∑ v, algebraMap K E (S0 (x'', f₀, f₁) v) * eB v =
        -((1 - α 0) * Ds x'' f₀ f₁) / α 0 := hS0 (x'', f₀, f₁)
    have h2 : ∑ v, α 0 * eB v * algebraMap K E (S v x'' f₀ f₁) = -((1 - α 0) * Ds x'' f₀ f₁) := by
      calc ∑ v, α 0 * eB v * algebraMap K E (S v x'' f₀ f₁)
          = ∑ v, (α 0 * (algebraMap K E (S0 (x'', f₀, f₁) v) * eB v) +
              α 0 * (algebraMap K E (if f₀ = false ∧ f₁ = false then Xf v x'' else 0) * eB v)) :=
            Finset.sum_congr rfl fun v _ ↦ by simp only [S, map_add]; ring
        _ = α 0 * ∑ v, algebraMap K E (S0 (x'', f₀, f₁) v) * eB v +
              α 0 * ∑ v, algebraMap K E (if f₀ = false ∧ f₁ = false then Xf v x'' else 0) *
                eB v := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = -((1 - α 0) * Ds x'' f₀ f₁) := by
            rw [hS, hXslot, mul_zero, add_zero, mul_div_assoc', mul_div_cancel_left₀ _ hα0]
    rw [h1, h2]
    ring
  · obtain ⟨hR0, hRS⟩ := Rpt_tPointFn (c₁ := c₁) (c₂ := c₂) (q := q) (α := α) j hj1 hj6
    rw [sum_cons, sum_bool]
    simp only [cubeEq_cons, hR0, hRS, eqb_false, eqb_true]
    set R' := R'q α q ⟨j - 1, by omega⟩ with hR'
    have hτ : ∑ v : U, cubeEq R' v.val * ev (X v) () = τ () ⟨j - 1, by omega⟩ :=
      hXτ () ⟨j - 1, by omega⟩
    have hdsA : ∀ v, dsAt D S (Fin.cons false v) (tPointFn c₁ c₂ q) = dP v := fun v ↦ by
      simp only [dsAt, dsPart, Fin.cons_zero, Fin.tail_cons, ↓reduceIte, tPointFn_hC,
        tPointFn_d, wPos_tPointFn, dP, rd]
    have hXm : ∀ v, mleK (Xf v) (qPos q) * wf =
        if h : inG v = true then ev (X ⟨v, h⟩) () else 0 := fun v ↦ by
      by_cases hv : inG v = true
      · simp only [Xf, hv, ↓reduceDIte]
        show mleK (lowExt hRunBits hN.r6 (X ⟨v, hv⟩)) (qPos q) * wf =
          wf • mleK (lowExt hRunBits hN.r6 (X ⟨v, hv⟩)) (qPos q)
        rw [smul_eq_mul, mul_comm]
      · simp only [Xf, hv, ↓reduceDIte, Bool.false_eq_true]
        rw [mleK_zero', zero_mul]
    have hdsB : ∀ v, dsAt D S (Fin.cons true v) (tPointFn c₁ c₂ q) =
        σ0 v + mleK (Xf v) (qPos q) * wf := fun v ↦ by
      simp only [dsAt, dsPart, Fin.cons_zero, Fin.tail_cons, Bool.true_eq_false, ↓reduceIte,
        tPointFn_hC, tPointFn_d, wPos_tPointFn, σ0, rd, S]
      have hadd : ∀ f₀ f₁, mleK (fun x'' ↦ S0 (x'', f₀, f₁) v +
          if f₀ = false ∧ f₁ = false then Xf v x'' else 0) (qPos q) =
          mleK (fun x'' ↦ S0 (x'', f₀, f₁) v) (qPos q) +
            (if f₀ = false ∧ f₁ = false then mleK (Xf v) (qPos q) else 0) := fun f₀ f₁ ↦ by
        rw [show (fun x'' ↦ S0 (x'', f₀, f₁) v + if f₀ = false ∧ f₁ = false then Xf v x'' else 0) =
          (fun x'' ↦ S0 (x'', f₀, f₁) v) + (fun x'' ↦ if f₀ = false ∧ f₁ = false then Xf v x''
            else 0) from rfl, mleK_add]
        split_ifs
        · rfl
        · rw [mleK_zero]
      simp only [hadd, sum_bool]
      simp only [and_self, ↓reduceIte, Bool.true_eq_false, and_false, false_and, add_zero, hwf]
      ring
    have hXsum : ∑ v, cubeEq R' v * (mleK (Xf v) (qPos q) * wf) =
        ∑ v : U, cubeEq R' v.val * ev (X v) () := by
      rw [← sum_dite_subtype (fun v ↦ inG v = true) (fun v : U ↦ cubeEq R' v.val * ev (X v) ())]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hXm]
      by_cases hv : inG v = true
      · simp only [hv, ↓reduceDIte]
      · simp only [hv, ↓reduceDIte, Bool.false_eq_true, mul_zero]
    simp only [hdsA, hdsB]
    calc _ = ∑ v, cubeEq R' v * ((1 - α 0) * dP v + α 0 * σ0 v) +
          α 0 * ∑ v, cubeEq R' v * (mleK (Xf v) (qPos q) * wf) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ = 0 := by
          rw [hXsum, hτ]
          simp only [τ]
          rw [mul_div_assoc', mul_div_cancel_left₀ _ hα0]
          ring

/-! ## Stage 2 -/

/-- **Stage 2 in `T`'s layout.** For targets `T` on `Y`, zero off `L_T`, whose
`eq(α, ·)`-combination vanishes on `Y`: `κ`-masks `A` of the lanes of `L_T` on their first `2^12`
cells, zero off `L_T`, with the values `T` on `Y` and a zero combination. -/
theorem stage2T (hN : TConds c₁ c₂ α z Y q) (T : (Fin 6 → Bool) → K → K)
    (hT0 : ∀ u, inLT u = false → ∀ y, T u y = 0)
    (hT : ∀ y ∈ Y, ∑ u, algebraMap K E (T u y) * cubeEq α u = 0) :
    ∃ A : (Fin 6 → Bool) → (Fin d → Bool) → K,
      (∀ u x, A u x ≠ 0 → inLT u = true ∧ bitsToNat x < 2 ^ runBits) ∧
      (∀ u, ∀ y ∈ Y, laneEval (hatW d) (A u) y = T u y) ∧
      ∀ x, ∑ u, cubeEq α u * algebraMap K E (A u x) = 0 := by
  classical
  let U := {u : Fin 6 → Bool // inLT u = true}
  have hc : ∀ x : E, ∃ lam : U → K, ∑ u : U, algebraMap K E (lam u) * cubeEq α u.val = x := by
    intro x
    obtain ⟨lam, hlam0, hlam⟩ := spanLT hN x
    refine ⟨fun u ↦ lam u.val, ?_⟩
    rw [← hlam, sum_eq_sum_subtype (fun u ↦ inLT u = true) _ fun u hu ↦ by
      have hl : lam u = 0 := hlam0 u fun h ↦ hu (inLT_of_inD h.1 h.2)
      rw [hl, map_zero, zero_mul]]
  obtain ⟨A', hA'row, hA'F⟩ := exists_lanes (hatW runBits) Y hN.interp (fun u : U ↦ cubeEq α u.val)
    hc (fun u ↦ T u.val) fun y hy ↦ by
      rw [← sum_eq_sum_subtype (fun u ↦ inLT u = true) (fun u ↦ algebraMap K E (T u y) * cubeEq α u)
        fun u hu ↦ by rw [hT0 u (by simpa using hu), map_zero, zero_mul]]
      exact hT y hy
  let A : (Fin 6 → Bool) → (Fin d → Bool) → K := fun u ↦
    if h : inLT u = true then lowExt runBits hN.r12 (A' ⟨u, h⟩) else 0
  refine ⟨A, fun u x hA ↦ ?_, fun u y hy ↦ ?_, fun x ↦ ?_⟩
  · by_cases hu : inLT u = true
    · refine ⟨hu, lt_of_lowExt_ne_zero (h := hN.r12) (A := A' ⟨u, hu⟩) ?_⟩
      simpa [A, hu] using hA
    · exact absurd (by simp [A, hu]) hA
  · by_cases hu : inLT u = true
    · simp only [A, hu, ↓reduceDIte]
      rw [laneEval_lowExt]
      exact hA'row ⟨u, hu⟩ y hy
    · simp only [A, hu, ↓reduceDIte, Bool.false_eq_true]
      rw [laneEval_zero', hT0 u (by simpa using hu)]
  · rw [sum_eq_sum_subtype (fun u ↦ inLT u = true) _ fun u hu ↦ by
      simp [A, hu]]
    by_cases hx : ∀ b : Fin d, runBits ≤ b.val → x b = false
    · have := hA'F (fun b ↦ x (Fin.castLE hN.r12 b))
      refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans this
      simp only [A, u.2, ↓reduceDIte, lowExt]
      rw [ite_eq_left hx, mul_comm]
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp only [A, u.2, ↓reduceDIte, lowExt, hx, ↓reduceIte, map_zero, mul_zero]

/-! ## Stage 3 -/

/-- **Stage 3 in `T`'s layout.** `κ`-masks, `A₂` plus lanes of `L_T` on their first `2^12`
cells that vanish on `Y` with a zero combination, such that the table is zero on the lines `0` to
`5` of the out-of-domain point, `B` the data-or-free part there. -/
theorem stage3T (hN : TConds c₁ c₂ α z Y q) (B : (Fin 6 → Bool) → E)
    (A₂ : (Fin 6 → Bool) → (Fin d → Bool) → K)
    (hA₂ : ∀ x, ∑ u, cubeEq α u * algebraMap K E (A₂ u x) = 0) :
    ∃ A : (Fin 6 → Bool) → (Fin d → Bool) → K,
      (∀ u x, A u x ≠ A₂ u x → inLT u = true ∧ bitsToNat x < 2 ^ runBits) ∧
      (∀ x, ∑ u, cubeEq α u * algebraMap K E (A u x) = 0) ∧
      (∀ u, ∀ y ∈ Y, laneEval (hatW d) (A u) y = laneEval (hatW d) (A₂ u) y) ∧
      ∀ j < 6, ∑ u, cubeEq (Rpt α z j) u *
        (B u + eKap (z ⟨d, by omega⟩) (z hC) * mleK (A u) (wPos z)) = 0 := by
  classical
  let U := {u : Fin 6 → Bool // inLT u = true}
  let G := GQ (hatW runBits) Y
  let ext : ((Fin runBits → Bool) → K) →ₗ[K] ((Fin d → Bool) → K) := lowExtLin runBits hN.r12
  let ev : G →ₗ[K] (Unit → E) :=
    LinearMap.pi fun _ ↦ (mleKLin (wPos z)).comp (ext.comp G.subtype)
  have hev : Function.Surjective ev := fun v ↦ by
    obtain ⟨g, hg, hgv⟩ := hN.odd (v ())
    exact ⟨⟨g, hg⟩, funext fun _ ↦ hgv⟩
  let φ0 : (Fin 6 → Bool) → E := fun u ↦
    B u + eKap (z ⟨d, by omega⟩) (z hC) * mleK (A₂ u) (wPos z)
  let τ : Unit → Fin 6 → E := fun _ j ↦
    -(∑ u, cubeEq (Rpt α z j) u * φ0 u) / eKap (z ⟨d, by omega⟩) (z hC)
  have hli : ∀ k : Unit, LinearIndependent E (Sum.elim
      ((fun (_ : Unit) (j : Fin 6) (u : U) ↦ cubeEq (Rpt α z j) u.val) k)
      (fun t : Fin 3 ↦ fun u : U ↦ frob^[t] ((fun u : U ↦ cubeEq α u.val) u))) := fun _ ↦ by
    convert hN.sepZ using 1
    funext s u
    rcases s with j | t
    · rfl
    · exact frob_iter_cubeEq t _ _
  obtain ⟨X, hXrel, hXτ⟩ := steer_pairing (U := U) (J := Fin 6) (fun u ↦ cubeEq α u.val) ev hev
    (fun _ j u ↦ cubeEq (Rpt α z j) u.val) hli τ
  let Xf : (Fin 6 → Bool) → (Fin d → Bool) → K := fun u ↦
    if h : inLT u = true then ext (X ⟨u, h⟩ : (Fin runBits → Bool) → K) else 0
  refine ⟨fun u ↦ A₂ u + Xf u, fun u x hA ↦ ?_, fun x ↦ ?_, fun u y hy ↦ ?_, fun j hj ↦ ?_⟩
  · have hX : Xf u x ≠ 0 := fun h ↦ hA (by simp [h])
    by_cases hu : inLT u = true
    · exact ⟨hu, lt_of_lowExt_ne_zero (h := hN.r12) (by simpa [Xf, hu, ext, lowExtLin] using hX)⟩
    · exact absurd (by simp [Xf, hu]) hX
  · have h0 : ∑ u, algebraMap K E (Xf u x) * cubeEq α u = 0 := by
      have h := hXrel ((LinearMap.proj x).comp (ext.comp G.subtype))
      rw [← sum_dite_subtype (fun u ↦ inLT u = true) (fun u : U ↦
        algebraMap K E (((LinearMap.proj x).comp (ext.comp G.subtype)) (X u)) * cubeEq α u.val)]
        at h
      refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans h
      by_cases hu : inLT u = true
      · simp only [Xf, hu, ↓reduceDIte]; rfl
      · simp only [Xf, hu, ↓reduceDIte, Pi.zero_apply, map_zero, zero_mul, Bool.false_eq_true]
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, hA₂, zero_add]
    exact (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans h0
  · rw [laneEval_add]
    by_cases hu : inLT u = true
    · have hmem := (X ⟨u, hu⟩).2
      have : laneEval (hatW d) (Xf u) y = 0 := by
        simp only [Xf, hu, ↓reduceDIte]
        show laneEval (hatW d) (lowExt runBits hN.r12 _) y = 0
        rw [laneEval_lowExt]
        exact mem_GQ.1 hmem y hy
      rw [this, add_zero]
    · simp only [Xf, hu, ↓reduceDIte, Bool.false_eq_true]
      rw [laneEval_zero', add_zero]
  · have hne : eKap (z ⟨d, by omega⟩) (z hC) ≠ 0 := hN.kz
    have hτ : ∑ u : U, cubeEq (Rpt α z j) u.val * ev (X u) () = τ () ⟨j, hj⟩ := hXτ () ⟨j, hj⟩
    have hXm : ∀ u, mleK (Xf u) (wPos z) = if h : inLT u = true then ev (X ⟨u, h⟩) () else 0 :=
      fun u ↦ by
        by_cases hu : inLT u = true
        · simp only [Xf, hu, ↓reduceDIte]; rfl
        · simp only [Xf, hu, ↓reduceDIte, Bool.false_eq_true]; exact mleK_zero _
    have hXsum : ∑ u, cubeEq (Rpt α z j) u * mleK (Xf u) (wPos z) =
        ∑ u : U, cubeEq (Rpt α z j) u.val * ev (X u) () := by
      rw [← sum_dite_subtype (fun u ↦ inLT u = true)
        (fun u : U ↦ cubeEq (Rpt α z j) u.val * ev (X u) ())]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hXm]
      by_cases hu : inLT u = true
      · simp only [hu, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte, Bool.false_eq_true, mul_zero]
    have hm : ∀ u, mleK (A₂ u + Xf u) (wPos z) = mleK (A₂ u) (wPos z) + mleK (Xf u) (wPos z) :=
      fun u ↦ mleK_add _ _ _
    calc _ = ∑ u, cubeEq (Rpt α z j) u * φ0 u +
          eKap (z ⟨d, by omega⟩) (z hC) * ∑ u, cubeEq (Rpt α z j) u * mleK (Xf u) (wPos z) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [hm u]; simp only [φ0]; ring
      _ = 0 := by
          rw [hXsum, hτ]
          simp only [τ]
          rw [mul_div_assoc', mul_div_cancel_left₀ _ hne]
          ring

/-! ## The cancelling cells -/

/-- The rows' data-or-free parts, weighed by `eq(α, ·)`, vanish when the slots do. -/
theorem sum_rowDS (D S : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K)
    (hDS : ∀ x'' f₀ f₁, ∑ u, cubeEq α u * algebraMap K E (dsPart D S u x'' f₀ f₁) = 0) (y : K) :
    ∑ u, algebraMap K E (rowDS D S u y) * cubeEq α u = 0 := by
  have h : ∀ u, algebraMap K E (rowDS D S u y) * cubeEq α u =
      ∑ f₀ : Bool, ∑ f₁ : Bool, ∑ x'', algebraMap K E ((if f₀ then normVanishingAt d y else 1) *
        (if f₁ then normVanishingAt (d + 1) y else 1) * prodW (fun b ↦ hatW d b y) 1 x'') *
          (cubeEq α u * algebraMap K E (dsPart D S u x'' f₀ f₁)) := fun u ↦ by
    simp only [rowDS, laneEval, LeanPcs.ZkAlg.novel, map_sum, Finset.sum_mul, Finset.mul_sum,
      map_mul]
    refine Finset.sum_congr rfl fun f₀ _ ↦ Finset.sum_congr rfl fun f₁ _ ↦
      Finset.sum_congr rfl fun x _ ↦ by ring
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x'' _ ↦ ?_
  rw [← Finset.mul_sum, hDS, mul_zero]

/-- **`T`'s cancelling cells** (Lemma 6′): under the conditions `TConds` at the points of the rows
at `Q`, for data `D` in the groups below `25`, there are free words `S` and `κ`-masks `A` on the
lanes `T`'s pruned layout masks such that the view of every table with the cells
`tCells D S A` whose value at the claim is zero vanishes. -/
theorem exists_cells_cancelling {R : ℕ} (he : d + 1 + 7 ≤ 64) (Q : List ℕ)
    (hN : TConds c₁ c₂ α z (rowPoints (inRange (2 ^ (d + 1 + 1 + R)) Q)) q)
    (D : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K)
    (hD : ∀ v x'' f₀ f₁, ¬ bitsToNat v < 25 → D v x'' f₀ f₁ = 0) :
    ∃ (S : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K)
      (A : (Fin 6 → Bool) → (Fin d → Bool) → K),
      (∀ v x'' f₀ f₁, S v x'' f₀ f₁ ≠ 0 →
        inD v = true ∨ (inS v = true ∧ bitsToNat x'' < 2 ^ hRunBits)) ∧
      (∀ u x, A u x ≠ 0 → inLT u = true ∧ bitsToNat x < 2 ^ runBits) ∧
      ∀ Δ : Vector K (2 ^ (d + 1 + 7)), (∀ x h u, cell Δ x h u = tCells D S A x h u) →
        tableEval Δ (tPointFn c₁ c₂ q) = 0 →
        ViewVanishes (d + 1 + 7) R (List.ofFn (tPointFn c₁ c₂ q)) (List.ofFn z) (List.ofFn α) Q Δ := by
  classical
  obtain ⟨S, hS, hDS, hLP⟩ := stage1T hN D
  have hds0 : ∀ u, inLT u = false → ∀ x'' f₀ f₁, dsPart D S u x'' f₀ f₁ = 0 := by
    intro u hu x'' f₀ f₁
    cases h0 : u 0
    · have hg : ¬ bitsToNat (Fin.tail u) < 25 := by
        intro hg; simp [inLT, h0, hg] at hu
      simp only [dsPart, h0, ↓reduceIte]
      exact hD _ x'' f₀ f₁ hg
    · have hG : inG (Fin.tail u) = false := by simpa [inLT, h0] using hu
      simp only [dsPart, h0, Bool.true_eq_false, ↓reduceIte]
      by_contra hne
      rcases hS _ x'' f₀ f₁ hne with h1 | ⟨h1, _⟩
      · have : gD (bitsToNat (Fin.tail u)) = true := h1
        simp [inG, gG, this] at hG
      · have : gS (bitsToNat (Fin.tail u)) = true := h1
        simp [inG, gG, this] at hG
  let T : (Fin 6 → Bool) → K → K := fun u y ↦ -(rowDS D S u y * (cTwo d y)⁻¹)
  have hT0 : ∀ u, inLT u = false → ∀ y, T u y = 0 := fun u hu y ↦ by
    have : rowDS D S u y = 0 := by
      simp only [rowDS, hds0 u hu]
      simp [laneEval, LeanPcs.ZkAlg.novel]
    simp [T, this]
  have hT : ∀ y ∈ rowPoints (inRange (2 ^ (d + 1 + 1 + R)) Q),
      ∑ u, algebraMap K E (T u y) * cubeEq α u = 0 := fun y _ ↦ by
    have h := sum_rowDS D S hDS y
    calc ∑ u, algebraMap K E (T u y) * cubeEq α u
        = -(algebraMap K E (cTwo d y)⁻¹ * ∑ u, algebraMap K E (rowDS D S u y) * cubeEq α u) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by simp only [T, map_neg, map_mul]; ring
      _ = 0 := by rw [h, mul_zero, neg_zero]
  obtain ⟨A₂, hA₂s, hA₂row, hA₂F⟩ := stage2T hN T hT0 hT
  obtain ⟨A, hAs, hAF, hArow, hAz⟩ := stage3T hN (fun u ↦ dsAt D S u z) A₂ hA₂F
  refine ⟨S, A, hS, fun u x h ↦ ?_, fun Δ hcell hP ↦ ?_⟩
  · by_cases h2 : A u x = A₂ u x
    · exact hA₂s u x (h2 ▸ h)
    · exact hAs u x h2
  · refine viewVanishes_tCells D S A he hN.kc α z Q Δ hcell hP hDS hAF (fun u y hy ↦ ?_) hLP hAz
      hN.lineP0 hN.lineP hN.lineZ
    rw [hArow u y hy, hA₂row u y hy]
    have hc := hN.c2ne y hy
    simp only [T]
    field_simp
    ring

/-! ## Moving a row that is not opened -/

/-- **The words of a row that `T`'s masks move**: words `31, 33, …, 63` of the row, those of the
lanes `a = 0` of the groups `16, 15, …, 0` (a row holds the lanes in reverse order). -/
def tBlock (row : List K) : List K := (List.range 17).map fun k ↦ row.getD (31 + 2 * k) 0

/-- **`T`'s cells moving a row that is not opened**: under the conditions `TConds` at the points
of the rows at `Q` and at a position `π` that is not in `Q`, for every `τ` there are `κ`-masks
such that the view of every table of no data with these cells vanishes and the words `tBlock` of
its row at `π` are `τ`. -/
theorem exists_cells_moving_row {R : ℕ} (he : d + 1 + 7 ≤ 64) (hR : d + 1 + 1 + R ≤ 64)
    (Q : List ℕ) (π : ℕ) (hπ : π < 2 ^ (d + 1 + 1 + R))
    (hQπ : ∀ q ∈ Q, q < 2 ^ (d + 1 + 1 + R) ∧ q ≠ π)
    (hN : TConds c₁ c₂ α z (rowPoints (π :: Q)) q) (τ : Fin 17 → K) :
    ∃ A : (Fin 6 → Bool) → (Fin d → Bool) → K,
      (∀ u x, A u x ≠ 0 → inLT u = true ∧ bitsToNat x < 2 ^ runBits) ∧
      ∀ Δ : Vector K (2 ^ (d + 1 + 7)),
        (∀ x h u, cell Δ x h u = tCells (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) A x h u) →
        ViewVanishes (d + 1 + 7) R (List.ofFn (tPointFn c₁ c₂ q)) (List.ofFn z) (List.ofFn α) Q Δ ∧
          tBlock (LeanVM.Prover.stackWordFast (d + 1 + 7) R Δ.toArray π) = List.ofFn τ := by
  classical
  set D0 : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K := fun _ _ _ _ ↦ 0 with hD0
  have h64 : (2 : ℕ) ^ (d + 1 + 1 + R) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hR
  have hyπ : ∀ q ∈ Q, K.ofBits q ≠ K.ofBits π := fun q hq h ↦
    (hQπ q hq).2 (K.ofBits_injOn (lt_of_lt_of_le (hQπ q hq).1 h64) (lt_of_lt_of_le hπ h64) h)
  have hmemQ : ∀ y ∈ rowPoints (inRange (2 ^ (d + 1 + 1 + R)) Q), y ∈ rowPoints (π :: Q) :=
    fun y ⟨q, hq, hy⟩ ↦ ⟨q, List.mem_cons_of_mem _ (List.mem_filter.1 hq).1, hy⟩
  have hmemπ : K.ofBits π ∈ rowPoints (π :: Q) := ⟨π, List.mem_cons_self, rfl⟩
  have hneQ : ∀ y ∈ rowPoints (inRange (2 ^ (d + 1 + 1 + R)) Q), y ≠ K.ofBits π :=
    fun y ⟨q, hq, hy⟩ ↦ hy ▸ hyπ q (List.mem_filter.1 hq).1
  have hu64 : ∀ u : Fin 6 → Bool, bitsToNat u < 64 := fun u ↦ by simpa using bitsToNat_lt u
  have hc := hN.c2ne _ hmemπ
  let tv : (Fin 6 → Bool) → K := fun u ↦
    if h : u 0 = false ∧ bitsToNat u ≤ 32 then
      τ ⟨(32 - bitsToNat u) / 2, by omega⟩ * (cTwo d (K.ofBits π))⁻¹
    else 0
  obtain ⟨lam, hlam0, hlam⟩ := spanLT hN (-(∑ u, algebraMap K E (tv u) * cubeEq α u))
  let T : (Fin 6 → Bool) → K → K := fun u y ↦ if y = K.ofBits π then tv u + lam u else 0
  have hT0 : ∀ u, inLT u = false → ∀ y, T u y = 0 := fun u hu y ↦ by
    have htv : tv u = 0 := by
      by_cases h : u 0 = false ∧ bitsToNat u ≤ 32
      · exfalso
        have hb := bitsToNat_eq_cons u
        have : bitsToNat (Fin.tail u) < 25 := by rw [h.1] at hb; simp at hb; omega
        simp [inLT, h.1, this] at hu
      · simp [tv, h]
    have hl : lam u = 0 := hlam0 u fun h ↦ by
      have := inLT_of_inD h.1 h.2
      rw [hu] at this; exact absurd this (by decide)
    simp [T, htv, hl]
  have hT : ∀ y ∈ rowPoints (π :: Q), ∑ u, algebraMap K E (T u y) * cubeEq α u = 0 :=
    fun y _ ↦ by
      by_cases hy : y = K.ofBits π
      · simp only [T, hy, ↓reduceIte, map_add, add_mul, Finset.sum_add_distrib, hlam,
          add_neg_cancel]
      · simp [T, hy]
  obtain ⟨A₂, hA₂s, hA₂row, hA₂F⟩ := stage2T hN T hT0 hT
  obtain ⟨A, hAs, hAF, hArow, hAz⟩ := stage3T hN (fun _ ↦ 0) A₂ hA₂F
  have hds : ∀ u, dsPart D0 D0 u = fun _ _ _ ↦ 0 := fun u ↦ by
    unfold dsPart; split_ifs <;> rfl
  have hdsAt : ∀ u w, dsAt D0 D0 u w = 0 := fun u w ↦ by
    simp only [dsAt, hds]
    simp [mleK_zero]
  have hrow0 : ∀ u y, rowDS D0 D0 u y = 0 := fun u y ↦ by
    simp only [rowDS, hds]
    simp [laneEval, LeanPcs.ZkAlg.novel]
  refine ⟨A, fun u x h ↦ ?_, fun Δ hcell ↦ ⟨?_, ?_⟩⟩
  · by_cases h2 : A u x = A₂ u x
    · exact hA₂s u x (h2 ▸ h)
    · exact hAs u x h2
  · refine viewVanishes_tCells D0 D0 A he hN.kc α z Q Δ hcell ?_ (fun _ _ _ ↦ ?_) hAF
      (fun u y hy ↦ ?_) (fun j _ _ ↦ ?_) (fun j hj ↦ ?_) hN.lineP0 hN.lineP hN.lineZ
    · rw [tableEval_tCells D0 D0 A Δ hcell, tPointFn_d, tPointFn_hC, hN.kc]
      simp [hdsAt]
    · simp [hds]
    · rw [hrow0, zero_add, hArow u y (hmemQ y hy), hA₂row u y (hmemQ y hy)]
      simp only [T, hneQ y hy, ↓reduceIte, mul_zero]
    · simp [hdsAt]
    · have := hAz j hj
      simpa [hdsAt] using this
  · rw [stackWordFast_eq_laneAt he]
    unfold tBlock
    refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
    have hk : k < 17 := by simpa using h₂
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse, List.getElem_map,
      List.getElem_range]
    simp only [List.length_map, List.length_range, hπ, ↓reduceIte]
    have hs : 64 - 1 - (31 + 2 * k) = 32 - 2 * k := by omega
    have hnat : bitsToNat (fun b : Fin 6 ↦ (64 - 1 - (31 + 2 * k)).testBit b) = 32 - 2 * k := by
      rw [hs]; exact nat_bits_lt64 _ (by omega)
    have hu0 : (64 - 1 - (31 + 2 * k)).testBit (0 : Fin 6) = false := by
      rw [hs]; simp only [Fin.val_zero, Nat.testBit_zero]; simp; omega
    rw [laneAt_tCells D0 D0 A Δ hcell, hrow0, zero_add, hArow _ _ hmemπ, hA₂row _ _ hmemπ]
    have hl : lam (fun b : Fin 6 ↦ (64 - 1 - (31 + 2 * k)).testBit b) = 0 :=
      hlam0 _ fun h ↦ by simp_all
    simp only [T, ↓reduceIte, hl, add_zero, tv]
    rw [dite_eq_left ⟨hu0, by rw [hnat]; omega⟩]
    have hidx : (⟨(32 - bitsToNat fun b : Fin 6 ↦ (64 - 1 - (31 + 2 * k)).testBit b) / 2,
        by rw [hnat]; omega⟩ : Fin 17) = ⟨k, hk⟩ := Fin.ext (by simp only [hnat]; omega)
    rw [hidx]
    field_simp

end

end Membership.Zk.T

end
