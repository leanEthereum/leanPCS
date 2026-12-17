-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-C; `docs/ZK_PLAIN_WHIR.md` §3: Lemma 3, the bad set's (N1)–(N5),
-- (V5)'s first block).
import MaskHA.Cells

/-!
# Lemma 3 for the `h, a` layout: `Cancels`, `BlockFree`, `MasksInvisible`

`ZK_PLAIN_WHIR.md` §3 on `V5zCore`'s view, for the `h, a` layout of `e + 7` variables (`W`: `e = 19`).

**The conditions** (`NCondsAt α z Y p`, rank conditions on the coins `α`, `z`, the opened leaves' points `Y` and the
data point `p`; WP-E bounds their failure):

* `interp` **(N0)**: lanes of `e` bits interpolate any values on `Y` (deterministic when `|Y| ≤ 2^e`; stage 2);
* `span` **(N1)**: `V ↦ V(α_B)` maps `K^{32}` onto `E` (`α_B` the lane challenges `1 … 5`);
* `claim` **(N2)**: `H ↦ H(p_lo)` maps `K^{2^e}` onto `E`;
* `sepP` **(N3)**: `eq(R'_0..R'_4, ·)` and `eq(φ^t α_B, ·)` (`t < 3`) are `E`-independent;
* `odd` **(N4)**: `G ↦ (G(z_{k,lo}))_k` maps `G_Y` onto `E^m`;
* `sepZ` **(N5)**: for each `k`, `eq(R^{z_k}_0..R^{z_k}_5, ·)` and `eq(φ^t α, ·)` are `E`-independent;
* `zh`: `z_k^h ≠ 1`; `lineP`, `lineZ`: each lane challenge differs from the claim points' lane coordinate.

**The construction** (Lemma 3's stages): stage 1 (`stage1`) the `h = 1, a = 1` cells `S` (`f₁`'s data half and the
claim point's lines, by (N1)–(N3)); stage 2 (`exists_lanes`) the `h = 0` cells meeting the rows and `f₁`'s other half
(by (N0), (N1)); stage 3 (`stage3`) a correction `ν ⊗ G`, `G ∈ G_Y`, for the out-of-domain points' lines (by (N4),
(N5)). `assemble`: with every line, row and `f₁` zero, the view is zero (`PlainView.vanish_of_lines'`).

* `cancels`: **`NConds c p → (haLayout (e + 7)).Cancels c p`**; `wLayout_cancels` for `W`.
* `blockFree`: (V5)'s construction, `δ = 0`, stage 2 on `Q ∪ {π}` setting leaf `π`'s first block (lanes
  `47 … 63`) to any `τ` through the other lanes (`BlockSpan`).
* `masksInvisible`: **`(haLayout (e + 7)).MasksInvisible`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MaskHA

open V5zCore ZkAlg LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Complete

noncomputable section

variable {e : ℕ}

/-! ## Lanes as `(a, v)`, `mleK` as a linear map -/

theorem cons_bijective :
    Function.Bijective (fun q : Bool × (Fin 5 → Bool) ↦ (Fin.cons q.1 q.2 : Fin 6 → Bool)) := by
  refine ⟨fun ⟨a, v⟩ ⟨a', v'⟩ h ↦ ?_, fun u ↦ ⟨(u 0, Fin.tail u), Fin.cons_self_tail u⟩⟩
  simp only at h
  have h0 := congrFun h 0
  simp only [Fin.cons_zero] at h0
  have h1 : v = v' := funext fun b ↦ by simpa using congrFun h b.succ
  rw [h0, h1]

theorem sum_cons {M : Type*} [AddCommMonoid M] (F : (Fin 6 → Bool) → M) :
    ∑ u, F u = ∑ a, ∑ v : Fin 5 → Bool, F (Fin.cons a v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ cons_bijective _ _ fun _ ↦ rfl).symm

/-- The lane challenges `1 … 5` (the coordinates `1 … 5` of a lane point). -/
def αB (α : Fin 6 → E) : Fin 5 → E := fun b ↦ α b.succ

theorem cubeEq_cons (ρ : Fin 6 → E) (a : Bool) (v : Fin 5 → Bool) :
    cubeEq ρ (Fin.cons a v) = eqb (ρ 0) a * cubeEq (αB ρ) v := by
  unfold cubeEq
  rw [Fin.prod_univ_succ]
  simp [eqb, αB]

theorem cubeEq_eq_zero {r : ℕ} (ρ : Fin r → E) (x : Fin r → Bool) (b : Fin r) (hx : x b = true) (hρ : ρ b = 0) :
    cubeEq ρ x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hx, hρ])

theorem sum_bool {M : Type*} [AddCommMonoid M] (F : Bool → M) : ∑ a, F a = F false + F true := by
  rw [Fintype.sum_bool, add_comm]

@[simp] theorem eqb_true (w : E) : eqb w true = w := rfl
@[simp] theorem eqb_false (w : E) : eqb w false = 1 - w := rfl

theorem mleK_eq {r : ℕ} (V : (Fin r → Bool) → K) (p : Fin r → E) :
    mleK V p = ∑ x, algebraMap K E (V x) * cubeEq p x := rfl

theorem mleK_add {r : ℕ} (V W : (Fin r → Bool) → K) (p : Fin r → E) : mleK (V + W) p = mleK V p + mleK W p := by
  rw [mleK_eq, mleK_eq, mleK_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Pi.add_apply, map_add, add_mul]

theorem mleK_zero {r : ℕ} (p : Fin r → E) : mleK (0 : (Fin r → Bool) → K) p = 0 := by
  rw [mleK_eq]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [Pi.zero_apply, map_zero, zero_mul]

/-- `V ↦ V(p)`, `K`-linear. -/
def mleKLin {r : ℕ} (p : Fin r → E) : ((Fin r → Bool) → K) →ₗ[K] E where
  toFun V := mleK V p
  map_add' V W := mleK_add V W p
  map_smul' a V := by
    show mleK (a • V) p = a • mleK V p
    rw [mleK_eq, mleK_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]; ring

theorem laneEval_add (Wh : Fin e → K → K) (g h : (Fin e → Bool) → K) (y : K) :
    laneEval Wh (g + h) y = laneEval Wh g y + laneEval Wh h y := novel_add _ g h

theorem laneEval_zero' (Wh : Fin e → K → K) (y : K) : laneEval Wh (fun _ : Fin e → Bool ↦ (0 : K)) y = 0 := by
  simp [laneEval, ZkAlg.novel]

theorem mleK_zero' {r : ℕ} (p : Fin r → E) : mleK (fun _ : Fin r → Bool ↦ (0 : K)) p = 0 := mleK_zero p

theorem laneEval_zero (Wh : Fin e → K → K) (y : K) : laneEval Wh (0 : (Fin e → Bool) → K) y = 0 := by
  simp [laneEval, ZkAlg.novel]

theorem frob_family {r : ℕ} {J : Type*} (R : J → (Fin r → Bool) → E) (ρ : Fin r → E) :
    Sum.elim R (fun t : Fin 3 ↦ fun u ↦ (frob K E)^[t] (cubeEq ρ u)) =
      Sum.elim R (fun t : Fin 3 ↦ cubeEq (fun b ↦ (frob K E)^[t] (ρ b))) := by
  funext s
  cases s with
  | inl j => rfl
  | inr t => funext u; exact frob_iter_cubeEq (K := K) t ρ u

/-! ## The points -/

/-- The data point's low in-lane coordinates. -/
def pLo (p : Fin (e + 7 - 2) → E) : Fin e → E := fun b ↦ p ⟨b, by omega⟩

/-- The data point's lane coordinates `1 … 5`. -/
def pB (p : Fin (e + 7 - 2) → E) : Fin 5 → E := fun b ↦ p ⟨e + b, by omega⟩

/-- **`R'_i`** (stage 1): the claim point's line point `i + 1` on the lanes `1 … 5`. -/
def R'pt (α : Fin 6 → E) (p : Fin (e + 7 - 2) → E) (i : Fin 5) : Fin 5 → E := fun b ↦
  if b.val < i.val then α b.succ else pB p b

/-- **`R^w_j`**: the lane coordinates of the line point `j` of `w`. -/
def Rpt (α : Fin 6 → E) (w : Fin (e + 7) → E) (j : ℕ) : Fin 6 → E := fun b ↦
  if b.val < j then α b else w (laneC b)

/-- The out-of-domain point's low in-lane coordinates. -/
def zLo (w : Fin (e + 7) → E) : Fin e → E := fun b ↦ w (lo b)

/-- The opened leaves' points `y_π`. -/
def Qset {m nq : ℕ} (c : OpenCoins (e + 7) m nq) : Set K := Set.range fun j ↦ K.ofBits (c.Q j)

theorem haPoint_lo (p : Fin (e + 7 - 2) → E) (b : Fin e) : haPoint (e + 7) p (lo b) = pLo p b := by
  have h1 : (lo b : Fin (e + 7)).val < e + 7 - 7 := by simp only [lo, Fin.val_mk]; omega
  simp only [haPoint, h1, ↓reduceDIte]
  rfl

theorem haPoint_hC (p : Fin (e + 7 - 2) → E) : haPoint (e + 7) p hC = 1 := by
  have h1 : ¬ ((hC : Fin (e + 7)).val < e + 7 - 7) := by simp only [hC, Fin.val_mk]; omega
  have h2 : (hC : Fin (e + 7)).val = e + 7 - 7 := by simp only [hC, Fin.val_mk]; omega
  simp only [haPoint, h1, ↓reduceDIte]
  simp only [h2, eq_self_iff_true, ↓reduceIte]

theorem haPoint_lane0 (p : Fin (e + 7 - 2) → E) : haPoint (e + 7) p (laneC 0) = 0 := by
  have h1 : ¬ ((laneC 0 : Fin (e + 7)).val < e + 7 - 7) := by simp only [laneC, Fin.val_mk, Fin.val_zero]; omega
  have h2 : ¬ ((laneC 0 : Fin (e + 7)).val = e + 7 - 7) := by simp only [laneC, Fin.val_mk, Fin.val_zero]; omega
  have h3 : (laneC 0 : Fin (e + 7)).val = e + 7 - 6 := by simp only [laneC, Fin.val_mk, Fin.val_zero]; omega
  simp only [haPoint, h1, h2, ↓reduceDIte, ↓reduceIte]
  simp only [h3, eq_self_iff_true, ↓reduceIte]

theorem haPoint_laneS (p : Fin (e + 7 - 2) → E) (b : Fin 5) : haPoint (e + 7) p (laneC b.succ) = pB p b := by
  have h1 : ¬ ((laneC b.succ : Fin (e + 7)).val < e + 7 - 7) := by
    simp only [laneC, Fin.val_mk, Fin.val_succ]; omega
  have h2 : ¬ ((laneC b.succ : Fin (e + 7)).val = e + 7 - 7) := by
    simp only [laneC, Fin.val_mk, Fin.val_succ]; omega
  have h3 : ¬ ((laneC b.succ : Fin (e + 7)).val = e + 7 - 6) := by
    simp only [laneC, Fin.val_mk, Fin.val_succ]; omega
  have h4 : (laneC b.succ : Fin (e + 7)).val - 2 < e + 7 - 2 := by
    simp only [laneC, Fin.val_mk, Fin.val_succ]; omega
  simp only [haPoint, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, pB]
  congr 1
  apply Fin.ext
  simp only [laneC, Fin.val_mk, Fin.val_succ]
  omega

/-! ## The conditions -/

/-- **(N0)–(N5)** at the lane challenges `α`, the out-of-domain points `z`, the leaves' points `Y` and the data
point `p` (`ZK_PLAIN_WHIR.md` §3, "The bad set", as rank conditions). -/
structure NCondsAt {m : ℕ} (α : Fin 6 → E) (z : Fin m → Fin (e + 7) → E) (Y : Set K)
    (p : Fin (e + 7 - 2) → E) : Prop where
  /-- (N0) the `h = 0` halves interpolate on `Y`. -/
  interp : ∀ t : K → K, ∃ A : (Fin e → Bool) → K, ∀ y ∈ Y, laneEval (Wlo e) A y = t y
  /-- (N1) the lane weights `eq(α_B, ·)` span `E` over `K`. -/
  span : Function.Surjective (fun V : (Fin 5 → Bool) → K ↦ mleK V (αB α))
  /-- (N2) the claim's in-lane point. -/
  claim : Function.Surjective (fun H : (Fin e → Bool) → K ↦ mleK H (pLo p))
  /-- (N3) the claim point's lines against `α_B`'s conjugates. -/
  sepP : LinearIndependent E (Sum.elim (fun i : Fin 5 ↦ cubeEq (R'pt α p i))
    (fun t : Fin 3 ↦ cubeEq (fun b ↦ (frob K E)^[t] (αB α b))))
  /-- (N4) `G_Y` reaches every value at the out-of-domain points' low coordinates. -/
  odd : ∀ v : Fin m → E, ∃ G ∈ GQ (Wlo e) Y, ∀ k, mleK G (zLo (z k)) = v k
  /-- (N5) each out-of-domain point's lines against `α`'s conjugates. -/
  sepZ : ∀ k, LinearIndependent E (Sum.elim (fun j : Fin 6 ↦ cubeEq (Rpt α (z k) j))
    (fun t : Fin 3 ↦ cubeEq (fun b ↦ (frob K E)^[t] (α b))))
  /-- `z_k^h ≠ 1`. -/
  zh : ∀ k, z k hC ≠ 1
  /-- The lines of the claim point have two points. -/
  lineP : ∀ b, α b ≠ haPoint (e + 7) p (laneC b)
  /-- The lines of the out-of-domain points have two points. -/
  lineZ : ∀ k b, α b ≠ z k (laneC b)

/-- **The conditions at the coins** `c` and the data point `p`. -/
def NConds {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (p : Fin (e + 7 - 2) → E) : Prop :=
  NCondsAt c.α c.z (Qset c) p

/-- **(V5)'s extra condition**: the weights of the lanes `0 … 46` (outside leaf words `0 … 16`) span `E`. -/
def BlockSpan (α : Fin 6 → E) : Prop :=
  ∀ x : E, ∃ lam : (Fin 6 → Bool) → K, (∀ u, 47 ≤ nat u → lam u = 0) ∧
    ∑ u, algebraMap K E (lam u) * cubeEq α u = x

/-! ## The line points by cells -/

theorem linePoint_lo {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (w : Fin (e + 7) → E) (j : ℕ) (b : Fin e) :
    PlainView.linePoint c w j (lo b) = w (lo b) := by
  unfold PlainView.linePoint lo
  split_ifs with h
  · exfalso; simp only [Fin.val_mk] at h; omega
  · rfl

theorem linePoint_hC {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (w : Fin (e + 7) → E) (j : ℕ) :
    PlainView.linePoint c w j hC = w hC := by
  unfold PlainView.linePoint hC
  split_ifs with h
  · exfalso; simp only [Fin.val_mk] at h; omega
  · rfl

theorem linePoint_lane {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (w : Fin (e + 7) → E) (j : ℕ) (b : Fin 6) :
    PlainView.linePoint c w j (laneC b) = Rpt c.α w j b := by
  unfold PlainView.linePoint Rpt
  split_ifs with h h'
  · congr 1; apply Fin.ext; simp only [laneC, Fin.val_mk]; omega
  · exfalso; simp only [laneC, Fin.val_mk] at h; omega
  · exfalso; simp only [laneC, Fin.val_mk] at h; omega
  · rfl

theorem linePoint_zero {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (w : Fin (e + 7) → E) :
    PlainView.linePoint c w 0 = w := by
  funext k
  unfold PlainView.linePoint
  split_ifs with h
  · omega
  · rfl

/-- Lane `u` of a table at the point `w`'s in-lane coordinates: `Σ_h eq(w_h, h) L_{h,u}(w_lo)`. -/
def φ (Δ : Table (e + 7)) (w : Fin (e + 7) → E) (u : Fin 6 → Bool) : E :=
  ∑ hb, eqb (w hC) hb * mleK (fun x ↦ cell Δ x hb u) (zLo w)

theorem eval_linePoint {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (Δ : Table (e + 7)) (w : Fin (e + 7) → E) (j : ℕ) :
    Δ.eval (PlainView.linePoint c w j) = ∑ u, cubeEq (Rpt c.α w j) u * φ Δ w u := by
  rw [eval_cells']
  simp only [linePoint_lo, linePoint_hC, linePoint_lane, φ, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun h _ ↦ by unfold zLo; ring

theorem eval_add (t t' : Table (e + 7)) (w : Fin (e + 7) → E) : (t + t').eval w = t.eval w + t'.eval w := by
  simp only [Table.eval, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, ofK_eq_algebraMap]

/-- **The masks are invisible to the claim** (by cells: `h = 0` has weight `0`, `a = 1` has weight `0`). -/
theorem eval_mOf (r : Fin (haLayout (e + 7)).maskDim → K) (p : Fin (e + 7 - 2) → E) :
    (mOf r).eval (haPoint (e + 7) p) = 0 := by
  rw [eval_cells', sum_bool, haPoint_hC]
  simp only [eqb_false, sub_self, zero_mul, eqb_true, one_mul, zero_add]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : u 0 = false
  · have : (fun x ↦ cell (mOf r) x true u) = 0 := funext fun x ↦ by rw [cell_maskOf]; simp [hu]
    rw [this, mleK_zero, mul_zero]
  · rw [cubeEq_eq_zero _ u 0 (by simpa using hu) (haPoint_lane0 p), zero_mul]

theorem masksInvisible : (haLayout (e + 7)).MasksInvisible := fun r p ↦ eval_mOf r p

/-! ## Assembly: lines, rows and `f₁` zero give a zero view -/

theorem view_eq_zero_of {n m nq : ℕ} (v : View n m nq) (h1 : v.answers = 0) (h2 : v.value = 0)
    (h3 : v.rounds = 0) (h4 : v.rows = 0) (h5 : v.f₁ = 0) : v = 0 := by
  obtain ⟨a, b, c, d, f⟩ := v
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

theorem assemble (he : e + 1 ≤ 64) {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (P : Fin (e + 7) → E)
    (Δ : Table (e + 7))
    (hF : ∀ x hb, ∑ u, cubeEq c.α u * algebraMap K E (cell Δ x hb u) = 0)
    (hRow : ∀ u, ∀ y ∈ Qset c, laneEval (Wlo e) (fun x ↦ cell Δ x false u) y +
      LeanVM.Protocol.Whir.normVanishingAt e y * laneEval (Wlo e) (fun x ↦ cell Δ x true u) y = 0)
    (hL : ∀ w, PlainView.IsClaimPt c P w → ∀ j < 6, ∑ u, cubeEq (Rpt c.α w j) u * φ Δ w u = 0)
    (hα : ∀ w, PlainView.IsClaimPt c P w → ∀ b, c.α b ≠ w (laneC b)) :
    view c P Δ = 0 := by
  have hf : (view c P Δ).f₁ = 0 := by
    simp only [view]
    exact fold₁_eq_zero c Δ hF
  have hR : ∀ w, PlainView.IsClaimPt c P w → ∀ j < 6, Δ.eval (PlainView.linePoint c w j) = 0 :=
    fun w hw j hj ↦ by rw [eval_linePoint]; exact hL w hw j hj
  have hα' : ∀ w, PlainView.IsClaimPt c P w → ∀ b : Fin 6, c.α b ≠ w ⟨e + 7 - 6 + b, by omega⟩ :=
    fun w hw b ↦ by
      have hk : (⟨e + 7 - 6 + b, by omega⟩ : Fin (e + 7)) = laneC b :=
        Fin.ext (by simp only [laneC, Fin.val_mk]; omega)
      rw [hk]; exact hα w hw b
  have h6 : 6 ≤ e + 7 := by omega
  obtain ⟨hr, ha, hv⟩ := PlainView.vanish_of_lines' (n := e + 7) h6 c P Δ hR hf hα'
  refine view_eq_zero_of _ ha hv hr ?_ hf
  funext j i
  simp only [view, Pi.zero_apply]
  rw [leaf_cells he]
  exact hRow _ _ ⟨j, rfl⟩

/-! ## Stage 1: the cells `h = 1, a = 1` -/

/-- The `h = 1` half of lane `u`: the data at `a = 0`, `S` at `a = 1`. -/
def Bt (δ : Fin (haLayout (e + 7)).dataDim → K) (S : (Fin 5 → Bool) → (Fin e → Bool) → K) (u : Fin 6 → Bool) :
    (Fin e → Bool) → K := fun x ↦ if u 0 = false then dcell δ x (Fin.tail u) else S (Fin.tail u) x

theorem Bt_cons_false (δ : Fin (haLayout (e + 7)).dataDim → K) (S) (v : Fin 5 → Bool) :
    Bt δ S (Fin.cons false v) = fun x ↦ dcell δ x v := by
  funext x; simp [Bt]

theorem Bt_cons_true (δ : Fin (haLayout (e + 7)).dataDim → K) (S) (v : Fin 5 → Bool) :
    Bt δ S (Fin.cons true v) = S v := by
  funext x; simp [Bt]

/-- `eq(α, ·)` spans `E` over `K` when `eq(α_B, ·)` does. -/
theorem span6 {α : Fin 6 → E} (hs : Function.Surjective (fun V : (Fin 5 → Bool) → K ↦ mleK V (αB α))) :
    ∀ x : E, ∃ lam : (Fin 6 → Bool) → K, ∑ u, algebraMap K E (lam u) * cubeEq α u = x := by
  intro x
  obtain ⟨V, hV⟩ := hs x
  refine ⟨fun u ↦ V (Fin.tail u), ?_⟩
  rw [sum_cons, sum_bool]
  simp only [cubeEq_cons, Fin.tail_cons, eqb_false, eqb_true]
  have : ∀ a : E, ∑ v : Fin 5 → Bool, algebraMap K E (V v) * (a * cubeEq (αB α) v) =
      a * mleK V (αB α) := fun a ↦ by
    rw [mleK_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hV' : mleK V (αB α) = x := hV
  rw [this, this, hV', ← add_mul, sub_add_cancel, one_mul]

theorem stage1 {m : ℕ} {α : Fin 6 → E} {z : Fin m → Fin (e + 7) → E} {Y : Set K} {p : Fin (e + 7 - 2) → E}
    (hN : NCondsAt α z Y p) (δ : Fin (haLayout (e + 7)).dataDim → K) :
    ∃ S : (Fin 5 → Bool) → (Fin e → Bool) → K,
      (∀ x, ∑ u, cubeEq α u * algebraMap K E (Bt δ S u x) = 0) ∧
      ∀ j, 1 ≤ j → j < 6 → ∑ u, cubeEq (Rpt α (haPoint (e + 7) p) j) u * mleK (Bt δ S u) (pLo p) = 0 := by
  classical
  have hα0 : α 0 ≠ 0 := by have := hN.lineP 0; rwa [haPoint_lane0] at this
  set eB : (Fin 5 → Bool) → E := cubeEq (αB α)
  let D : (Fin e → Bool) → E := fun x ↦ ∑ v, eB v * algebraMap K E (dcell δ x v)
  choose S0 hS0 using fun x ↦ hN.span (-((1 - α 0) * D x) / α 0)
  let dP : (Fin 5 → Bool) → E := fun v ↦ mleK (fun x ↦ dcell δ x v) (pLo p)
  let σ0 : (Fin 5 → Bool) → E := fun v ↦ mleK (fun x ↦ S0 x v) (pLo p)
  let ev : ((Fin e → Bool) → K) →ₗ[K] (Unit → E) := LinearMap.pi fun _ ↦ mleKLin (pLo p)
  have hev : Function.Surjective ev := fun f ↦ by
    obtain ⟨H, hH⟩ := hN.claim (f ())
    exact ⟨H, funext fun _ ↦ hH⟩
  let τ : Unit → Fin 5 → E := fun _ i ↦
    -(∑ v, cubeEq (R'pt α p i) v * ((1 - α 0) * dP v + α 0 * σ0 v)) / α 0
  obtain ⟨X, hXrel, hXτ⟩ := steer_pairing (K := K) (U := Fin 5 → Bool) eB ev hev
    (fun _ i v ↦ cubeEq (R'pt α p i) v)
    (fun _ ↦ by rw [frob_family]; exact hN.sepP) τ
  let S : (Fin 5 → Bool) → (Fin e → Bool) → K := fun v x ↦ S0 x v + X v x
  refine ⟨S, fun x ↦ ?_, fun j hj1 hj6 ↦ ?_⟩
  · rw [sum_cons, sum_bool]
    simp only [cubeEq_cons, Bt_cons_false, Bt_cons_true, eqb_false, eqb_true]
    have h1 : ∑ v, (1 - α 0) * eB v * algebraMap K E (dcell δ x v) = (1 - α 0) * D x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    have hX0 : ∑ v, algebraMap K E (X v x) * eB v = 0 := hXrel (LinearMap.proj x)
    have hS : ∑ v, algebraMap K E (S0 x v) * eB v = -((1 - α 0) * D x) / α 0 := hS0 x
    have h2 : ∑ v, α 0 * eB v * algebraMap K E (S v x) = -((1 - α 0) * D x) := by
      calc ∑ v, α 0 * eB v * algebraMap K E (S v x)
          = ∑ v, (α 0 * (algebraMap K E (S0 x v) * eB v) + α 0 * (algebraMap K E (X v x) * eB v)) :=
            Finset.sum_congr rfl fun v _ ↦ by simp only [S, map_add]; ring
        _ = α 0 * ∑ v, algebraMap K E (S0 x v) * eB v + α 0 * ∑ v, algebraMap K E (X v x) * eB v := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = -((1 - α 0) * D x) := by rw [hS, hX0, mul_zero, add_zero, mul_div_assoc', mul_div_cancel_left₀ _ hα0]
    rw [h1, h2]
    ring
  · rw [sum_cons, sum_bool]
    have hR0 : Rpt α (haPoint (e + 7) p) j 0 = α 0 := by
      have : (0 : Fin 6).val < j := by simp only [Fin.val_zero]; omega
      simp only [Rpt, this, ↓reduceIte]
    have hRS : αB (Rpt α (haPoint (e + 7) p) j) = R'pt α p ⟨j - 1, by omega⟩ := by
      funext b
      simp only [αB, Rpt, R'pt, Fin.val_succ]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · exact haPoint_laneS p b
    simp only [cubeEq_cons, hR0, hRS, Bt_cons_false, Bt_cons_true, eqb_false, eqb_true]
    set R' := R'pt α p ⟨j - 1, by omega⟩ with hR'
    have hτ : ∑ v, cubeEq R' v * ev (X v) () = τ () ⟨j - 1, by omega⟩ := hXτ () ⟨j - 1, by omega⟩
    have hmS : ∀ v, mleK (S v) (pLo p) = σ0 v + ev (X v) () := fun v ↦ by
      show mleK ((fun x ↦ S0 x v) + X v) (pLo p) = _
      rw [mleK_add]; rfl
    simp only [hmS]
    calc _ = ∑ v, cubeEq R' v * ((1 - α 0) * dP v + α 0 * σ0 v) + α 0 * ∑ v, cubeEq R' v * ev (X v) () := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by simp only [dP]; ring
      _ = 0 := by
          rw [hτ]
          simp only [τ]
          rw [mul_div_assoc', mul_div_cancel_left₀ _ hα0]
          ring

/-! ## Stage 3: the out-of-domain points' lines -/

theorem stage3 {m : ℕ} {α : Fin 6 → E} {z : Fin m → Fin (e + 7) → E} {Y : Set K} {p : Fin (e + 7 - 2) → E}
    (hN : NCondsAt α z Y p) (B A₂ : (Fin 6 → Bool) → (Fin e → Bool) → K)
    (hA₂ : ∀ x, ∑ u, cubeEq α u * algebraMap K E (A₂ u x) = 0) :
    ∃ A : (Fin 6 → Bool) → (Fin e → Bool) → K,
      (∀ x, ∑ u, cubeEq α u * algebraMap K E (A u x) = 0) ∧
      (∀ u, ∀ y ∈ Y, laneEval (Wlo e) (A u) y = laneEval (Wlo e) (A₂ u) y) ∧
      ∀ k, ∀ j < 6, ∑ u, cubeEq (Rpt α (z k) j) u *
        (eqb (z k hC) false * mleK (A u) (zLo (z k)) + eqb (z k hC) true * mleK (B u) (zLo (z k))) = 0 := by
  classical
  let G := GQ (Wlo e) Y
  let ev : G →ₗ[K] (Fin m → E) := LinearMap.pi fun k ↦ (mleKLin (zLo (z k))).comp G.subtype
  have hev : Function.Surjective ev := fun v ↦ by
    obtain ⟨g, hg, hgv⟩ := hN.odd v
    exact ⟨⟨g, hg⟩, funext fun k ↦ hgv k⟩
  let φ0 : Fin m → (Fin 6 → Bool) → E := fun k u ↦
    eqb (z k hC) false * mleK (A₂ u) (zLo (z k)) + eqb (z k hC) true * mleK (B u) (zLo (z k))
  let τ : Fin m → Fin 6 → E := fun k j ↦
    -(∑ u, cubeEq (Rpt α (z k) j) u * φ0 k u) / eqb (z k hC) false
  obtain ⟨X, hXrel, hXτ⟩ := steer_pairing (K := K) (U := Fin 6 → Bool) (J := Fin 6) (cubeEq α) ev hev
    (fun k (j : Fin 6) u ↦ cubeEq (Rpt α (z k) j) u) (fun k ↦ by rw [frob_family]; exact hN.sepZ k) τ
  refine ⟨fun u ↦ A₂ u + (X u : (Fin e → Bool) → K), fun x ↦ ?_, fun u y hy ↦ ?_, fun k j hj ↦ ?_⟩
  · have h0 : ∑ u, algebraMap K E ((X u : (Fin e → Bool) → K) x) * cubeEq α u = 0 :=
      hXrel ((LinearMap.proj x).comp G.subtype)
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, hA₂, zero_add]
    exact (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans h0
  · rw [laneEval_add, mem_GQ.1 (X u).2 y hy, add_zero]
  · have hne : eqb (z k hC) false ≠ 0 := by
      simp only [eqb_false]; exact sub_ne_zero.2 (hN.zh k).symm
    have hτ : ∑ u, cubeEq (Rpt α (z k) j) u * ev (X u) k = τ k ⟨j, hj⟩ := hXτ k ⟨j, hj⟩
    have hm : ∀ u, mleK (A₂ u + (X u : (Fin e → Bool) → K)) (zLo (z k)) =
        mleK (A₂ u) (zLo (z k)) + ev (X u) k := fun u ↦ by rw [mleK_add]; rfl
    calc _ = ∑ u, cubeEq (Rpt α (z k) j) u * φ0 k u +
          eqb (z k hC) false * ∑ u, cubeEq (Rpt α (z k) j) u * ev (X u) k := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [hm u]; simp only [φ0]; ring
      _ = 0 := by
          rw [hτ]
          simp only [τ]
          rw [mul_div_assoc', mul_div_cancel_left₀ _ hne]
          ring

/-! ## Lemma 3: `Cancels` -/

/-- The cells of the constructed table: `B` at `h = 1`, `A` at `h = 0`. -/
def cellsOf (B A : (Fin 6 → Bool) → (Fin e → Bool) → K) : (Fin e → Bool) → Bool → (Fin 6 → Bool) → K :=
  fun x h u ↦ if h then B u x else A u x

theorem cell_construct (δ : Fin (haLayout (e + 7)).dataDim → K) (S : (Fin 5 → Bool) → (Fin e → Bool) → K)
    (A : (Fin 6 → Bool) → (Fin e → Bool) → K) (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    cell (dOf δ + mOf (mkMask (cellsOf (Bt δ S) A))) x h u = cellsOf (Bt δ S) A x h u := by
  rw [cell_table_mkMask]
  split_ifs with hc
  · simp [cellsOf, Bt, hc.1, hc.2]
  · rfl

theorem φ_claim (Δ : Table (e + 7)) (p : Fin (e + 7 - 2) → E) (u : Fin 6 → Bool) :
    φ Δ (haPoint (e + 7) p) u = mleK (fun x ↦ cell Δ x true u) (pLo p) := by
  have hz : zLo (haPoint (e + 7) p) = pLo p := funext fun b ↦ haPoint_lo p b
  rw [φ, sum_bool, haPoint_hC, hz]
  simp

theorem φ_cells (Δ : Table (e + 7)) (w : Fin (e + 7) → E) (u : Fin 6 → Bool) :
    φ Δ w u = eqb (w hC) false * mleK (fun x ↦ cell Δ x false u) (zLo w) +
      eqb (w hC) true * mleK (fun x ↦ cell Δ x true u) (zLo w) := by
  rw [φ, sum_bool]

/-- **Lemma 3** (`ZK_PLAIN_WHIR.md` §3) for the `h, a` layout of `e + 7` variables: under (N0)–(N5), every data
difference with a zero claim is cancelled in the plain WHIR view by a mask. -/
theorem cancels (he : e + 1 ≤ 64) {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (p : Fin (e + 7 - 2) → E)
    (hN : NConds c p) : (haLayout (e + 7)).Cancels c p := by
  classical
  intro δ hδ
  obtain ⟨S, hC1, hC4⟩ := stage1 hN δ
  let T : (Fin 6 → Bool) → K → K := fun u y ↦
    -(LeanVM.Protocol.Whir.normVanishingAt e y * laneEval (Wlo e) (Bt δ S u) y)
  have hT : ∀ y ∈ Qset c, ∑ u, algebraMap K E (T u y) * cubeEq c.α u = 0 := fun y _ ↦ by
    have hsum : ∑ u, algebraMap K E (laneEval (Wlo e) (Bt δ S u) y) * cubeEq c.α u = 0 := by
      simp only [laneEval_eq, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have := hC1 x
      calc ∑ u, algebraMap K E (Bt δ S u x) * algebraMap K E (prodW (fun b ↦ Wlo e b y) 1 x) * cubeEq c.α u
          = algebraMap K E (prodW (fun b ↦ Wlo e b y) 1 x) * ∑ u, cubeEq c.α u * algebraMap K E (Bt δ S u x) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
        _ = 0 := by rw [this, mul_zero]
    simp only [T, map_neg, map_mul, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, hsum,
      mul_zero, neg_zero]
  obtain ⟨A₂, hA₂row, hA₂F⟩ := exists_lanes (Wlo e) (Qset c) hN.interp (cubeEq c.α) (span6 hN.span) T hT
  obtain ⟨A, hAF, hArow, hAz⟩ := stage3 hN (Bt δ S) A₂ (fun x ↦
    (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans (hA₂F x))
  refine ⟨mkMask (cellsOf (Bt δ S) A), ?_⟩
  show view c (haPoint (e + 7) p) (dOf δ + mOf (mkMask (cellsOf (Bt δ S) A))) = 0
  have hcell := cell_construct δ S A
  apply assemble he
  · intro x hb
    simp only [hcell]
    cases hb
    · exact hAF x
    · exact hC1 x
  · intro u y hy
    simp only [hcell, cellsOf, Bool.false_eq_true, ↓reduceIte]
    rw [hArow u y hy, hA₂row u y hy]
    simp only [T]; ring
  · rintro w (rfl | ⟨k, rfl⟩) j hj
    · simp only [φ_claim, hcell, cellsOf, ↓reduceIte]
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · have h0 := eval_linePoint c (dOf δ + mOf (mkMask (cellsOf (Bt δ S) A))) (haPoint (e + 7) p) 0
        rw [linePoint_zero, eval_add, eval_mOf, add_zero] at h0
        have hd : (dOf δ).eval (haPoint (e + 7) p) = 0 := hδ
        rw [hd] at h0
        refine Eq.trans ?_ h0.symm
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [φ_claim]
        simp only [hcell, cellsOf, ↓reduceIte]
      · exact hC4 j hj1 hj
    · have := hAz k j hj
      rw [← this]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [φ_cells]
      simp only [hcell, cellsOf, Bool.false_eq_true, ↓reduceIte]
  · rintro w (rfl | ⟨k, rfl⟩) b
    · exact hN.lineP b
    · exact hN.lineZ k b

/-- **Lemma 3 for `W`** (`wLayout = haLayout 26`). -/
theorem wLayout_cancels {m nq : ℕ} (c : OpenCoins wLayout.n m nq) (p : Fin wLayout.dv → E)
    (hN : NConds (e := 19) c p) : wLayout.Cancels c p :=
  cancels (e := 19) (by norm_num) c p hN

/-- **The masks are invisible to `W`'s claims.** -/
theorem wLayout_masksInvisible : wLayout.MasksInvisible := masksInvisible (e := 19)

/-! ## (V5): the first block of an unopened leaf -/

/-- **(V5)'s construction** (`ZK_PLAIN_WHIR.md` §3, "(V5)"): with `δ = 0`, stage 2 on `Y ∪ {y_π}` sets leaf `π`'s
first block (words `0 … 16`, lanes `63 … 47`) to any `τ`, the other lanes absorbing the combination
(`BlockSpan`), and stage 3 keeps it; the view stays zero. -/
theorem blockFree (he : e + 2 ≤ 64) {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (p : Fin (e + 7 - 2) → E) (π : ℕ)
    (hN : NCondsAt c.α c.z (Qset c ∪ {K.ofBits π}) p) (hblk : BlockSpan c.α) (hπ : π < 2 ^ 64)
    (hQ : ∀ j, (c.Q j : ℕ) ≠ π) : (haLayout (e + 7)).BlockFree c p π := by
  classical
  intro τ
  set Y' := Qset c ∪ {K.ofBits π}
  have hyπ : ∀ y ∈ Qset c, y ≠ K.ofBits π := by
    rintro _ ⟨j, rfl⟩ h
    have hlt : (c.Q j : ℕ) < 2 ^ 64 := lt_of_lt_of_le (c.Q j).isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact hQ j (LeanVM.Protocol.Whir.ofBits_injOn hlt hπ h)
  let tv : (Fin 6 → Bool) → K := fun u ↦
    if h : 47 ≤ nat u then τ ⟨63 - nat u, by have := nat_lt u; simp at this; omega⟩ else 0
  obtain ⟨lam, hlam0, hlam⟩ := hblk (-(∑ u, algebraMap K E (tv u) * cubeEq c.α u))
  let T : (Fin 6 → Bool) → K → K := fun u y ↦ if y = K.ofBits π then tv u + lam u else 0
  have hT : ∀ y ∈ Y', ∑ u, algebraMap K E (T u y) * cubeEq c.α u = 0 := fun y _ ↦ by
    by_cases hy : y = K.ofBits π
    · simp only [T, hy, ↓reduceIte, map_add, add_mul, Finset.sum_add_distrib, hlam, add_neg_cancel]
    · simp [T, hy]
  obtain ⟨A₂, hA₂row, hA₂F⟩ := exists_lanes (Wlo e) Y' hN.interp (cubeEq c.α) (span6 hN.span) T hT
  let B : (Fin 6 → Bool) → (Fin e → Bool) → K := fun _ _ ↦ 0
  obtain ⟨A, hAF, hArow, hAz⟩ := stage3 hN B A₂ (fun x ↦
    (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans (hA₂F x))
  have hB : Bt (0 : Fin (haLayout (e + 7)).dataDim → K) (fun _ _ ↦ 0) = B := by
    funext u x; simp [Bt, B, dcell]
  have hcell := cell_construct (0 : Fin (haLayout (e + 7)).dataDim → K) (fun _ _ ↦ 0) A
  rw [hB] at hcell
  have hd0 : dOf (0 : Fin (haLayout (e + 7)).dataDim → K) = 0 := map_zero ((haLayout (e + 7)).dataOf)
  refine ⟨mkMask (cellsOf B A), ?_, ?_⟩
  · show view c (haPoint (e + 7) p) (mOf (mkMask (cellsOf B A))) = 0
    rw [← zero_add (mOf (mkMask (cellsOf B A))), ← hd0]
    apply assemble (by omega)
    · intro x hb
      simp only [hcell]
      cases hb
      · exact hAF x
      · simp [cellsOf, B]
    · intro u y hy
      simp only [hcell, cellsOf, Bool.false_eq_true, ↓reduceIte, B]
      rw [hArow u y (Or.inl hy), hA₂row u y (Or.inl hy)]
      simp [T, hyπ y hy, laneEval_zero']
    · rintro w (rfl | ⟨k, rfl⟩) j hj
      · simp only [φ_claim, hcell, cellsOf, ↓reduceIte, B, mleK_zero', mul_zero, Finset.sum_const_zero]
      · have := hAz k j hj
        rw [← this]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [φ_cells]
        simp only [hcell, cellsOf, Bool.false_eq_true, ↓reduceIte]
    · rintro w (rfl | ⟨k, rfl⟩) b
      · exact hN.lineP b
      · exact hN.lineZ k b
  · funext i
    show leaf (mOf (mkMask (cellsOf B A))) π (Fin.castLE (by omega) i) = τ i
    rw [← zero_add (mOf (mkMask (cellsOf B A))), ← hd0, leaf_cells (by omega)]
    simp only [hcell, cellsOf, Bool.false_eq_true, ↓reduceIte, B, laneEval_zero', mul_zero, add_zero]
    have hy : K.ofBits π ∈ Y' := Or.inr rfl
    rw [hArow _ _ hy, hA₂row _ _ hy]
    have hi : (63 - (Fin.castLE (by omega) i : Fin 64).val) < 64 := by omega
    have hnat : nat (fun b : Fin 6 ↦ (63 - (Fin.castLE (by omega) i : Fin 64).val).testBit b) =
        63 - i.val := by rw [nat_bits_lt64 _ hi]; simp
    have h47 : 47 ≤ nat (fun b : Fin 6 ↦ (63 - (Fin.castLE (by omega) i : Fin 64).val).testBit b) := by
      rw [hnat]; omega
    simp only [T, ↓reduceIte, tv, h47, ↓reduceDIte, hlam0 _ h47, add_zero]
    congr 1
    apply Fin.ext
    simp only [hnat]
    omega

end

end MaskHA
