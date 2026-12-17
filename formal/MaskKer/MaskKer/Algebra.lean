-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-D; `docs/ZK_PLAIN_WHIR.md` §3, Lemma 4, §9.3).
import MaskKer.Basic

/-!
# The linear algebra of Lemma 6, and the grid functionals' calculus

* `exists_dot_eq`: linearly independent rows `v_i ∈ F^U` give every right-hand side: `∃ ℓ, ⟨v_i, ℓ⟩ = e_i`. With the
  rows `eq(R_j, ·)` and the conjugates `φ^t(c)` (`t < 3`) this is how a target on the line points is met by an `ℓ` in
  the annihilator of the conjugates (`ZK_PLAIN_WHIR.md` Lemma 3, stages 1 and 3; (N3), (N5)).
* `exists_combo`: three `K`-independent elements of `E` span it.
* `exists_rel_decomp`: an `ℓ` in the annihilator of `φ^t(w)` is `Σ_i ofK(ν^i) b_i` with `ν^i` `K`-relations of `w`
  (the trace-dual basis `b`, `θ`: `ν^i_u = trK(θ_i ℓ_u)`; Lemma 4 (c) made explicit).
* The grid functionals (`MaskKer.Basic`) are additive; their values on the two kinds of mask grids: `kapGrid A`
  (`κ · A(x, u)`, the lanes' `N_κ` part) and `oddGrid S` (anything in the lanes `a = 1`).
-/

set_option linter.unusedSectionVars false

namespace V5zCore.MaskKer

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir ZkAlg

noncomputable section

/-! ## `ofK` is a ring map -/

@[simp] theorem oK_add (a b : K) : ofK (a + b) = ofK a + ofK b := map_add (algebraMap K E) a b
@[simp] theorem oK_mul (a b : K) : ofK (a * b) = ofK a * ofK b := map_mul (algebraMap K E) a b
@[simp] theorem oK_sub (a b : K) : ofK (a - b) = ofK a - ofK b := map_sub (algebraMap K E) a b
@[simp] theorem oK_neg (a : K) : ofK (-a) = -ofK a := map_neg (algebraMap K E) a
@[simp] theorem oK_zero : ofK (0 : K) = 0 := map_zero (algebraMap K E)
@[simp] theorem oK_one : ofK (1 : K) = 1 := map_one (algebraMap K E)
@[simp] theorem oK_inv (a : K) : ofK a⁻¹ = (ofK a)⁻¹ := map_inv₀ (algebraMap K E) a
@[simp] theorem oK_sum {ι : Type*} (s : Finset ι) (g : ι → K) : ofK (∑ i ∈ s, g i) = ∑ i ∈ s, ofK (g i) :=
  map_sum (algebraMap K E) g s
theorem oK_injective : Function.Injective ofK := (algebraMap K E).injective
@[simp] theorem oK_eq_zero (a : K) : ofK a = 0 ↔ a = 0 := by
  rw [← oK_zero]; exact oK_injective.eq_iff

/-! ## Linear algebra -/

/-- **Independent rows give every right-hand side.** -/
theorem exists_dot_eq {F : Type*} [Field F] {ι U : Type*} [Fintype ι] [Fintype U] [DecidableEq ι]
    [DecidableEq U] (v : ι → U → F) (hv : LinearIndependent F v) (e : ι → F) :
    ∃ ℓ : U → F, ∀ i, ∑ u, v i u * ℓ u = e i := by
  let Φ : (U → F) →ₗ[F] (ι → F) :=
    { toFun := fun ℓ i ↦ ∑ u, v i u * ℓ u
      map_add' := fun a b ↦ by funext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a b ↦ by funext i; simp [Finset.mul_sum, mul_left_comm] }
  suffices hs : Function.Surjective Φ by
    obtain ⟨ℓ, hℓ⟩ := hs e
    exact ⟨ℓ, fun i ↦ congrFun hℓ i⟩
  by_contra hns
  have hlt : LinearMap.range Φ < ⊤ := lt_top_iff_ne_top.2 fun htop ↦ hns (LinearMap.range_eq_top.1 htop)
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  have hrepr : ∀ y : ι → F, f y = ∑ i, f (Pi.single i 1) * y i := fun y ↦ by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Pi.single i (y i) = y i • (Pi.single i (1 : F) : ι → F) by
      rw [← Pi.single_smul]; simp]
    rw [map_smul, smul_eq_mul, mul_comm]
  have hvan : ∀ u, ∑ i, f (Pi.single i 1) * v i u = 0 := fun u ↦ by
    have hmem : f (Φ (Pi.single u 1)) ∈ Submodule.map f (LinearMap.range Φ) := ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [hf] at hmem
    have h0 : f (Φ (Pi.single u 1)) = 0 := hmem
    rw [hrepr] at h0
    convert h0 using 2 with i
    congr 1
    show v i u = ∑ u', v i u' * (Pi.single u (1 : F) : U → F) u'
    rw [Finset.sum_eq_single u (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  have hz := Fintype.linearIndependent_iff.1 hv (fun i ↦ f (Pi.single i 1)) (by
    funext u
    simpa [Finset.sum_apply] using hvan u)
  apply hf0
  refine LinearMap.ext fun y ↦ ?_
  rw [hrepr]
  simp [hz]

/-- **Three `K`-independent elements of `E` span it.** -/
theorem exists_combo (w : Fin 3 → E) (hw : LinearIndependent K w) (e : E) :
    ∃ s : Fin 3 → K, ∑ i, ofK (s i) * w i = e := by
  have hcard : Fintype.card (Fin 3) = Module.finrank K E := by rw [finrank_KE]; rfl
  let B := basisOfLinearIndependentOfCardEqFinrank hw hcard
  refine ⟨B.repr e, ?_⟩
  conv_rhs => rw [← B.sum_repr e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_basisOfLinearIndependentOfCardEqFinrank, Algebra.smul_def]
  rfl

/-- `K`-independent elements are distinct: the index map is injective. -/
theorem eq_of_li {w : Fin 3 → E} (hw : LinearIndependent K w) {i j : Fin 3} (h : w i = w j) : i = j :=
  hw.injective h

/-- **The annihilator of the conjugates, by `K`-relations** (Lemma 4 (c), explicit): with the trace-dual basis
`b`, `θ`, an `ℓ` with `Σ_u ℓ_u φ^t(w_u) = 0` (`t < 3`) is `Σ_i ofK(ν^i_u) b_i`, `ν^i_u = trK(θ_i ℓ_u)` a relation of
`w`. -/
theorem exists_rel_decomp :
    ∃ b θ : Fin 3 → E, ∀ {U : Type} [Fintype U] (w ℓ : U → E),
      (∀ t : Fin 3, ∑ u, ℓ u * (frob K E)^[t] (w u) = 0) →
        (∀ i, ∑ u, ofK (trK (K := K) (θ i * ℓ u)) * w u = 0) ∧
        ∀ u, ℓ u = ∑ i, ofK (trK (K := K) (θ i * ℓ u)) * b i := by
  obtain ⟨b, θ, hb⟩ := exists_trace_dual_basis (K := K) (E := E)
  refine ⟨b, θ, fun w ℓ hℓ ↦ ⟨fun i ↦ ?_, fun u ↦ hb (ℓ u)⟩⟩
  have := trK_mem_rel (K := K) (w := w) (ℓ := ℓ) (mem_annih.2 hℓ) (θ i)
  rw [mem_rel] at this
  exact this

/-! ## Lanes -/

/-- A lane's weight with its first bit split off. -/
theorem cubeEq_cons {m : ℕ} (p : Fin (m + 1) → E) (a : Bool) (g : Fin m → Bool) :
    cubeEq p (Fin.cons a g) = (if a then p 0 else 1 - p 0) * cubeEq (fun b ↦ p b.succ) g := by
  unfold cubeEq
  rw [Fin.prod_univ_succ]
  simp

/-- A sum over lanes, split by the first bit. -/
theorem sum_lane {M : Type*} [AddCommMonoid M] (F : Lane → M) :
    ∑ u, F u = ∑ g : Fin 5 → Bool, F (Fin.cons true g) + ∑ g : Fin 5 → Bool, F (Fin.cons false g) := by
  rw [← (Fin.consEquiv fun _ : Fin 6 ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- The weight of a lane `a = 1` at lane coordinates with first coordinate `0`. -/
theorem cubeEq_odd_zero {L : Fin 6 → E} (hL : L 0 = 0) {u : Lane} (hu : u 0 = true) : cubeEq L u = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hu, hL])

/-! ## The functionals are additive -/

theorem f1_add (α : Fin 6 → E) (G G' : Grid) (x : Pos) (f : Slot) :
    f1 α (G + G') x f = f1 α G x f + f1 α G' x f := by
  simp [f1, mul_add, Finset.sum_add_distrib]

theorem rowv_add (G G' : Grid) (y : K) (u : Lane) : rowv (G + G') y u = rowv G y u + rowv G' y u := by
  simp [rowv, add_mul, Finset.sum_add_distrib]

theorem phi_add (G G' : Grid) (wx : Fin 20 → E) (wf : Fin 2 → E) (u : Lane) :
    phi (G + G') wx wf u = phi G wx wf u + phi G' wx wf u := by
  simp [phi, mul_add, Finset.sum_add_distrib]

theorem lineV_add (G G' : Grid) (wx : Fin 20 → E) (wf : Fin 2 → E) (L : Fin 6 → E) :
    lineV (G + G') wx wf L = lineV G wx wf L + lineV G' wx wf L := by
  simp [lineV, phi_add, mul_add, Finset.sum_add_distrib]

/-! ## The `κ` grids: `κ f · A(x, u)` -/

/-- A `κ`-multiple in every lane. -/
def kapGrid (A : Pos → Lane → K) : Grid := fun x f u ↦ κ f * A x u

theorem κ_slot0 : κ slot0 = 1 := by simp [κ, slot0]

theorem f1_kapGrid (α : Fin 6 → E) (A : Pos → Lane → K) (x : Pos) (f : Slot) :
    f1 α (kapGrid A) x f = ofK (κ f) * ∑ u, cubeEq α u * ofK (A x u) := by
  simp only [f1, kapGrid, oK_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

theorem rowv_kapGrid (A : Pos → Lane → K) (y : K) (u : Lane) :
    rowv (kapGrid A) y u = c2 y * laneVal (fun x ↦ A x u) y := by
  simp only [rowv, kapGrid, c2, laneVal, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

theorem phi_kapGrid (A : Pos → Lane → K) (wx : Fin 20 → E) (wf : Fin 2 → E) (u : Lane) :
    phi (kapGrid A) wx wf u = eκ wf * ∑ x, cubeEq wx x * ofK (A x u) := by
  simp only [phi, kapGrid, eκ, oK_mul, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

theorem lineV_kapGrid (A : Pos → Lane → K) (wx : Fin 20 → E) (wf : Fin 2 → E) (L : Fin 6 → E) :
    lineV (kapGrid A) wx wf L = eκ wf * ∑ u, cubeEq L u * ∑ x, cubeEq wx x * ofK (A x u) := by
  simp only [lineV, phi_kapGrid, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- **`κ` is invisible** to a point whose slot coordinates read it as zero (C1). -/
theorem lineV_kapGrid_eq_zero {wf : Fin 2 → E} (h : eκ wf = 0) (A : Pos → Lane → K) (wx : Fin 20 → E)
    (L : Fin 6 → E) : lineV (kapGrid A) wx wf L = 0 := by
  rw [lineV_kapGrid, h, zero_mul]

theorem kapGrid_add (A A' : Pos → Lane → K) : kapGrid (A + A') = kapGrid A + kapGrid A' := by
  funext x f u; simp [kapGrid, mul_add]

theorem InM_kapGrid {A : Pos → Lane → K} (h : ∀ x u, groupHigh u → posHigh x → A x u = 0) :
    InM (kapGrid A) := by
  refine ⟨fun x f u _ ↦ by simp [kapGrid, κ_slot0], fun x f u hu hx ↦ by simp [kapGrid, h x u hu hx]⟩

/-! ## The odd grids: anything in the lanes `a = 1` -/

/-- A grid on the lanes `a = 1`, by the group `g` (`u = cons true g`). -/
def oddGrid (S : Pos → Slot → (Fin 5 → Bool) → K) : Grid := fun x f u ↦
  if u 0 = true then S x f (fun b ↦ u b.succ) else 0

theorem f1_oddGrid (α : Fin 6 → E) (S : Pos → Slot → (Fin 5 → Bool) → K) (x : Pos) (f : Slot) :
    f1 α (oddGrid S) x f = ∑ g : Fin 5 → Bool, cubeEq α (Fin.cons true g) * ofK (S x f g) := by
  rw [f1, sum_lane]
  simp [oddGrid]

/-- The lanes `a = 1` are invisible at lane coordinates with first coordinate `0`. -/
theorem lineV_oddGrid_eq_zero (S : Pos → Slot → (Fin 5 → Bool) → K) (wx : Fin 20 → E) (wf : Fin 2 → E)
    {L : Fin 6 → E} (hL : L 0 = 0) : lineV (oddGrid S) wx wf L = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : u 0 = true
  · rw [cubeEq_odd_zero hL hu, zero_mul]
  · have : phi (oddGrid S) wx wf u = 0 := by simp [phi, oddGrid, hu]
    rw [this, mul_zero]

theorem lineV_oddGrid (S : Pos → Slot → (Fin 5 → Bool) → K) (wx : Fin 20 → E) (wf : Fin 2 → E)
    (L : Fin 6 → E) :
    lineV (oddGrid S) wx wf L = ∑ g : Fin 5 → Bool, cubeEq L (Fin.cons true g) *
      ∑ f, cubeEq wf f * ∑ x, cubeEq wx x * ofK (S x f g) := by
  rw [lineV, sum_lane]
  simp [phi, oddGrid]

theorem oddGrid_add (S S' : Pos → Slot → (Fin 5 → Bool) → K) : oddGrid (S + S') = oddGrid S + oddGrid S' := by
  funext x f u; by_cases h : u 0 = true <;> simp [oddGrid, h]

theorem InM_oddGrid {S : Pos → Slot → (Fin 5 → Bool) → K}
    (h : ∀ x f g, groupHigh (Fin.cons true g) → posHigh x → S x f g = 0) : InM (oddGrid S) := by
  refine ⟨fun x f u hu ↦ by simp [oddGrid, hu], fun x f u hu hx ↦ ?_⟩
  by_cases h0 : u 0 = true
  · simp only [oddGrid, h0, ite_true]
    refine h x f _ ?_ hx
    have : (Fin.cons true (fun b : Fin 5 ↦ u b.succ) : Lane) = u := by
      funext b; refine Fin.cases ?_ (fun i ↦ ?_) b <;> simp [h0]
    rw [this]; exact hu
  · simp [oddGrid, h0]

theorem InM_add {G G' : Grid} (h : InM G) (h' : InM G') : InM (G + G') := by
  refine ⟨fun x f u hu ↦ ?_, fun x f u hu hx ↦ ?_⟩
  · simp only [Pi.add_apply]; rw [h.1 x f u hu, h'.1 x f u hu]; ring
  · simp only [Pi.add_apply]; rw [h.2 x f u hu hx, h'.2 x f u hu hx, add_zero]

/-! ## The rows and `f₁` -/

/-- **`Σ_u c_u · row_u(y)` is `f₁` read at `y`**: the rows' `c`-combination is a combination of `f₁`'s entries. -/
theorem sum_rowv (α : Fin 6 → E) (G : Grid) (y : K) :
    ∑ u, cubeEq α u * ofK (rowv G y u) =
      ∑ f, ∑ x, ofK (prodW (Wx y) 1 x * prodW (Wf y) 1 f) * f1 α G x f := by
  simp only [rowv, f1, oK_sum, oK_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  ring

end

end V5zCore.MaskKer
