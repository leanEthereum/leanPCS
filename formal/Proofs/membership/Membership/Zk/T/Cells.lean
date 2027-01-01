module

public import Membership.Zk.W.Deployed

/-!
# `T`'s kernel layout, by cells

`T` (`Spec.Membership.tTable`, `docs/membership.md` §6.4, §6) is a table of
`d + 8` variables: `d` in-lane bits `x''`, two slot bits `f = (f₀, f₁)`, six lane bits `u = (a, g)`.
In leanPCS's cells (`LeanPcs.Zk.cell`, `e = d + 1`) a cell's position is `x = (x'', f₀)` and its half
is `f₁`. Its words are, at the cell `(x'', f, u)`:

* on a lane `a = 0`: the data `D g x'' f`, plus `κ_f · A u x''`, `κ = (1, 0, 1, 1)` (`kap`);
* on a lane `a = 1`: free words `S g x'' f`, plus `κ_f · A u x''`.

`tCells D S A`. Read at a point `w`, the `κ`-part is weighed by `eκ (w_d, w_{d+1})` (`eKap`), zero at
the claim's slot constants (`Kernel.lean`); its rows by `c2 y = Σ_f κ_f X_f(y)` (`cTwo`).

* `mleK_split`, `tableEval_tCells`: the table at a point by lanes, the data-and-free part slot by
  slot, the `κ`-part through `eKap`.
* `laneAt_tCells`: a row's word, the two parts at the row's point.
* `fold_tCells`: the lanes weighed by `eq(α, ·)`, cell by cell.
-/

@[expose] public section

namespace Membership.Zk.T

open LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier LeanPcs.Protocol.Whir LeanPcs.Field LeanVM.Protocol
  LeanVM.Protocol.Whir
open LeanPcs LeanPcs.Zk LeanPcs.ZkAlg Membership.Zk.W

variable {d : ℕ}

/-! ## Slots -/

/-- `κ = (1, 0, 1, 1)`: the `K`-relation of the claim's slot weights, slot `f₀ + 2 f₁`. -/
def kap (f₀ f₁ : Bool) : K := if f₀ = true ∧ f₁ = false then 0 else 1

/-- `⟨eq((w₀, w₁), ·), κ⟩`: the weight of the `κ`-part of a lane at slot coordinates `(w₀, w₁)`. -/
def eKap (w₀ w₁ : E) : E :=
  ∑ f₀ : Bool, ∑ f₁ : Bool, eqb w₀ f₀ * eqb w₁ f₁ * algebraMap K E (kap f₀ f₁)

/-- `eKap` in closed form: `(1 − w₀) + w₀ w₁`. -/
theorem eKap_eq (w₀ w₁ : E) : eKap w₀ w₁ = (1 - w₀) + w₀ * w₁ := by
  simp only [eKap, sum_bool, eqb_false, eqb_true, kap]
  simp
  ring

/-- **`c2 y = Σ_f κ_f X_f(y)`**, `X(y) = (1, Ŵ_d(y), Ŵ_{d+1}(y), Ŵ_d Ŵ_{d+1}(y))`: the factor of the
`κ`-part in a row at `y`. -/
def cTwo (d : ℕ) (y : K) : K :=
  ∑ f₀ : Bool, ∑ f₁ : Bool,
    (if f₀ then normVanishingAt d y else 1) * (if f₁ then normVanishingAt (d + 1) y else 1) *
      kap f₀ f₁

/-! ## Cells -/

/-- The in-lane position of a cell. -/
def pos (x : Fin (d + 1) → Bool) : Fin d → Bool := fun b ↦ x (Fin.castAdd 1 b)

/-- The low slot bit of a cell. -/
def f0 (x : Fin (d + 1) → Bool) : Bool := x (Fin.natAdd d (0 : Fin 1))

/-- A cell from its in-lane position and low slot bit. -/
theorem append_pos_f0 (x : Fin (d + 1) → Bool) : Fin.append (pos x) (fun _ : Fin 1 ↦ f0 x) = x := by
  funext b
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b
  · simp [pos]
  · simp [f0, Subsingleton.elim i 0]

/-- The part of a lane that is neither `κ`: the data on a lane `a = 0`, the free words on `a = 1`. -/
def dsPart (D S : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K) (u : Fin 6 → Bool) :
    (Fin d → Bool) → Bool → Bool → K :=
  if u 0 = false then D (Fin.tail u) else S (Fin.tail u)

/-- **`T`'s cells**: the data or free part, plus `κ_f` times the `κ`-masks. -/
def tCells (D S : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K)
    (A : (Fin 6 → Bool) → (Fin d → Bool) → K) :
    (Fin (d + 1) → Bool) → Bool → (Fin 6 → Bool) → K :=
  fun x h u ↦ dsPart D S u (pos x) (f0 x) h + kap (f0 x) h * A u (pos x)

/-! ## Reading at a point -/

/-- The in-lane coordinates of a point of `d + 8` variables. -/
def wPos (w : Fin (d + 1 + 7) → E) : Fin d → E := fun b ↦ w ⟨b.val, by omega⟩

/-- The in-lane position of an appended cell. -/
theorem pos_append (x : Fin d → Bool) (y : Fin 1 → Bool) : pos (Fin.append x y) = x := by
  funext b; simp [pos]

/-- The low slot bit of an appended cell. -/
theorem f0_append (x : Fin d → Bool) (y : Fin 1 → Bool) : f0 (Fin.append x y) = y 0 := by
  simp [f0]

/-- The cube of one bit. -/
theorem univ_fin_one : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
  ext y
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases h : y 0
  · left; funext i; rw [Subsingleton.elim i 0, h]
  · right; funext i; rw [Subsingleton.elim i 0, h]

/-- **A cell table at a point, by its low slot bit**: `F(p) = Σ_b eq(p_d, b) F(·, b)(p_{<d})`. -/
theorem mleK_split' (F : (Fin d → Bool) → Bool → K) (p : Fin (d + 1) → E) :
    mleK (fun x ↦ F (pos x) (f0 x)) p =
      ∑ b : Bool, eqb (p (Fin.natAdd d 0)) b * mleK (fun x'' ↦ F x'' b) (fun i ↦ p (Fin.castAdd 1 i)) := by
  have hp : Fin.append (fun i ↦ p (Fin.castAdd 1 i)) (fun _ : Fin 1 ↦ p (Fin.natAdd d 0)) = p := by
    funext b
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b
    · simp
    · simp [Subsingleton.elim i 0]
  have key := mle_append (fun x : Fin (d + 1) → Bool ↦ algebraMap K E (F (pos x) (f0 x)))
    (fun i ↦ p (Fin.castAdd 1 i)) (fun _ : Fin 1 ↦ p (Fin.natAdd d 0))
  rw [hp] at key
  unfold mleK
  have c0 : cubeEq (fun _ : Fin 1 ↦ p (Fin.natAdd d 0)) (fun _ ↦ false) =
      eqb (p (Fin.natAdd d 0)) false := by simp [cubeEq, eqb]
  have c1 : cubeEq (fun _ : Fin 1 ↦ p (Fin.natAdd d 0)) (fun _ ↦ true) =
      eqb (p (Fin.natAdd d 0)) true := by simp [cubeEq, eqb]
  rw [key, univ_fin_one, Finset.sum_pair (by intro h; simpa using congrFun h 0), sum_bool, c0, c1]
  simp only [pos_append, f0_append]

/-- **A cell table at a point's cell coordinates, by its low slot bit.** -/
theorem mleK_split (F : (Fin d → Bool) → Bool → K) (w : Fin (d + 1 + 7) → E) :
    mleK (fun x ↦ F (pos x) (f0 x)) (zLo w) =
      ∑ b : Bool, eqb (w ⟨d, by omega⟩) b * mleK (fun x'' ↦ F x'' b) (wPos w) :=
  mleK_split' F (zLo w)

/-- The `κ`-part of a lane at a point: `eKap` of the slot coordinates times the masks' extension. -/
theorem kap_part (A : (Fin d → Bool) → K) (w : Fin (d + 1 + 7) → E) :
    ∑ h, eqb (w hC) h * mleK (fun x ↦ kap (f0 x) h * A (pos x)) (zLo w) =
      eKap (w ⟨d, by omega⟩) (w hC) * mleK A (wPos w) := by
  have h1 : ∀ h, mleK (fun x ↦ kap (f0 x) h * A (pos x)) (zLo w) =
      ∑ b : Bool, eqb (w ⟨d, by omega⟩) b * (algebraMap K E (kap b h) * mleK A (wPos w)) :=
    fun h ↦ by
      rw [mleK_split (fun x'' b ↦ kap b h * A x'') w]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      rw [mleK_eq, mleK_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_mul]; ring
  simp only [h1, eKap, sum_bool]
  ring

/-! ## The table, its rows and its fold, by cells -/

variable (D S : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K)
  (A : (Fin 6 → Bool) → (Fin d → Bool) → K)

/-- The data-or-free part of lane `u` at a point: slot by slot, weighed by `eq` of the slot
coordinates. -/
def dsAt (u : Fin 6 → Bool) (w : Fin (d + 1 + 7) → E) : E :=
  ∑ f₁ : Bool, eqb (w hC) f₁ * ∑ f₀ : Bool, eqb (w ⟨d, by omega⟩) f₀ *
    mleK (fun x'' ↦ dsPart D S u x'' f₀ f₁) (wPos w)

/-- **`T`'s table at a point, by lanes**: each lane's data-or-free part and its `κ`-part. -/
theorem tableEval_tCells (Δ : Vector K (2 ^ (d + 1 + 7)))
    (hcell : ∀ x h u, cell Δ x h u = tCells D S A x h u) (w : Fin (d + 1 + 7) → E) :
    tableEval Δ w = ∑ u, cubeEq (fun b ↦ w (laneC b)) u *
      (dsAt D S u w + eKap (w ⟨d, by omega⟩) (w hC) * mleK (A u) (wPos w)) := by
  rw [eval_cells']
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hm : ∀ h, mleK (fun x ↦ cell Δ x h u) (fun b ↦ w (lo b)) =
      mleK (fun x ↦ dsPart D S u (pos x) (f0 x) h) (zLo w) +
        mleK (fun x ↦ kap (f0 x) h * A u (pos x)) (zLo w) := fun h ↦ by
    simp only [hcell, tCells]
    exact mleK_add (fun x ↦ dsPart D S u (pos x) (f0 x) h) (fun x ↦ kap (f0 x) h * A u (pos x)) _
  have hd : ∑ h, eqb (w hC) h * mleK (fun x ↦ dsPart D S u (pos x) (f0 x) h) (zLo w) =
      dsAt D S u w := by
    unfold dsAt
    exact Finset.sum_congr rfl fun h _ ↦ by rw [mleK_split (fun x'' b ↦ dsPart D S u x'' b h) w]
  simp only [hm]
  rw [← kap_part (A u) w, ← hd, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by ring

/-- The data-or-free part of lane `u`'s row at `y`: slot by slot, weighed by `X_f(y)`. -/
def rowDS (u : Fin 6 → Bool) (y : K) : K :=
  ∑ f₀ : Bool, ∑ f₁ : Bool,
    (if f₀ then normVanishingAt d y else 1) * (if f₁ then normVanishingAt (d + 1) y else 1) *
      laneEval (hatW d) (fun x'' ↦ dsPart D S u x'' f₀ f₁) y

/-- A lane of `d + 1` bits at a point, by its top bit. -/
theorem laneEval_succ (G : (Fin (d + 1) → Bool) → K) (y : K) :
    laneEval (hatW (d + 1)) G y =
      laneEval (hatW d) (fun x'' ↦ G (Fin.append x'' (fun _ ↦ false))) y +
        normVanishingAt d y * laneEval (hatW d) (fun x'' ↦ G (Fin.append x'' (fun _ ↦ true))) y := by
  have hW : (fun b : Fin (d + 1) ↦ hatW (d + 1) b y) =
      Fin.append (fun b : Fin d ↦ hatW d b y) (fun _ : Fin 1 ↦ normVanishingAt d y) := by
    funext b
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b
    · simp [hatW]
    · simp [hatW, Subsingleton.elim i 0]
  unfold laneEval
  rw [hW, novel_top]

/-- **A row's word of `T`'s table by cells**: the data-or-free part and `c2 y` times the lane's
`κ`-masks. -/
theorem laneAt_tCells (Δ : Vector K (2 ^ (d + 1 + 7)))
    (hcell : ∀ x h u, cell Δ x h u = tCells D S A x h u) (u : Fin 6 → Bool) (y : K) :
    laneAt Δ u y = rowDS D S u y + cTwo d y * laneEval (hatW d) (A u) y := by
  unfold laneAt
  rw [laneEval_succ, laneEval_succ]
  have hc : ∀ x'' b h, cell Δ (Fin.append x'' (fun _ : Fin 1 ↦ b)) h u =
      dsPart D S u x'' b h + kap b h * A u x'' := fun x'' b h ↦ by
    rw [hcell, tCells, pos_append, f0_append]
  simp only [hc]
  have hs : ∀ b h, laneEval (hatW d) (fun x'' ↦ dsPart D S u x'' b h + kap b h * A u x'') y =
      laneEval (hatW d) (fun x'' ↦ dsPart D S u x'' b h) y + kap b h * laneEval (hatW d) (A u) y :=
    fun b h ↦ by
      unfold laneEval LeanPcs.ZkAlg.novel
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
  have k00 : kap false false = 1 := rfl
  have k10 : kap true false = 0 := rfl
  have k01 : kap false true = 1 := rfl
  have k11 : kap true true = 1 := rfl
  rw [hs, hs, hs, hs]
  simp only [rowDS, cTwo, sum_bool, k00, k10, k01, k11, Bool.false_eq_true, ↓reduceIte]
  ring

/-- **The lanes of `T`'s table weighed by `eq(α, ·)`, cell by cell.** -/
theorem fold_tCells (Δ : Vector K (2 ^ (d + 1 + 7)))
    (hcell : ∀ x h u, cell Δ x h u = tCells D S A x h u) (α : Fin 6 → E)
    (hDS : ∀ x'' f₀ f₁, ∑ u, cubeEq α u * algebraMap K E (dsPart D S u x'' f₀ f₁) = 0)
    (hA : ∀ x'', ∑ u, cubeEq α u * algebraMap K E (A u x'') = 0) :
    ∀ x h, ∑ u, cubeEq α u * algebraMap K E (cell Δ x h u) = 0 := by
  intro x h
  simp only [hcell, tCells, map_add, map_mul, mul_add, Finset.sum_add_distrib, hDS, zero_add]
  have : ∑ u, cubeEq α u * (algebraMap K E (kap (f0 x) h) * algebraMap K E (A u (pos x))) =
      algebraMap K E (kap (f0 x) h) * ∑ u, cubeEq α u * algebraMap K E (A u (pos x)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [this, hA, mul_zero]

end Membership.Zk.T

end
