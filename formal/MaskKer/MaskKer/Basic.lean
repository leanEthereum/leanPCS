-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-D; `docs/ZK_PLAIN_WHIR.md` §9; `crates/pcs_claim/src/mask.rs`,
-- `cancel_kernel`). Built on leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) encoding (`bitsToNat`,
-- `normVanishingAt`, `K.ofBits`).
import V5zCore.Hiding
import PlainView
import ZkAlg

/-!
# `T`'s kernel layout as a grid: positions, slots, lanes

`V5zCore.kerLayout` (`T`, `2^28` words): word `i` has the in-lane position `x''` (bits `0–19`), the slot
`f = (f₀, f₁)` (bits `20`, `21`: the limb bits) and the lane `u` (bits `22–27`: `u 0 = a`, the first variable WHIR
folds, then the lane group `g = (u 1, …, u 5)`). A **grid** is a table read this way, `Grid = Pos → Slot → Lane → K`,
each index a cube point (`ZkAlg`'s `cubeEq`, `prodW`, `mleK` apply as they are); `idx x f u` is the word.

The level-0 view of a table is read on its grid by four functionals (`MaskKer.Bridge` proves the reading):

* `f1 α G x f = Σ_u eq(α, u) G(x, f, u)`: `f₁` at in-lane index `(x, f)`;
* `rowv G y u = Σ_{f, x} G(x, f, u) X_x(y) X_f(y)`: lane `u`'s codeword entry at the domain point `y` (the novel
  basis `X` at `y`: `prodW` of the digits `Ŵ_b(y)`, bits `0–19` for `x`, `20, 21` for `f`);
* `phi G wx wf u = Σ_f eq(wf, f) Σ_x eq(wx, x) G(x, f, u)`: lane `u` read at in-lane coordinates `(wx, wf)`;
* `lineV G wx wf L = Σ_u eq(L, u) phi G wx wf u`: the table at the point `(wx, wf, L)`.

**The mask subspace** `M` (`V5zCore.Layout`'s `kerMaskSel`, `ZK_PLAIN_WHIR.md` §9.4) on the grid (`InM`): in the
lanes `a = 0` a multiple of `κ = (1, 0, 1, 1)` (slot order `(0,0), (1,0), (0,1), (1,1)`, i.e. zero exactly at the slot
`f₀ = 1, f₁ = 0`); in the lanes `a = 1` anything; zero at the positions `x'' ≥ 2^11` (`posHigh`) of the groups `≥ 4`
(`groupHigh`).

`c2 y = Σ_f κ_f X_f(y)` is `⟨X(y), κ⟩` of (C2) = (K3a) (`ZK_PLAIN_WHIR.md` §9.1); `eκ wf = ⟨eq(wf, ·), κ⟩`, zero at
`T`'s fixed slot coordinates (C1), nonzero at the out-of-domain points' (`KConds.ez`).
-/

set_option linter.unusedSectionVars false

namespace V5zCore.MaskKer

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir ZkAlg

noncomputable section

/-! ## The grid -/

/-- An in-lane position `x''` (table bits `0–19`). -/
abbrev Pos := Fin 20 → Bool
/-- A slot `(f₀, f₁)` (table bits `20`, `21`). -/
abbrev Slot := Fin 2 → Bool
/-- A lane `u` (table bits `22–27`): `u 0 = a`, `u (b + 1)` the group's bit `b`. -/
abbrev Lane := Fin 6 → Bool
/-- **A table of `2^28` words by position, slot and lane.** -/
abbrev Grid := Pos → Slot → Lane → K

theorem idx_lt (x : Pos) (f : Slot) (u : Lane) :
    bitsToNat x + 2 ^ 20 * bitsToNat f + 2 ^ 22 * bitsToNat u < 2 ^ 28 := by
  have hx := bitsToNat_lt x
  have hf := bitsToNat_lt f
  have hu := bitsToNat_lt u
  norm_num at hx hf hu ⊢
  omega

/-- The word of position `x`, slot `f`, lane `u`: `⟨x⟩ + 2^20 ⟨f⟩ + 2^22 ⟨u⟩`. -/
def idx (x : Pos) (f : Slot) (u : Lane) : Fin (2 ^ 28) :=
  ⟨bitsToNat x + 2 ^ 20 * bitsToNat f + 2 ^ 22 * bitsToNat u, idx_lt x f u⟩

/-- The grid of a table. -/
def toGrid (t : Table 28) : Grid := fun x f u ↦ t (idx x f u)

/-- The table of a grid. -/
def ofGrid (G : Grid) : Table 28 := fun i ↦
  G (ZkAlg.bitsOf 20 (i.val % 2 ^ 20)) (ZkAlg.bitsOf 2 (i.val / 2 ^ 20 % 4)) (ZkAlg.bitsOf 6 (i.val / 2 ^ 22))

@[simp] theorem toGrid_add (t t' : Table 28) : toGrid (t + t') = toGrid t + toGrid t' := rfl

/-! ## Slots, the relation `κ`, the support -/

/-- The slot `(0, 0)`. -/
def slot0 : Slot := fun _ ↦ false

/-- **`κ`**, the `K`-relation of `T`'s slot weights `(1, Y², Y, Y³)`: `κ = (1, 0, 1, 1)`, zero exactly at the slot
`f₀ = 1, f₁ = 0` (`1 + Y + Y³ = 0`). -/
def κ (f : Slot) : K := if f 0 = true ∧ f 1 = false then 0 else 1

/-- A lane of a group `≥ 4`. -/
def groupHigh (u : Lane) : Prop := u 3 = true ∨ u 4 = true ∨ u 5 = true

/-- A position `≥ 2^11`. -/
def posHigh (x : Pos) : Prop := ∃ b : Fin 20, 11 ≤ b.val ∧ x b = true

/-- A function of the position supported below `2^11`. -/
def lowSupp (H : Pos → K) : Prop := ∀ x, posHigh x → H x = 0

/-- **The mask subspace `M` on the grid** (`kerMaskSel`): the lanes `a = 0` multiples of `κ`; zero at positions
`≥ 2^11` of the groups `≥ 4`. -/
def InM (G : Grid) : Prop :=
  (∀ x f u, u 0 = false → G x f u = κ f * G x slot0 u) ∧ (∀ x f u, groupHigh u → posHigh x → G x f u = 0)

/-! ## The view's functionals on the grid -/

/-- **`f₁` at in-lane index `(x, f)`**: `Σ_u eq(α, u) G(x, f, u)`. -/
def f1 (α : Fin 6 → E) (G : Grid) (x : Pos) (f : Slot) : E := ∑ u, cubeEq α u * ofK (G x f u)

/-- The digits `Ŵ_b(y)` of the position bits. -/
def Wx (y : K) : Fin 20 → K := fun b ↦ normVanishingAt b y

/-- The digits `Ŵ_{20 + b}(y)` of the slot bits. -/
def Wf (y : K) : Fin 2 → K := fun b ↦ normVanishingAt (20 + b) y

/-- **Lane `u`'s codeword entry at the domain point `y`**: `Σ_{f, x} G(x, f, u) X_x(y) X_f(y)`. -/
def rowv (G : Grid) (y : K) (u : Lane) : K :=
  ∑ f, ∑ x, G x f u * prodW (Wx y) 1 x * prodW (Wf y) 1 f

/-- A function of the position as a polynomial at `y` (the novel basis over the position bits). -/
def laneVal (A : Pos → K) (y : K) : K := ∑ x, A x * prodW (Wx y) 1 x

/-- **Lane `u` read at in-lane coordinates `(wx, wf)`.** -/
def phi (G : Grid) (wx : Fin 20 → E) (wf : Fin 2 → E) (u : Lane) : E :=
  ∑ f, cubeEq wf f * ∑ x, cubeEq wx x * ofK (G x f u)

/-- **The table at the point `(wx, wf, L)`.** -/
def lineV (G : Grid) (wx : Fin 20 → E) (wf : Fin 2 → E) (L : Fin 6 → E) : E :=
  ∑ u, cubeEq L u * phi G wx wf u

/-- **Lane line point `j`** of lane coordinates `L`: the first `j` at the challenges `α`, the others `L`'s. -/
def Lpt (α L : Fin 6 → E) (j : ℕ) : Fin 6 → E := fun b ↦ if b.val < j then α b else L b

/-- **`⟨X(y), κ⟩`**, (C2)'s value at the domain point `y`. -/
def c2 (y : K) : K := ∑ f, κ f * prodW (Wf y) 1 f

/-- **`⟨eq(wf, ·), κ⟩`**: how a point with slot coordinates `wf` reads a `κ`-multiple. -/
def eκ (wf : Fin 2 → E) : E := ∑ f, cubeEq wf f * ofK (κ f)

/-! ## A table point's parts -/

/-- The position coordinates (`0–19`) of a table point. -/
def pX (q : Fin 28 → E) : Fin 20 → E := fun b ↦ q ⟨b.val, by omega⟩

/-- The slot coordinates (`20`, `21`). -/
def pF (q : Fin 28 → E) : Fin 2 → E := fun b ↦ q ⟨20 + b.val, by omega⟩

/-- The lane coordinates (`22–27`). -/
def pL (q : Fin 28 → E) : Fin 6 → E := fun b ↦ q ⟨22 + b.val, by omega⟩

end

end V5zCore.MaskKer
