-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP0; `docs/ZK_PLAIN_WHIR.md` §2 and §9, `docs/membership/V5Z.md` §2,
-- `crates/pcs_claim/src/mask.rs`).
import V5zCore.View

/-!
# The masked layouts: `Layout`, `haLayout` (`W`), `kerLayout` (`T`)

A **layout** commits data `D ∈ K^dataDim` of a claim on `dv` coordinates as a table of `n` variables,
`dataOf D + maskOf r`, the mask coordinates `r ∈ K^maskDim` uniform: `dataOf`, `maskOf` are `K`-linear maps into
`Table n`, and a data point `p` is claimed at the table point `point p`. Every claim through `point` reads the data
alone (the masks are invisible to it: `MasksInvisible`, a lemma of WP-C/WP-D). Both maps here are **selections**
(`selectLin`): a table word is one data or mask coordinate, or zero; a mask coordinate may fill several words.

* **`haLayout n`** (`ZK_PLAIN_WHIR.md` §2; `W` at `n = 26`): `d = n − 6`; `h` = in-lane bit `d − 1`, `a` = lane bit
  `0` (table bit `d`). Data word `j = x' + 2^(d−1) u` (`x' < 2^(d−1)`, `u < 32`) at in-lane index `x' + 2^(d−1)` of
  lane `2u`; every other word is a mask coordinate (`3 · 2^(n−2)` of them, class `(h, a) = (0,0), (0,1), (1,1)` in
  that order). The point inserts `1` at coordinate `d − 1` and `0` at coordinate `d`.
* **`kerLayout`** (`ZK_PLAIN_WHIR.md` §9, `V5Z.md` §2; `T`, `n = 28`): bits `0–19` the coefficient's bits `0–19`,
  bit `20` limb bit `0` (`f₀`), bit `21` limb bit `1` (`f₁`), bit `22` `a` (lane bit `0`), bits `23–27` the lane
  group `g` (coefficient bits `20–22`, digit, kind). The data are `2^25` elements of `E` (`(kind, digit,
  coefficient)`, `e = x'' + 2^20 g`), each as its three `K`-limbs, data coordinate `3 e + l` for limb `l`, at `a = 0`
  in the slots `(f₀, f₁) = (0,0), (1,0), (0,1)` for the limbs `0, 2, 1` (weights `1, Y², Y`); slot `(1,1)` (weight
  `Y³`) holds no data. The point fixes `f₀ = Y²/(1 + Y²)`, `f₁ = Y/(1 + Y)` (so `eq` weighs the four slots
  `(1 + f₀)(1 + f₁) · (1, Y², Y, Y³)`) and `a = 0`. **The mask subspace `M`** (§9.4): at each `(g, x'')` of the
  support, five coordinates: `t` written as `t · κ` on the `a = 0` slots, `κ = (1, 0, 1, 1)` in the slot order
  `(0,0), (1,0), (0,1), (1,1)` (`1 + Y + Y³ = 0`), and the four `a = 1` slots free; the support is every in-lane
  position of the groups `0–3` and the positions `x'' < 2^11` (`2^(r+3)`, `r = 8`) of the groups `4–31`.

`Y = E.ofLimbs 0 1 0`, the generator of `E/K` (`Y³ = Y + 1`).

**Decided here** (the plan leaves them open): the mask coordinates' order (above; the Rust's draw order is WP-L's to
match, or to bridge by uniformity); `M`'s support as stated (WP-D proves Lemma 6 for this `M`, WP-L checks it against
`mask.rs`).
-/

namespace V5zCore

open LeanVM.Parameters LeanVM.Protocol

noncomputable section

/-- **A selection map**: word `i` of the result is coordinate `sel i` of the input, or zero. `K`-linear. -/
def selectLin {k N : ℕ} (sel : Fin N → Option (Fin k)) : (Fin k → K) →ₗ[K] (Fin N → K) where
  toFun D i := (sel i).elim 0 D
  map_add' D D' := by
    funext i
    show (sel i).elim 0 (D + D') = (sel i).elim 0 D + (sel i).elim 0 D'
    cases sel i <;> simp
  map_smul' a D := by
    funext i
    show (sel i).elim 0 (a • D) = a • (sel i).elim 0 D
    cases sel i <;> simp

/-- `some ⟨j, _⟩` if `j < k`, else `none`. -/
def finOpt (k j : ℕ) : Option (Fin k) := if h : j < k then some ⟨j, h⟩ else none

/-- **A masked layout.** -/
structure Layout where
  /-- The committed table's variables. -/
  n : ℕ
  /-- The data claim's coordinates. -/
  dv : ℕ
  /-- The claim point of a data point. -/
  point : (Fin dv → E) → Fin n → E
  dataDim : ℕ
  /-- The data's table. -/
  dataOf : (Fin dataDim → K) →ₗ[K] Table n
  maskDim : ℕ
  /-- The mask's table. -/
  maskOf : (Fin maskDim → K) →ₗ[K] Table n

namespace Layout

variable (L : Layout)

/-- The committed table of data `D` and mask coordinates `r`. -/
def table (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) : Table L.n := L.dataOf D + L.maskOf r

/-- **The masks are invisible to every claim through `point`** (WP-C, WP-D). -/
def MasksInvisible : Prop := ∀ r p, (L.maskOf r).eval (L.point p) = 0

/-- The data's claim at `p`. -/
def dataValue (D : Fin L.dataDim → K) (p : Fin L.dv → E) : E := (L.dataOf D).eval (L.point p)

end Layout

/-! ## The `h, a` layout (`W`) -/

/-- The data coordinate of table word `i`, in the `h, a` layout of `n` variables. -/
def haDataSel (n : ℕ) (i : Fin (2 ^ n)) : Option (Fin (2 ^ (n - 2))) :=
  let d := n - 6
  let x := i.val % 2 ^ d
  let s := i.val / 2 ^ d
  if x / 2 ^ (d - 1) % 2 = 1 ∧ s % 2 = 0 then finOpt _ (x % 2 ^ (d - 1) + 2 ^ (d - 1) * (s / 2)) else none

/-- The mask coordinate of table word `i`, in the `h, a` layout: class `(h, a) = (0,0), (0,1), (1,1)` →
`0, 1, 2`, then the word's place in its class. -/
def haMaskSel (n : ℕ) (i : Fin (2 ^ n)) : Option (Fin (3 * 2 ^ (n - 2))) :=
  let d := n - 6
  let x := i.val % 2 ^ d
  let s := i.val / 2 ^ d
  let h := x / 2 ^ (d - 1) % 2
  let a := s % 2
  let place := x % 2 ^ (d - 1) + 2 ^ (d - 1) * (s / 2)
  if h = 1 ∧ a = 0 then none
  else finOpt _ (place + 2 ^ (n - 2) * (if a = 0 then 0 else if h = 0 then 1 else 2))

/-- The claim point of a data point: `1` inserted at coordinate `d − 1` (`h`), `0` at coordinate `d` (`a`). -/
def haPoint (n : ℕ) (p : Fin (n - 2) → E) : Fin n → E := fun k ↦
  if h : k.val < n - 7 then p ⟨k.val, by omega⟩
  else if k.val = n - 7 then 1
  else if k.val = n - 6 then 0
  else if h : k.val - 2 < n - 2 then p ⟨k.val - 2, h⟩ else 0

/-- **The `h, a` layout of `n` variables** (`ZK_PLAIN_WHIR.md` §2). -/
def haLayout (n : ℕ) : Layout where
  n := n
  dv := n - 2
  point := haPoint n
  dataDim := 2 ^ (n - 2)
  dataOf := selectLin (haDataSel n)
  maskDim := 3 * 2 ^ (n - 2)
  maskOf := selectLin (haMaskSel n)

/-! ## The kernel layout with partner lanes (`T`) -/

/-- `Y`, the generator of `E` over `K` (`Y³ = Y + 1`). -/
def Y : E := E.ofLimbs 0 1 0

/-- The limb slot of data limb `l`: limbs `0, 1, 2` in the slots `0 = (0,0)`, `2 = (0,1)`, `1 = (1,0)` (slot
`f₀ + 2 f₁`), weights `1, Y, Y²`. -/
def kerSlotOfLimb (l : ℕ) : ℕ := if l = 0 then 0 else if l = 1 then 2 else 1

/-- The data limb of slot `f`, if any: the inverse of `kerSlotOfLimb`, none at slot `3 = (1,1)`. -/
def kerLimbOfSlot (f : ℕ) : Option ℕ := if f = 0 then some 0 else if f = 1 then some 2 else if f = 2 then some 1
  else none

/-- The data coordinate of table word `i` in the kernel layout (`n = 28`). -/
def kerDataSel (i : Fin (2 ^ 28)) : Option (Fin (3 * 2 ^ 25)) :=
  let x := i.val % 2 ^ 20
  let f := i.val / 2 ^ 20 % 4
  let a := i.val / 2 ^ 22 % 2
  let g := i.val / 2 ^ 23
  if a = 0 then (kerLimbOfSlot f).bind fun l ↦ finOpt _ (l + 3 * (x + 2 ^ 20 * g)) else none

/-- The mask support: every in-lane position of the groups `0–3`, the positions below `2^11` of the others. -/
def kerSupport (g x : ℕ) : Prop := g < 4 ∨ x < 2 ^ 11

/-- The number of supported `(g, x'')`. -/
def kerSupportCard : ℕ := 4 * 2 ^ 20 + 28 * 2 ^ 11

/-- The place of a supported `(g, x'')` among them. -/
def kerPlace (g x : ℕ) : ℕ := if g < 4 then x + 2 ^ 20 * g else 4 * 2 ^ 20 + x + 2 ^ 11 * (g - 4)

/-- The mask coordinate of table word `i` in the kernel layout: at a supported `(g, x'')`, coordinate
`5 · place` is `t` (written on the `a = 0` slots `(0,0), (0,1), (1,1)`: `κ = (1, 0, 1, 1)`), coordinates
`5 · place + 1 + f` the `a = 1` slots. -/
def kerMaskSel (i : Fin (2 ^ 28)) : Option (Fin (5 * kerSupportCard)) :=
  let x := i.val % 2 ^ 20
  let f := i.val / 2 ^ 20 % 4
  let a := i.val / 2 ^ 22 % 2
  let g := i.val / 2 ^ 23
  if g < 4 ∨ x < 2 ^ 11 then
    if a = 0 then (if f = 1 then none else finOpt _ (5 * kerPlace g x))
    else finOpt _ (5 * kerPlace g x + 1 + f)
  else none

/-- The fixed coordinates: `f₀ = Y²/(1 + Y²)` (bit `20`), `f₁ = Y/(1 + Y)` (bit `21`), `a = 0` (bit `22`). -/
def kerPoint (p : Fin 25 → E) : Fin 28 → E := fun k ↦
  if h : k.val < 20 then p ⟨k.val, by omega⟩
  else if k.val = 20 then Y ^ 2 / (1 + Y ^ 2)
  else if k.val = 21 then Y / (1 + Y)
  else if k.val = 22 then 0
  else if h : k.val - 3 < 25 then p ⟨k.val - 3, h⟩ else 0

/-- **The kernel layout with partner lanes** (`T`, `2^28` words; `ZK_PLAIN_WHIR.md` §9). -/
def kerLayout : Layout where
  n := 28
  dv := 25
  point := kerPoint
  dataDim := 3 * 2 ^ 25
  dataOf := selectLin kerDataSel
  maskDim := 5 * kerSupportCard
  maskOf := selectLin kerMaskSel

/-! ## v5z's two masked tables -/

/-- **`W`'s layout**: `(ũ, ṽ)`'s `2^24` coefficients in the `h, a` layout, `2^26` words. -/
def wLayout : Layout := haLayout 26

/-- **`T`'s layout**: `(q, P)` in the kernel layout, `2^28` words. -/
def tLayout : Layout := kerLayout

end

end V5zCore
