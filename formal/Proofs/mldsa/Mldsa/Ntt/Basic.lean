-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Mldsa.Fips204.Ntt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.IntervalCases

/-! # ML-DSA's NTT and inverse NTT (FIPS 204, Algorithms 41 and 42), layer by layer

The reference transforms the circuit's lazily reduced NTT (`Mldsa.Ntt.Lazy`) is checked against, over any commutative
ring `R` (`ZMod q` for FIPS 204), with FIPS 204's constants (`Spec.Mldsa.Fips204`: `q`, `ζ`, `BitRev8`, `256⁻¹`).

* `zetas m = ζ ^ BitRev8(m) mod q`, FIPS 204's `zetas[m]` as a natural number.
* Algorithm 41 runs 8 layers, `len = 128, 64, …, 1`; layer `l` (`len l = 2 ^ (7 − l)`) has `2 ^ l` blocks of
  `2 · len` coefficients, the block `b` with `m = 2 ^ l + b` (the loop's counter: `m` starts at 0 and steps once a
  block). Within a layer the butterflies act on disjoint pairs `(j, j + len)`, `j` a block's lower half (`IsTop`), so a
  layer is one map, `nttLayer`: `w_j ← w_j + ζ_m w_{j+len}`, `w_{j+len} ← w_j − ζ_m w_{j+len}`.
* Algorithm 42 runs the layers back, `len = 1, …, 128`, its counter `m` from 256 down: the block `b` of layer `l` gets
  `m = 2 ^ (l + 1) − 1 − b` (`zIdxInv`) and `z = −zetas m`; `w_j ← w_j + w_{j+len}`,
  `w_{j+len} ← z (w_j − w_{j+len})`; then every coefficient is multiplied by `f = 256⁻¹ mod q`.

The index geometry (`top_geom`, `bot_geom`) is proved for `l < 8`, `j < 256`.
-/

@[expose] public section

namespace Mldsa.Ntt

open LeanPCS.Spec.Mldsa.Fips204 (zeta bitRev8 nInv)

-- `Mldsa.Ntt.q` names FIPS 204's `q`.
export LeanPCS.Spec.Mldsa.Fips204 (q)

/-- FIPS 204's `zetas[m] = ζ ^ BitRev8(m) mod q`, as a natural number. -/
def zetas (m : ℕ) : ℕ := zeta ^ bitRev8 m % q

/-- The half block of layer `l`: `len = 2 ^ (7 − l)` (128 at layer 0, 1 at layer 7). -/
def len (l : ℕ) : ℕ := 2 ^ (7 - l)

/-- `j` is in the lower half of its block at layer `l`: the butterfly `(j, j + len l)` starts there. -/
def IsTop (l j : ℕ) : Prop := j / len l % 2 = 0

/-- `IsTop` is decidable. -/
instance (l j : ℕ) : Decidable (IsTop l j) := inferInstanceAs (Decidable (_ = _))

/-- Algorithm 41's `m` at index `j` of layer `l`: `2 ^ l` plus `j`'s block. -/
def zIdx (l j : ℕ) : ℕ := 2 ^ l + j / (2 * len l)

/-- Algorithm 42's `m` at index `j` of layer `l`: `2 ^ (l + 1) − 1` minus `j`'s block. -/
def zIdxInv (l j : ℕ) : ℕ := 2 ^ (l + 1) - 1 - j / (2 * len l)

/-- A polynomial's coefficient at a natural index, `0` past 255. -/
def get {R : Type*} [Zero R] (w : Fin 256 → R) (n : ℕ) : R := if h : n < 256 then w ⟨n, h⟩ else 0

/-- `get` at an index below 256 reads the coefficient. -/
theorem get_lt {R : Type*} [Zero R] (w : Fin 256 → R) {n : ℕ} (h : n < 256) : get w n = w ⟨n, h⟩ := by
  simp [get, h]

/-- `get` at a `Fin 256` index reads the coefficient. -/
@[simp] theorem get_fin {R : Type*} [Zero R] (w : Fin 256 → R) (j : Fin 256) : get w j = w j := by
  simp [get]

section Ring

variable {R : Type*} [CommRing R]

/-- Layer `l` of Algorithm 41: the butterflies of `len l`, as one map. -/
def nttLayer (l : ℕ) (w : Fin 256 → R) : Fin 256 → R := fun j =>
  if IsTop l j then w j + (zetas (zIdx l j) : R) * get w (j + len l)
  else get w (j - len l) - (zetas (zIdx l j) : R) * w j

/-- Algorithm 41's first `n` layers. -/
def nttUpTo : ℕ → (Fin 256 → R) → Fin 256 → R
  | 0, w => w
  | n + 1, w => nttLayer n (nttUpTo n w)

/-- Algorithm 41, the forward NTT: its 8 layers. -/
def ntt (w : Fin 256 → R) : Fin 256 → R := nttUpTo 8 w

/-- Layer `l` of Algorithm 42 (it undoes `nttLayer l` up to a factor 2). -/
def inttLayer (l : ℕ) (w : Fin 256 → R) : Fin 256 → R := fun j =>
  if IsTop l j then w j + get w (j + len l)
  else -(zetas (zIdxInv l j) : R) * (get w (j - len l) - w j)

/-- Algorithm 42's layers `n − 1, …, 0` (layer `n − 1` first): `inttTail 8` is its loop. -/
def inttTail : ℕ → (Fin 256 → R) → Fin 256 → R
  | 0, w => w
  | n + 1, w => inttTail n (inttLayer n w)

/-- Algorithm 42, the inverse NTT: its loop, then every coefficient times `f = 256⁻¹ mod q`. -/
def intt (w : Fin 256 → R) : Fin 256 → R := fun j => (nInv : R) * inttTail 8 w j

end Ring

/-! ## The index geometry -/

/-- A lower-half index `j` of layer `l < 8`: its partner `j + len l` is in range, in the upper half, in the same
block. -/
theorem top_geom {l j : ℕ} (hl : l < 8) (hj : j < 256) (ht : IsTop l j) :
    j + len l < 256 ∧ ¬IsTop l (j + len l) ∧ zIdx l (j + len l) = zIdx l j ∧
      zIdxInv l (j + len l) = zIdxInv l j := by
  unfold IsTop zIdx zIdxInv at *
  interval_cases l <;> simp only [len] at * <;> omega

/-- An upper-half index `j` of layer `l < 8`: its partner `j − len l` is in the lower half of the same block. -/
theorem bot_geom {l j : ℕ} (hl : l < 8) (hj : j < 256) (ht : ¬IsTop l j) :
    len l ≤ j ∧ IsTop l (j - len l) ∧ zIdx l (j - len l) = zIdx l j ∧ zIdxInv l (j - len l) = zIdxInv l j := by
  unfold IsTop zIdx zIdxInv at *
  interval_cases l <;> simp only [len] at * <;> omega

/-- `j`'s block at layer `l < 8` is below `2 ^ l`. -/
theorem block_lt {l j : ℕ} (hl : l < 8) (hj : j < 256) : j / (2 * len l) < 2 ^ l := by
  interval_cases l <;> simp only [len] <;> omega

end Mldsa.Ntt

end
