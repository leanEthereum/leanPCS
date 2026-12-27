-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Claims/Read.lean` (membership's masked `W` and kernel `T` at `2^22` rows), for v5p's
-- plain `W` and `T` at `2^23` rows and any circuit's index.
module

public import Plain.Claims.Setup
public import Spec.Plain.Circuit
public import Membership.Claims.Read
import Base.Heap.Tree

/-!
# The plain tables, read as F1's messages, and a circuit's index

On `P = params wiring` (`Setup`), for a padded wiring `σ` (`Spec.Plain.plainIndexTable`) and an F1 wiring whose
successors are `σ`'s (`hσ`):

* **`readW`** (`F1.Msg₁ P`): `ũ, ṽ ∈ K[X]`, the novel-basis polynomials of plain `W`'s halves (`2^25` words, word
  `j` at the bits of `j`: no masked layout), `ũ` the first `2^24` words;
* **`readT`** (`F1.Msg₂ P E`): `A₀ A₁ B₀ B₁ ∈ E[X]`, the novel-basis polynomials of plain `T`'s slots read on
  `1, Y², Y, Y³` (`tCol`; word `x + 2^21 f + 2^23 g`, `layout::t_index(Variant::Plain, …)`: the kernel layout's
  `a = 0` half);
* **`index`** (`F1.Index P`): `σ_u, σ_v` the novel-basis polynomials of the committed table's halves, labels of the
  successors at the positions;
* the extensions at the claims' points: `witness_mle`, `wiring_mle`, `copy_mle`.
-/

@[expose] public section

open Finset Polynomial

namespace Plain.Claims

open Base.Ntt

open Spec.Field Spec.Membership QuotientSecurity
open Plain (R' rowIdx idx)
open Membership.F1 (Wiring Cell)
open Membership.Claims (cubeTable cellAt_even_zero cellAt_odd_zero cellAt_even_one cellAt_odd_one
  sigmaValues_fst_getD sigmaValues_snd_getD)

/-! ## `W` -/

/-- **Plain `W`'s data word `b`** (`2^25` words): the word at `b`'s bits. -/
def wData (W : Vector K (2 ^ 25)) (b : Fin 25 → Bool) : K := W.get ⟨cubeIdx b, cubeIdx_lt b⟩

/-- `ũ`'s coefficients: the first `2^24` words. -/
def uTab (W : Vector K (2 ^ 25)) (b : Fin 24 → Bool) : K := wData W (Fin.snoc b false)

/-- `ṽ`'s coefficients: the last `2^24` words. -/
def vTab (W : Vector K (2 ^ 25)) (b : Fin 24 → Bool) : K := wData W (Fin.snoc b true)

variable (wiring : Wiring R')

/-- **Plain `W` read as F1's first message**: `ũ, ṽ`, the novel-basis polynomials of its halves. -/
noncomputable def readW (W : Vector K (2 ^ 25)) : Membership.F1.Msg₁ (params wiring) :=
  ⟨⟨tablePoly (uTab W), tablePoly (vTab W)⟩, by
    rw [card_T']; exact ⟨natDegree_tablePoly_lt _, natDegree_tablePoly_lt _⟩⟩

/-! ## `T` -/

/-- **Plain `T`'s word** at the slot `(f₀, f₁)`, the column `(g₃, g₄)` and the position `b` (`24` bits): bits
`0 … 20` the position's low bits, `21, 22` the slot, `23 … 25` the position's high bits, `26, 27` the column. -/
def tWord (T : Vector K (2 ^ 28)) (f0 f1 g3 g4 : Bool) (b : Fin 24 → Bool) : K :=
  T.get ⟨cubeIdx (Fin.snoc (Fin.snoc (Fin.insertNth (21 : Fin 26) f0 (Fin.insertNth (21 : Fin 25) f1 b :
    Fin 25 → Bool) : Fin 26 → Bool) g3 : Fin 27 → Bool) g4 : Fin 28 → Bool), cubeIdx_lt _⟩

/-- **A column of plain `T`** over `E`: its slots on `1, Y², Y, Y³` (the limbs `0, 2, 1` on `1, Y², Y`, slot `3` on
`Y³`). -/
def tCol (T : Vector K (2 ^ 28)) (g3 g4 : Bool) (b : Fin 24 → Bool) : E :=
  ofK (tWord T false false g3 g4 b) + ey * ey * ofK (tWord T true false g3 g4 b) +
    ey * ofK (tWord T false true g3 g4 b) + ey * ey * ey * ofK (tWord T true true g3 g4 b)

/-- **Plain `T` read as F1's second message**: `A₀, A₁, B₀, B₁` its columns `(g₃, g₄) = (0, 0), (1, 0), (0, 1),
(1, 1)`. -/
noncomputable def readT (T : Vector K (2 ^ 28)) : Membership.F1.Msg₂ (params wiring) E :=
  ⟨⟨tablePoly (tCol T false false), tablePoly (tCol T true false), tablePoly (tCol T false true),
    tablePoly (tCol T true true)⟩, by
    rw [card_T']
    exact ⟨natDegree_tablePoly_lt _, natDegree_tablePoly_lt _, natDegree_tablePoly_lt _, natDegree_tablePoly_lt _⟩⟩

/-! ## The index -/

variable (sigma : Array ℕ)

/-- The first table of `sigmaValues 23` has `2^24` entries. -/
theorem sigmaValues_fst_size (σ : Array ℕ) : (sigmaValues 23 σ).1.size = 2 ^ 24 := by
  simp [sigmaValues]

/-- The second table of `sigmaValues 23` has `2^24` entries. -/
theorem sigmaValues_snd_size (σ : Array ℕ) : (sigmaValues 23 σ).2.size = 2 ^ 24 := by
  simp [sigmaValues]

/-- `σ_u`'s coefficients. -/
def suTab (b : Fin 24 → Bool) : K := (coefficients 24 0 (sigmaValues 23 sigma).1).getD (cubeIdx b) 0

/-- `σ_v`'s coefficients. -/
def svTab (b : Fin 24 → Bool) : K := (coefficients 24 0 (sigmaValues 23 sigma).2).getD (cubeIdx b) 0

/-- `σ_u`'s coefficients number `2^24`. -/
theorem sigmaU_size : (coefficients 24 0 (sigmaValues 23 sigma).1).size = 2 ^ 24 := by
  rw [Base.Ntt.coefficients_size, sigmaValues_fst_size]

variable {wiring}

/-- `y_r + j` as a point: `point (2 rowIdx r + j)`. -/
theorem pos_eq (r : (params wiring).R') (j : Fin 2) :
    Membership.F1.pos (params wiring) r j = point (2 * rowIdx r + j) := by
  unfold Membership.F1.pos
  rw [← Plain.point_rowIdx r]
  fin_cases j
  · simp
  · simp [Base.Ntt.point_two_mul_add_one]

/-- A cell's label under `P`: `half::label` of its number. -/
theorem params_ℓ (c : Cell R') : (params wiring).ℓ c = cellLabel (idx c) (2 ^ 25) :=
  Plain.label_eq_cellLabel c

theorem idx_uCell (r : (params wiring).R') (j : Fin 2) :
    idx (Membership.F1.uCell (params wiring) r j) = cellAt (2 * rowIdx r + j) 0 := by
  rw [show idx (Membership.F1.uCell (params wiring) r j) =
    4 * rowIdx r + ((Membership.F1.uCell (params wiring) r j).2 : ℕ) from Plain.idx_eq _]
  fin_cases j
  · simp [Membership.F1.uCell, cellAt_even_zero]
  · simp [Membership.F1.uCell, cellAt_odd_zero]

theorem idx_vCell (r : (params wiring).R') (j : Fin 2) :
    idx (Membership.F1.vCell (params wiring) r j) = cellAt ((2 * rowIdx r + j) ^^^ 1) 1 := by
  rw [show idx (Membership.F1.vCell (params wiring) r j) =
    4 * rowIdx r + ((Membership.F1.vCell (params wiring) r j).2 : ℕ) from Plain.idx_eq _]
  fin_cases j
  · simp [Membership.F1.vCell, cellAt_odd_one]
  · simp [Membership.F1.vCell, Base.Heap.xor_one_odd, cellAt_even_one]

/-- The position `2 · rowIdx r + j` is below `2^24`. -/
theorem pos_lt (r : (params wiring).R') (j : Fin 2) : 2 * rowIdx r + j < 2 ^ 24 := by
  have := Plain.rowIdx_lt r; have := j.isLt; omega

variable (wiring)

/-- **A circuit's index as F1's**: `σ_u, σ_v` the novel-basis polynomials of the committed table's halves, for an F1
wiring whose successors are the padded wiring `σ`'s. -/
noncomputable def index (hσ : ∀ i, idx (wiring.σ i) = sigma.getD (idx i) 0) :
    Membership.F1.Index (params wiring) where
  sigmaU := tablePoly (suTab sigma)
  sigmaV := tablePoly (svTab sigma)
  hu r j := by
    rw [pos_eq r j, ← zero_add (point _), show suTab sigma = fun b : Fin 24 → Bool ↦
        (coefficients 24 0 (sigmaValues 23 sigma).1).getD (cubeIdx b) 0 from rfl,
      Membership.Claims.Ntt.tablePoly_coefficients (Base.Ntt.cantorUpTo (by decide)) (by decide) 0 _
        (sigmaValues_fst_size _) (pos_lt r j),
      sigmaValues_fst_getD 23 _ (by have := pos_lt r j; norm_num at this ⊢; omega), ← idx_uCell r j,
      ← hσ (Membership.F1.uCell (params wiring) r j)]
    exact (params_ℓ _).symm
  hv r j := by
    rw [pos_eq r j, ← zero_add (point _), show svTab sigma = fun b : Fin 24 → Bool ↦
        (coefficients 24 0 (sigmaValues 23 sigma).2).getD (cubeIdx b) 0 from rfl,
      Membership.Claims.Ntt.tablePoly_coefficients (Base.Ntt.cantorUpTo (by decide)) (by decide) 0 _
        (sigmaValues_snd_size _) (pos_lt r j),
      sigmaValues_snd_getD 23 _ (by have := pos_lt r j; norm_num at this ⊢; omega), ← idx_vCell r j,
      ← hσ (Membership.F1.vCell (params wiring) r j)]
    exact (params_ℓ _).symm
  hdu := by rw [card_T']; exact natDegree_tablePoly_lt _
  hdv := by rw [card_T']; exact natDegree_tablePoly_lt _

/-! ## The extensions at the claims' points -/

/-- **The witness claim's point reads plain `W` directly.** -/
theorem witness_mle (W : Vector K (2 ^ 25)) (q : Fin 25 → E) :
    mle (cubeTable W) q = mle (fun b ↦ ofK (wData W b)) q := rfl

/-- The committed index words, at `25` variables. -/
def iw : Vector K (2 ^ 25) := Spec.Plain.plainIndexWords sigma

/-- The committed index words: `σ_u`'s coefficients, then `σ_v`'s. -/
theorem iw_get (i : ℕ) (hi : i < 2 ^ 25) :
    ((iw sigma).get ⟨i, hi⟩ : K) =
      (coefficients 24 0 (sigmaValues 23 sigma).1 ++ coefficients 24 0 (sigmaValues 23 sigma).2).getD i 0 := by
  simp [iw, Spec.Plain.plainIndexWords, Spec.Plain.plainIndexTable, Spec.Plain.plainIndexShape, Spec.Plain.plainLogRows,
    toWords, Vector.get]
  rfl

/-- **The wiring claim's point**: its last coordinate chooses `σ_u` or `σ_v`. -/
theorem wiring_mle (u : Fin 24 → E) (r : E) :
    mle (cubeTable (iw sigma)) (Fin.snoc u r : Fin 25 → E) =
      (1 + r) * mle (fun b ↦ ofK (suTab sigma b)) u + r * mle (fun b ↦ ofK (svTab sigma b)) u := by
  rw [mle_snoc]
  refine congrArg₂ (· + ·) (congrArg _ (Membership.Claims.mle_congr (fun b => ?_) u))
    (congrArg _ (Membership.Claims.mle_congr (fun b => ?_) u))
  · unfold cubeTable suTab
    rw [iw_get, cubeIdx_snoc, ite_eq_right (by simp), add_zero, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by rw [sigmaU_size]; exact cubeIdx_lt b)]
  · unfold cubeTable svTab
    have := cubeIdx_lt b
    rw [iw_get, cubeIdx_snoc, ite_eq_left rfl, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_append_right (by rw [sigmaU_size]; omega), sigmaU_size, Nat.add_sub_cancel]

/-- **The copy claim's point** reads plain `T`'s slots of the four columns, weighted by the slot coordinates
`e₀, e₁`, then the columns by `ζ'`, `κ'`. -/
theorem copy_mle (T : Vector K (2 ^ 28)) (u : Fin 24 → E) (e0 e1 z k : E) :
    mle (cubeTable T) (Fin.snoc (Fin.snoc (Fin.insertNth (21 : Fin 26) e0 (Fin.insertNth (21 : Fin 25) e1 u :
      Fin 25 → E) : Fin 26 → E) z : Fin 27 → E) k : Fin 28 → E) =
      let M (g3 g4 : Bool) : E :=
        (1 + e0) * ((1 + e1) * mle (fun b ↦ ofK (tWord T false false g3 g4 b)) u +
            e1 * mle (fun b ↦ ofK (tWord T false true g3 g4 b)) u) +
          e0 * ((1 + e1) * mle (fun b ↦ ofK (tWord T true false g3 g4 b)) u +
            e1 * mle (fun b ↦ ofK (tWord T true true g3 g4 b)) u)
      (1 + k) * ((1 + z) * M false false + z * M true false) + k * ((1 + z) * M false true + z * M true true) := by
  simp only [mle_snoc, Membership.Claims.mle_insertNth]
  rfl

end Plain.Claims

end
