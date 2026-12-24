-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Claims.Setup
public import Membership.Claims.Cut
public import Membership.Claims.Ntt

/-!
# The tables, read as F1's messages and index

On `P = params wiring` (`Setup`):

* **`readW`** (`F1.Msg₁ P`): `ũ, ṽ ∈ K[X]`, the novel-basis polynomials of `W`'s data (`wData`, at `h = 1`, `a = 0`
  of the in-lane bits `19`, `20`: word `dataIndex 26 j`, `wData_eq`), `ũ` the data's first `2^23` words;
* **`readT`** (`F1.Msg₂ P E`): `A₀ A₁ B₀ B₁ ∈ E[X]`, the novel-basis polynomials of `T`'s `a = 0` slots read on
  `1, Y², Y, Y³` (`tCol`; the column `(g₃, g₄)` its top two group bits);
* **`index`** (`F1.Index P`): `σ_u, σ_v` the novel-basis polynomials of the index's committed `sigmaU`, `sigmaV`
  (`Spec.Membership.deployedIndex`), labels of the successors at the positions (`hu`, `hv`, by the transform,
  `Ntt.tablePoly_coefficients`);
* the extensions at the claims' points: `witness_mle`, `wiring_mle`, `copy_mle`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.Claims

open Base.Ntt

open LeanVM.Parameters Spec.Membership QuotientSecurity
open Membership.F0 (R' rowE rowIdx idx)
open Base.Ntt (cB)
open Membership.F1 (Wiring Cell)

/-! ## `W` -/

/-- **`W`'s data word `b`** (`2^24` words): the word at `b`'s bits with `h = 1`, `a = 0` inserted at the in-lane
bits `19`, `20`. -/
def wData (W : Vector K (2 ^ 26)) (b : Fin 24 → Bool) : K :=
  W.get ⟨cubeIdx (Fin.insertNth (19 : Fin 26) true (Fin.insertNth (19 : Fin 25) false b : Fin 25 → Bool) :
    Fin 26 → Bool), cubeIdx_lt _⟩

/-- `W`'s data word `j` sits at `dataIndex 26 j` (`mask.rs`'s `data_index`). -/
theorem wIndex_eq (b : Fin 24 → Bool) :
    cubeIdx (Fin.insertNth (19 : Fin 26) true (Fin.insertNth (19 : Fin 25) false b : Fin 25 → Bool) :
      Fin 26 → Bool) = dataIndex 26 (cubeIdx b) := by
  rw [cubeIdx_insertNth, cubeIdx_insertNth]
  simp only [show ((19 : Fin 26) : ℕ) = 19 from rfl, show ((19 : Fin 25) : ℕ) = 19 from rfl]
  unfold dataIndex inLane laneFold
  generalize cubeIdx b = J
  norm_num
  omega

/-- **`W`'s data word `j` is word `dataIndex 26 j`**. -/
theorem wData_eq (W : Vector K (2 ^ 26)) (b : Fin 24 → Bool) :
    wData W b = W.get ⟨dataIndex 26 (cubeIdx b), wIndex_eq b ▸ cubeIdx_lt _⟩ := by
  unfold wData
  exact congrArg W.get (Fin.ext (wIndex_eq b))

/-- `ũ`'s coefficients: the data's first `2^23` words. -/
def uTab (W : Vector K (2 ^ 26)) (b : Fin 23 → Bool) : K := wData W (Fin.snoc b false)

/-- `ṽ`'s coefficients: the data's last `2^23` words. -/
def vTab (W : Vector K (2 ^ 26)) (b : Fin 23 → Bool) : K := wData W (Fin.snoc b true)

variable (wiring : Wiring R')

/-- **`W` read as F1's first message**: `ũ, ṽ`, the novel-basis polynomials of the data's halves. -/
noncomputable def readW (W : Vector K (2 ^ 26)) : Membership.F1.Msg₁ (params wiring) :=
  ⟨⟨tablePoly (uTab W), tablePoly (vTab W)⟩, by
    rw [card_T']; exact ⟨natDegree_tablePoly_lt _, natDegree_tablePoly_lt _⟩⟩

/-! ## `T` -/

/-- **`T`'s word** at the slot `(f₀, f₁)`, `a = 0`, the column `(g₃, g₄)` and the position `b` (`23` bits): bits
`0 … 19` the position's low bits, `20, 21` the slot, `22` the partner bit `a`, `23 … 25` the position's high bits,
`26, 27` the column (`kernel_index`). -/
def tWord (T : Vector K (2 ^ 28)) (f0 f1 g3 g4 : Bool) (b : Fin 23 → Bool) : K :=
  T.get ⟨cubeIdx (Fin.snoc (Fin.snoc (Fin.insertNth (20 : Fin 26) f0 (Fin.insertNth (20 : Fin 25) f1
    (Fin.insertNth (20 : Fin 24) false b : Fin 24 → Bool) : Fin 25 → Bool) : Fin 26 → Bool) g3 : Fin 27 → Bool) g4 :
      Fin 28 → Bool), cubeIdx_lt _⟩

/-- `T`'s word at `(f₀, f₁, g₃, g₄, b)` sits at `kernelIndex 24 f 0 g x` (`layout.rs`'s `kernel_index`): slot
`f = f₀ + 2 f₁`, `a = 0`, group `g = ⌊b / 2^20⌋ + 8 (g₃ + 2 g₄)`, in-lane position `x = b mod 2^20`. -/
theorem tIndex_eq (f0 f1 g3 g4 : Bool) (b : Fin 23 → Bool) :
    cubeIdx (Fin.snoc (Fin.snoc (Fin.insertNth (20 : Fin 26) f0 (Fin.insertNth (20 : Fin 25) f1
      (Fin.insertNth (20 : Fin 24) false b : Fin 24 → Bool) : Fin 25 → Bool) : Fin 26 → Bool) g3 : Fin 27 → Bool) g4 :
        Fin 28 → Bool) =
      kernelIndex 24 ((if f0 then 1 else 0) + 2 * (if f1 then 1 else 0)) 0
        (cubeIdx b / 2 ^ 20 + 8 * ((if g3 then 1 else 0) + 2 * (if g4 then 1 else 0))) (cubeIdx b % 2 ^ 20) := by
  rw [cubeIdx_snoc, cubeIdx_snoc, cubeIdx_insertNth, cubeIdx_insertNth, cubeIdx_insertNth]
  simp only [show ((20 : Fin 26) : ℕ) = 20 from rfl, show ((20 : Fin 25) : ℕ) = 20 from rfl,
    show ((20 : Fin 24) : ℕ) = 20 from rfl]
  unfold kernelIndex kernelBits
  generalize cubeIdx b = J
  cases f0 <;> cases f1 <;> cases g3 <;> cases g4 <;> norm_num <;> omega

/-- **A column of `T`** over `E`: its `a = 0` slots on `1, Y², Y, Y³` (the limbs `0, 2, 1` on `1, Y², Y`, the mask
slot on `Y³`). -/
def tCol (T : Vector K (2 ^ 28)) (g3 g4 : Bool) (b : Fin 23 → Bool) : E :=
  ofK (tWord T false false g3 g4 b) + ey * ey * ofK (tWord T true false g3 g4 b) +
    ey * ofK (tWord T false true g3 g4 b) + ey * ey * ey * ofK (tWord T true true g3 g4 b)

/-- **`T` read as F1's second message**: `A₀, A₁, B₀, B₁` its columns `(g₃, g₄) = (0, 0), (1, 0), (0, 1), (1, 1)`. -/
noncomputable def readT (T : Vector K (2 ^ 28)) : Membership.F1.Msg₂ (params wiring) E :=
  ⟨⟨tablePoly (tCol T false false), tablePoly (tCol T true false), tablePoly (tCol T false true),
    tablePoly (tCol T true true)⟩, by
    rw [card_T']
    exact ⟨natDegree_tablePoly_lt _, natDegree_tablePoly_lt _, natDegree_tablePoly_lt _, natDegree_tablePoly_lt _⟩⟩

/-! ## The index -/

/-- The membership circuit built at `logRows` has `22` as its `logRows`. -/
theorem membership_logRows : (membership logRows).logRows = 22 := by
  unfold membership finish
  rfl

theorem index_of_sigmaU (c : Circuit) :
    (Index.of c).sigmaU = coefficients (c.logRows + 1) 0 (sigmaValues c.logRows (paddedSigma c)).1 := rfl

theorem index_of_sigmaV (c : Circuit) :
    (Index.of c).sigmaV = coefficients (c.logRows + 1) 0 (sigmaValues c.logRows (paddedSigma c)).2 := rfl

theorem deployedIndex_eq : deployedIndex = Index.of (membership logRows) := rfl

/-- The deployed `sigmaU` is the coefficients of the padded wiring's first successor values. -/
theorem deployedIndex_sigmaU :
    deployedIndex.sigmaU = coefficients 23 0 (sigmaValues 22 (paddedSigma (membership logRows))).1 := by
  rw [deployedIndex_eq, index_of_sigmaU, membership_logRows]

/-- The deployed `sigmaV` is the coefficients of the padded wiring's second successor values. -/
theorem deployedIndex_sigmaV :
    deployedIndex.sigmaV = coefficients 23 0 (sigmaValues 22 (paddedSigma (membership logRows))).2 := by
  rw [deployedIndex_eq, index_of_sigmaV, membership_logRows]

/-- The first table of `sigmaValues 22` has `2^23` entries. -/
theorem sigmaValues_fst_size (σ : Array ℕ) : (sigmaValues 22 σ).1.size = 2 ^ 23 := by
  simp [sigmaValues]

/-- The second table of `sigmaValues 22` has `2^23` entries. -/
theorem sigmaValues_snd_size (σ : Array ℕ) : (sigmaValues 22 σ).2.size = 2 ^ 23 := by
  simp [sigmaValues]

/-- Entry `p < n` of `Array.ofFn f` is `f p`. -/
theorem ofFn_getD {α : Type} {n : ℕ} (f : Fin n → α) {p : ℕ} (hp : p < n) (d : α) :
    (Array.ofFn f).getD p d = f ⟨p, hp⟩ := by
  simp [Array.getD_eq_getD_getElem?, hp]

theorem sigmaValues_fst_getD (L : ℕ) (σ : Array ℕ) {p : ℕ} (hp : p < 2 ^ (L + 2) / 2) :
    (sigmaValues L σ).1.getD p 0 = cellLabel (σ.getD (cellAt p 0) 0) (2 ^ (L + 2)) :=
  ofFn_getD _ hp 0

theorem sigmaValues_snd_getD (L : ℕ) (σ : Array ℕ) {p : ℕ} (hp : p < 2 ^ (L + 2) / 2) :
    (sigmaValues L σ).2.getD p 0 = cellLabel (σ.getD (cellAt (p ^^^ 1) 1) 0) (2 ^ (L + 2)) :=
  ofFn_getD _ hp 0

/-- The deployed `sigmaU` has `2^23` coefficients. -/
theorem sigmaU_size : deployedIndex.sigmaU.size = 2 ^ 23 := by
  rw [deployedIndex_sigmaU, Base.Ntt.coefficients_size, sigmaValues_fst_size]

/-- The deployed `sigmaV` has `2^23` coefficients. -/
theorem sigmaV_size : deployedIndex.sigmaV.size = 2 ^ 23 := by
  rw [deployedIndex_sigmaV, Base.Ntt.coefficients_size, sigmaValues_snd_size]

/-- `σ_u`'s coefficients. -/
def suTab (b : Fin 23 → Bool) : K := deployedIndex.sigmaU.getD (cubeIdx b) 0

/-- `σ_v`'s coefficients. -/
def svTab (b : Fin 23 → Bool) : K := deployedIndex.sigmaV.getD (cubeIdx b) 0

theorem suTab_eq : suTab = fun b : Fin 23 → Bool ↦
    (coefficients 23 0 (sigmaValues 22 (paddedSigma (membership logRows))).1).getD (cubeIdx b) 0 := by
  funext b; unfold suTab; rw [deployedIndex_sigmaU]

theorem svTab_eq : svTab = fun b : Fin 23 → Bool ↦
    (coefficients 23 0 (sigmaValues 22 (paddedSigma (membership logRows))).2).getD (cubeIdx b) 0 := by
  funext b; unfold svTab; rw [deployedIndex_sigmaV]

/-- Role `0` of row `2R` is cell `4R`. -/
theorem cellAt_even_zero (R : ℕ) : cellAt (2 * R) 0 = 4 * R := by
  simp [cellAt, Nat.and_one_is_mod]; omega

/-- Role `0` of row `2R + 1` is cell `4R + 3`. -/
theorem cellAt_odd_zero (R : ℕ) : cellAt (2 * R + 1) 0 = 4 * R + 3 := by
  have : (2 * R + 1) % 2 = 1 := by omega
  simp [cellAt, Nat.and_one_is_mod, this]; omega

/-- Role `1` of row `2R` is cell `4R + 1`. -/
theorem cellAt_even_one (R : ℕ) : cellAt (2 * R) 1 = 4 * R + 1 := by
  simp [cellAt, Nat.and_one_is_mod]; omega

/-- Role `1` of row `2R + 1` is cell `4R + 2`. -/
theorem cellAt_odd_one (R : ℕ) : cellAt (2 * R + 1) 1 = 4 * R + 2 := by
  have : (2 * R + 1) % 2 = 1 := by omega
  simp [cellAt, Nat.and_one_is_mod, this]; omega

theorem xor_one_odd (R : ℕ) : (2 * R + 1) ^^^ 1 = 2 * R := by
  have h1 : ((2 * R + 1) ^^^ 1) % 2 = 0 := by rw [Nat.xor_mod_two_eq]; omega
  have h2 : ((2 * R + 1) ^^^ 1) >>> 1 = R := by
    rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_one,
      show (2 * R + 1) / 2 = R by omega, show (1 : ℕ) / 2 = 0 by norm_num, Nat.xor_zero]
  rw [Nat.shiftRight_eq_div_pow, pow_one] at h2
  omega

variable {wiring}

/-- `y_r + j` as a point: `point (2 rowIdx r + j)`. -/
theorem pos_eq (r : (params wiring).R') (j : Fin 2) :
    Membership.F1.pos (params wiring) r j = point (2 * rowIdx r + j) := by
  unfold Membership.F1.pos
  rw [← Membership.F0.point_rowIdx r]
  fin_cases j
  · simp
  · simp [Base.Ntt.point_two_mul_add_one]

/-- A cell's label under `P`: `half::label` of its number. -/
theorem params_ℓ (c : Cell R') : (params wiring).ℓ c = cellLabel (idx c) (2 ^ 24) :=
  Membership.F0.label_eq_cellLabel c

theorem idx_uCell (r : (params wiring).R') (j : Fin 2) :
    idx (Membership.F1.uCell (params wiring) r j) = cellAt (2 * rowIdx r + j) 0 := by
  rw [show idx (Membership.F1.uCell (params wiring) r j) =
    4 * rowIdx r + ((Membership.F1.uCell (params wiring) r j).2 : ℕ) from Membership.F0.idx_eq _]
  fin_cases j
  · simp [Membership.F1.uCell, cellAt_even_zero]
  · simp [Membership.F1.uCell, cellAt_odd_zero]

theorem idx_vCell (r : (params wiring).R') (j : Fin 2) :
    idx (Membership.F1.vCell (params wiring) r j) = cellAt ((2 * rowIdx r + j) ^^^ 1) 1 := by
  rw [show idx (Membership.F1.vCell (params wiring) r j) =
    4 * rowIdx r + ((Membership.F1.vCell (params wiring) r j).2 : ℕ) from Membership.F0.idx_eq _]
  fin_cases j
  · simp [Membership.F1.vCell, cellAt_odd_one]
  · simp [Membership.F1.vCell, xor_one_odd, cellAt_even_one]

/-- The position `2 · rowIdx r + j` is below `2^23`. -/
theorem pos_lt (r : (params wiring).R') (j : Fin 2) : 2 * rowIdx r + j < 2 ^ 23 := by
  have := Membership.F0.rowIdx_lt r; have := j.isLt; omega

variable (wiring)

/-- **The index as F1's**: `σ_u, σ_v` the novel-basis polynomials of the committed `sigmaU`, `sigmaV`. -/
noncomputable def index
    (hσ : ∀ i, idx (wiring.σ i) = (paddedSigma (membership logRows)).getD (idx i) 0) :
    Membership.F1.Index (params wiring) where
  sigmaU := tablePoly suTab
  sigmaV := tablePoly svTab
  hu r j := by
    rw [pos_eq r j, ← zero_add (point _), suTab_eq,
      Ntt.tablePoly_coefficients (Base.Ntt.cantorUpTo (by decide)) (by decide) 0 _ (sigmaValues_fst_size _)
        (pos_lt r j),
      sigmaValues_fst_getD 22 _ (by have := pos_lt r j; norm_num at this ⊢; omega), ← idx_uCell r j,
      ← hσ (Membership.F1.uCell (params wiring) r j)]
    exact (params_ℓ _).symm
  hv r j := by
    rw [pos_eq r j, ← zero_add (point _), svTab_eq,
      Ntt.tablePoly_coefficients (Base.Ntt.cantorUpTo (by decide)) (by decide) 0 _ (sigmaValues_snd_size _)
        (pos_lt r j),
      sigmaValues_snd_getD 22 _ (by have := pos_lt r j; norm_num at this ⊢; omega), ← idx_vCell r j,
      ← hσ (Membership.F1.vCell (params wiring) r j)]
    exact (params_ℓ _).symm
  hdu := by rw [card_T']; exact natDegree_tablePoly_lt _
  hdv := by rw [card_T']; exact natDegree_tablePoly_lt _

/-! ## The extensions at the claims' points -/

/-- **The witness claim's point reads the data**: `h = 1`, `a = 0` inserted at `19`. -/
theorem witness_mle (W : Vector K (2 ^ 26)) (q : Fin 24 → E) :
    mle (cubeTable W) (Fin.insertNth (19 : Fin 26) 1 (Fin.insertNth (19 : Fin 25) 0 q : Fin 25 → E) : Fin 26 → E) =
      mle (fun b ↦ ofK (wData W b)) q := by
  rw [mle_insertNth_one, mle_insertNth_zero]
  rfl

/-- The committed index words, at `24` variables. -/
def iw : Vector K (2 ^ 24) := indexWords

/-- The committed index words: `σ_u`'s coefficients, then `σ_v`'s. -/
theorem iw_get (i : ℕ) (hi : i < 2 ^ 24) :
    (iw.get ⟨i, hi⟩ : K) = (deployedIndex.sigmaU ++ deployedIndex.sigmaV).getD i 0 := by
  simp [iw, indexWords, toWords, Index.table, Vector.get]
  rfl

/-- **The wiring claim's point**: its last coordinate chooses `σ_u` or `σ_v`. -/
theorem wiring_mle (u : Fin 23 → E) (r : E) :
    mle (cubeTable iw) (Fin.snoc u r : Fin 24 → E) =
      (1 + r) * mle (fun b ↦ ofK (suTab b)) u + r * mle (fun b ↦ ofK (svTab b)) u := by
  rw [mle_snoc]
  refine congrArg₂ (· + ·) (congrArg _ (mle_congr (fun b => ?_) u)) (congrArg _ (mle_congr (fun b => ?_) u))
  · unfold cubeTable suTab
    rw [iw_get, cubeIdx_snoc, ite_eq_right (by simp), add_zero, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by rw [sigmaU_size]; exact cubeIdx_lt b)]
  · unfold cubeTable svTab
    have := cubeIdx_lt b
    rw [iw_get, cubeIdx_snoc, ite_eq_left rfl, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_append_right (by rw [sigmaU_size]; omega), sigmaU_size, Nat.add_sub_cancel]

/-- **The copy claim's point** reads `T`'s `a = 0` slots of the four columns, weighted by the slot coordinates
`e₀, e₁`, then the columns by `ζ'`, `κ'`. -/
theorem copy_mle (T : Vector K (2 ^ 28)) (u : Fin 23 → E) (e0 e1 z k : E) :
    mle (cubeTable T) (Fin.snoc (Fin.snoc (Fin.insertNth (20 : Fin 26) e0 (Fin.insertNth (20 : Fin 25) e1
      (Fin.insertNth (20 : Fin 24) 0 u : Fin 24 → E) : Fin 25 → E) : Fin 26 → E) z : Fin 27 → E) k : Fin 28 → E) =
      let M (g3 g4 : Bool) : E :=
        (1 + e0) * ((1 + e1) * mle (fun b ↦ ofK (tWord T false false g3 g4 b)) u +
            e1 * mle (fun b ↦ ofK (tWord T false true g3 g4 b)) u) +
          e0 * ((1 + e1) * mle (fun b ↦ ofK (tWord T true false g3 g4 b)) u +
            e1 * mle (fun b ↦ ofK (tWord T true true g3 g4 b)) u)
      (1 + k) * ((1 + z) * M false false + z * M true false) + k * ((1 + z) * M false true + z * M true true) := by
  simp only [mle_snoc, mle_insertNth, add_zero, zero_mul, one_mul]
  rfl

end Membership.Claims

/-- info: 'Membership.Claims.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Claims.index

/-- info: 'Membership.Claims.copy_mle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Claims.copy_mle

end
