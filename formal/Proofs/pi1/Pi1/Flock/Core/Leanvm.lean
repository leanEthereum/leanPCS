-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Flock.Core.Flock
public import Pi1.Flock.Core.Fields

@[expose] public section

/-!
# Flock at leanVM's constants, and its relation as Lv42's `FlockRegion.Holds`

The generic theorems (`Flock.lean`) at leanVM 42422001's Flock (`Lv42.Parameters.Flock`): `E`, the
skip over `k ≤ 6` of the 6 packing bits (`l = 6 - k` left to rounds), `m = 8` slot bits, `κ` batch
bits, the seven fixed coordinates `fixedPoint`, the skip nodes `φ_8(0), …, φ_8(2^(k+1) - 1)`, the
packing weights `x^cy`, the 64 twists, the ring map's shifts in leanVM's order or the tower order.

* `cubeFin`: a cube point as a number, low bit first (`testBit_cubeFin`);
* **`leanvmSetup_valid`**: the constants satisfy `Setup.Valid` (the nodes are distinct, the fixed
  weights `F_2`-independent, ring switching injective, the twists covered), from `Fields.lean`'s
  kernel checks;
* **`r1csHolds_iff`**: the generic relation on the column's bits (`colBits`) is Lv42's
  `BlockR1CS.BatchHolds r1cs constPos (bitTable c)`, i.e. `FlockRegion.Holds`;
* `colPack`: the column's words are its bits packed by `x^cy` (`hpack` of the generic theorems).
-/

namespace FlockSound

open Finset LeanVM.Parameters LeanVM.Protocol Lv42.Parameters Lv42.Protocol CompPoly
  CMlPolynomialEval

/-! ## Cube points as numbers -/

/-- A cube point as a number, low bit first. -/
def cubeFin (n : ℕ) : Cube n ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The `i`-th coordinate of `cubeFin`'s inverse at `j` is bit `i` of `j`. -/
theorem cubeFin_symm_apply {n : ℕ} (j : Fin (2 ^ n)) (i : Fin n) :
    (cubeFin n).symm j i = j.val.testBit i := by
  simp only [cubeFin, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Equiv.refl_apply, Function.comp, Equiv.symm_symm]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := finFunctionFinEquiv_symm_apply_val (m := 2) (n := n) j i
  generalize finFunctionFinEquiv.symm j i = x at h
  have hx : x.val < 2 := x.isLt
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
  · simp only [Fin.val_zero] at h
    rw [← h]
    decide
  · simp only [Fin.val_one] at h
    rw [← h]
    decide

/-- Bit `i` of the number `cubeFin n b` is `b i`. -/
theorem testBit_cubeFin {n : ℕ} (b : Cube n) (i : Fin n) : (cubeFin n b).val.testBit i = b i := by
  rw [← cubeFin_symm_apply, Equiv.symm_apply_apply]

/-- The Lagrange basis at a cube point's index is `eqP`. -/
theorem lagrangeBasis_cubeFin {n : ℕ} (w : Vector E n) (b : Cube n) :
    (lagrangeBasis w)[cubeFin n b] = eqP (fun i ↦ w[i]) b := by
  rw [Fin.getElem_fin, lagrangeBasis_getElem_nat _ (cubeFin n b).isLt]
  simp only [eqP, eq1, testBit_cubeFin]

/-- A cube of `k + l = 6` packing bits as the 64 bit positions of a word. -/
def cube64 {k l : ℕ} (hkl : k + l = 6) : Cube (k + l) ≃ Fin (2 ^ 6) :=
  (cubeFin (k + l)).trans (finCongr (by rw [hkl]))

/-- `cube64` numbers a cube point as `cubeFin` does. -/
theorem cube64_val {k l : ℕ} (hkl : k + l = 6) (b : Cube (k + l)) :
    (cube64 hkl b).val = (cubeFin (k + l) b).val := rfl

/-! ## The constants -/

/-- The skip nodes: `φ_8(i)` on the skip domain, `φ_8(2^k + i)` on its coset. -/
def skipNodes (k : ℕ) (hk : k ≤ 6) : Bool × Cube k → E := fun p ↦
  Flock.skipNode ⟨(if p.1 then 2 ^ k else 0) + (cubeFin k p.2).val, by
    have h1 := (cubeFin k p.2).isLt
    have h2 : 2 ^ k ≤ 64 := (Nat.pow_le_pow_right (by norm_num) hk).trans (by norm_num)
    split <;> omega⟩

/-- The skip nodes are distinct for `k ≤ 6`. -/
theorem skipNodes_injective (k : ℕ) (hk : k ≤ 6) : Function.Injective (skipNodes k hk) := by
  rintro ⟨b, i⟩ ⟨b', i'⟩ h
  simp only [skipNodes, Flock.skipNode] at h
  have h2 : 2 ^ k ≤ 64 := (Nat.pow_le_pow_right (by norm_num) hk).trans (by norm_num)
  have hi := (cubeFin k i).isLt
  have hi' := (cubeFin k i').isLt
  have hv := phi8_injOn (by split <;> omega) (by split <;> omega) (ofK_injective h)
  have hb : b = b' := by
    cases b <;> cases b' <;> first | rfl | (simp at hv; omega)
  subst hb
  have : (cubeFin k i).val = (cubeFin k i').val := by omega
  exact Prod.ext rfl ((cubeFin k).injective (Fin.ext this))

/-- The packing weights `x^cy`. -/
def packW {k l : ℕ} (hkl : k + l = 6) (cy : Cube (k + l)) : E := ofK (g ^ (cube64 hkl cy).val)

/-- The fixed coordinates, as a point. -/
def fixedPt : Fin 7 → E := fun i ↦ Flock.fixedPoint[i]

/-- leanVM's fixed point satisfies `HFixed`: its weights have no nontrivial Boolean relation. -/
theorem hfixed_leanvm : HFixed fixedPt := by
  intro c hc h
  have h' : ∑ v : Fin (2 ^ 7), (lagrangeBasis Flock.fixedPoint)[v] * c ((cubeFin 7).symm v) = 0 := by
    rw [← h]
    refine Fintype.sum_equiv (cubeFin 7).symm _ _ fun v ↦ ?_
    obtain ⟨b, rfl⟩ := (cubeFin 7).surjective v
    rw [lagrangeBasis_cubeFin, Equiv.symm_apply_apply]
    rfl
  have := fixedWeights_independent (fun v ↦ c ((cubeFin 7).symm v)) (fun v ↦ hc _) h'
  intro v
  simpa using this (cubeFin 7 v)

/-- A table on the cube whose 64 packed Frobenius twists all vanish is zero. -/
theorem ringInjective_leanvm {k l : ℕ} (hkl : k + l = 6) (δ : Cube (k + l) → E)
    (h : ∀ j ∈ range 64, frobPair univ (packW hkl) δ j = 0) : δ = 0 := by
  have h' := ringSwitch_injective (fun i ↦ δ ((cube64 hkl).symm i)) fun j hj ↦ by
    rw [← h j (mem_range.mpr hj), frobPair]
    refine Fintype.sum_equiv (cube64 hkl).symm _ _ fun i ↦ ?_
    simp only [packW, Equiv.apply_symm_apply]
    rfl
  funext cy
  simpa using h' (cube64 hkl cy)

end FlockSound

end
