-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Completeness.Iface

/-!
# The honest tables, read as F1's messages

On the deployed index (`2^22` rows, `T' = {B(j) : j < 2^23}`), for the prover's columns `cols cells padding`
(`columnsOf`):

* **`cells_msg₁`**: the cells F1 reads off the first message `msg₁` (`ũ(y), ṽ(y), ṽ(y + 1), ũ(y + 1)` at row `y`)
  are the padded cells (`padCells`), since `coefficients 23 0` interpolates (`Ntt.tablePoly_coefficients`);
* **`readW_wTable`**: `W`'s masked layout (`wTable`) read at its data positions (`Claims.readW`) is `msg₁`;
* **`readT_tTable`**: `T`'s masked layout (`tTable`) read on the slots `1, Y², Y, Y³` (`Claims.readT`) is `msg₂` of its
  data: the masks `μ κ`, `κ = (1, 0, 1, 1)`, weigh `1 + Y + Y³ = 0`;
* **`revealedAt_eq`**: the revealed values at `s` are `ũ(s), ṽ(s + 1), ũ(s + 1) + ṽ(s)` and `σ_u(s), σ_v(s)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open Finset Polynomial

namespace Membership.Completeness

open LeanVM.Parameters Spec.Membership QuotientSecurity
open Membership.Claims (ofFn_getD)
open Base.Ntt (cubeIdx cubeIdx_lt)

attribute [local irreducible] Spec.Membership.membershipBuilder Spec.Membership.membership

/-! ## The deployed index's sizes -/

/-- The deployed index's circuit is `membership logRows`. -/
theorem deployedIndex_circuit : deployedIndex.circuit = membership logRows := rfl

/-- The deployed circuit's `logRows` is `22`. -/
theorem deployed_logRows : (membership logRows).logRows = 22 := Membership.Claims.membership_logRows

/-- The deployed index has `24` variables. -/
theorem deployedIndex_vars : deployedIndex.vars = 24 := by
  rw [Index.vars, deployedIndex_circuit, deployed_logRows]

/-! ## The columns -/

/-- **The prover's columns** `ũ, ṽ` on `T'` (`columnsOf` on the deployed index). -/
abbrev cols (cells padding : Array K) : Array K × Array K := columnsOf deployedIndex cells padding

/-- The first prover column has `2^23` entries. -/
theorem cols_fst_size (cells padding : Array K) : (cols cells padding).1.size = 2 ^ 23 := by
  simp only [cols, columnsOf, deployedIndex_circuit, deployed_logRows, Array.size_ofFn]

/-- The second prover column has `2^23` entries. -/
theorem cols_snd_size (cells padding : Array K) : (cols cells padding).2.size = 2 ^ 23 := by
  simp only [cols, columnsOf, deployedIndex_circuit, deployed_logRows, Array.size_ofFn]

/-- `ũ` at position `j` is the padded cell `cellAt j 0`. -/
theorem cols_fst_getD (cells padding : Array K) {j : ℕ} (hj : j < 2 ^ 23) :
    (cols cells padding).1.getD j 0 = padCells cells padding (cellAt j 0) := by
  simp only [cols, columnsOf, deployedIndex_circuit]
  rw [ofFn_getD _ (by rw [deployed_logRows]; omega)]
  unfold padCells
  rcases Nat.even_or_odd' j with ⟨R, rfl | rfl⟩
  · rw [Membership.Claims.cellAt_even_zero, show 2 * R / 2 = R by omega, show 4 * R / 4 = R by omega,
      show 2 * R % 2 = 0 by omega, show 4 * R % 4 = 0 by omega]
    simp only [↓reduceIte]
  · rw [Membership.Claims.cellAt_odd_zero, show (2 * R + 1) / 2 = R by omega, show (4 * R + 3) / 4 = R by omega,
      show (2 * R + 1) % 2 = 1 by omega, show (4 * R + 3) % 4 = 3 by omega]
    simp only [one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega]

/-- `ṽ` at position `j` is the padded cell `cellAt j 1`. -/
theorem cols_snd_getD (cells padding : Array K) {j : ℕ} (hj : j < 2 ^ 23) :
    (cols cells padding).2.getD j 0 = padCells cells padding (cellAt j 1) := by
  simp only [cols, columnsOf, deployedIndex_circuit]
  rw [ofFn_getD _ (by rw [deployed_logRows]; omega)]
  unfold padCells
  rcases Nat.even_or_odd' j with ⟨R, rfl | rfl⟩
  · rw [Membership.Claims.cellAt_even_one, show 2 * R / 2 = R by omega, show (4 * R + 1) / 4 = R by omega,
      show 2 * R % 2 = 0 by omega, show (4 * R + 1) % 4 = 1 by omega]
    simp only [↓reduceIte, one_ne_zero]
  · rw [Membership.Claims.cellAt_odd_one, show (2 * R + 1) / 2 = R by omega, show (4 * R + 2) / 4 = R by omega,
      show (2 * R + 1) % 2 = 1 by omega, show (4 * R + 2) % 4 = 2 by omega]
    simp only [one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]

/-! ## The first message holds the padded cells -/

/-- `coefficients 23 0` interpolates on `T'`: its polynomial at `B(p)` is entry `p`. -/
theorem tablePoly_coefficients23 (v : Array K) (hv : v.size = 2 ^ 23) {p : ℕ} (hp : p < 2 ^ 23) :
    (tablePoly (tab (m := 23) (coefficients 23 0 v))).eval (point p) = v.getD p 0 := by
  have h := Membership.Claims.Ntt.tablePoly_coefficients (Base.Ntt.cantorUpTo (by decide))
    (by decide) 0 v hv hp
  rwa [zero_add] at h

/-- **The cells F1 reads off the first message are the padded cells.** -/
theorem cells_msg₁ (cells padding : Array K) :
    Membership.F1.cells Membership.F0.deployedParams (msg₁ (cols cells padding).1 (cols cells padding).2) =
      fun i ↦ padCells cells padding (Membership.F0.idx i) := by
  funext ⟨r, j⟩
  have hR := Membership.F0.rowIdx_lt r
  have h0 : (r : K) = point (2 * Membership.F0.rowIdx r) := (Membership.F0.point_rowIdx r).symm
  have h1 : (r : K) + 1 = point (2 * Membership.F0.rowIdx r + 1) := by
    rw [Base.Ntt.point_two_mul_add_one, h0]
  have hu0 := tablePoly_coefficients23 _ (cols_fst_size cells padding) (p := 2 * Membership.F0.rowIdx r) (by omega)
  have hu1 := tablePoly_coefficients23 _ (cols_fst_size cells padding) (p := 2 * Membership.F0.rowIdx r + 1)
    (by omega)
  have hv0 := tablePoly_coefficients23 _ (cols_snd_size cells padding) (p := 2 * Membership.F0.rowIdx r) (by omega)
  have hv1 := tablePoly_coefficients23 _ (cols_snd_size cells padding) (p := 2 * Membership.F0.rowIdx r + 1)
    (by omega)
  rw [cols_fst_getD _ _ (by omega), Membership.Claims.cellAt_even_zero] at hu0
  rw [cols_fst_getD _ _ (by omega), Membership.Claims.cellAt_odd_zero] at hu1
  rw [cols_snd_getD _ _ (by omega), Membership.Claims.cellAt_even_one] at hv0
  rw [cols_snd_getD _ _ (by omega), Membership.Claims.cellAt_odd_one] at hv1
  erw [Membership.F0.idx_eq]
  unfold Membership.F1.cells msg₁
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, add_zero]
    rw [h0]; exact hu0
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
    rw [h0]; exact hv0
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [h1]; exact hv1
  · simp only [Fin.reduceFinMk, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [h1]; exact hu1

/-- **The first message of a witness's padded cells satisfies the deployed instance**, given `SatHonest`. -/
theorem sat_msg₁ (hS : SatHonest) {st : Statement} {w : Witness} (h : Relation st w) (padding : Array K) :
    Membership.F0.deployedParams.Sat (Membership.F0.stmtOf st)
      (Membership.F1.cells Membership.F0.deployedParams
        (msg₁ (cols (cells (membership logRows) w) padding).1 (cols (cells (membership logRows) w) padding).2)) := by
  rw [cells_msg₁]
  exact hS st w h padding

/-! ## `W` -/

/-- **`W`'s data word `j` sits at `dataIndex 26 j`** of `wTable`, whatever its masks. -/
theorem wTable_dataIndex (data : Array K) (maskLow maskHigh : ℕ → Array K) {j : ℕ} (hj : j < 2 ^ 24) :
    (wTable 26 data maskLow maskHigh).getD (dataIndex 26 j) 0 = data.getD j 0 := by
  have hd : dataIndex 26 j = j % 2 ^ 19 + 2 ^ 19 + j / 2 ^ 19 * 2 ^ 21 := by
    unfold dataIndex inLane laneFold; norm_num
  have hlt : dataIndex 26 j < 2 ^ 26 := by rw [hd]; omega
  unfold wTable
  rw [ofFn_getD _ hlt]
  simp only [inLane, laneFold, show 26 - 6 = 20 from rfl, show 20 - 1 = 19 from rfl]
  have hl : dataIndex 26 j / 2 ^ 20 = 2 * (j / 2 ^ 19) := by rw [hd]; omega
  have hx : dataIndex 26 j % 2 ^ 20 = j % 2 ^ 19 + 2 ^ 19 := by rw [hd]; omega
  rw [hl, hx, ite_eq_left (by omega), ite_eq_right (by omega), show 2 * (j / 2 ^ 19) / 2 = j / 2 ^ 19 by omega,
    show j % 2 ^ 19 + 2 ^ 19 - 2 ^ 19 = j % 2 ^ 19 by omega, show j / 2 ^ 19 * 2 ^ 19 + j % 2 ^ 19 = j by omega]

/-- The table of words `toWords n a` at word `i` is `a`'s entry `i`. -/
theorem toWords_get (n : ℕ) (a : Array K) (i : Fin (2 ^ n)) : (toWords n a).get i = a.getD i 0 := by
  simp [toWords, Vector.get]
  rfl

/-- **The honest `W`**: the columns' coefficients in `W`'s layout, with any masks. -/
@[irreducible] def wWords (u v : Array K) (maskLow maskHigh : ℕ → Array K) : Vector K (2 ^ 26) :=
  toWords 26 (wTable 26 (coefficients 23 0 u ++ coefficients 23 0 v) maskLow maskHigh)

/-- `W`'s words are those of `wTable` on the two columns' coefficients. -/
theorem wWords_eq (u v : Array K) (maskLow maskHigh : ℕ → Array K) :
    wWords u v maskLow maskHigh =
      toWords 26 (wTable 26 (coefficients 23 0 u ++ coefficients 23 0 v) maskLow maskHigh) := by
  unfold wWords; rfl

/-- `coefficients 23 0` of `2^23` values has `2^23` entries. -/
theorem coefficients23_size (v : Array K) (hv : v.size = 2 ^ 23) : (coefficients 23 0 v).size = 2 ^ 23 := by
  rw [Base.Ntt.coefficients_size, hv]

theorem readW_fst (W : Vector K (2 ^ 26)) :
    (Membership.Claims.readW Membership.F0.wiring W).1 =
      ⟨tablePoly (Membership.Claims.uTab W), tablePoly (Membership.Claims.vTab W)⟩ := rfl

/-- **`W` read at its data positions is the first message.** -/
theorem readW_wWords (u v : Array K) (hu : u.size = 2 ^ 23) (hv : v.size = 2 ^ 23) (maskLow maskHigh : ℕ → Array K) :
    (Membership.Claims.readW Membership.F0.wiring (wWords u v maskLow maskHigh)).1 = msg₁ u v := by
  have hcu := coefficients23_size u hu
  have hcv := coefficients23_size v hv
  have hW : ∀ b : Fin 24 → Bool, Membership.Claims.wData (wWords u v maskLow maskHigh) b =
      (coefficients 23 0 u ++ coefficients 23 0 v).getD (cubeIdx b) 0 := fun b ↦ by
    rw [Membership.Claims.wData_eq, wWords_eq, toWords_get]
    exact wTable_dataIndex _ _ _ (cubeIdx_lt b)
  have hu' : Membership.Claims.uTab (wWords u v maskLow maskHigh) = tab (m := 23) (coefficients 23 0 u) := by
    funext b
    unfold Membership.Claims.uTab tab
    rw [hW, Base.Ntt.cubeIdx_snoc]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_append_left (by rw [hcu]; exact cubeIdx_lt b)]
  have hv' : Membership.Claims.vTab (wWords u v maskLow maskHigh) = tab (m := 23) (coefficients 23 0 v) := by
    funext b
    unfold Membership.Claims.vTab tab
    rw [hW, Base.Ntt.cubeIdx_snoc]
    simp only [↓reduceIte, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_append_right (by rw [hcu]; omega), hcu, Nat.add_sub_cancel]
  rw [readW_fst, hu', hv']
  rfl

/-! ## `T` -/

/-- `Y³ = Y + 1`. -/
theorem ey_cube : ey * ey * ey = ey + 1 := by decide +kernel

/-- `1 + Y + Y³ = 0`: the masks' weight on the slots. -/
theorem one_add_ey_add_cube : (1 : E) + ey + ey * ey * ey = 0 := by
  rw [ey_cube]
  have h : (1 : E) + ey + (ey + 1) = (1 + 1) + (ey + ey) := by ring
  rw [h, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- `Spec`'s `Y` is leanVM's `y`. -/
theorem ey_eq : ey = LeanVM.Parameters.y := rfl

/-- The mask a slot `a = 0` of group `g` carries at position `x` (`tTable`'s `μ`). -/
def muAt (masks : ℕ → ℕ → Array K) (g x : ℕ) : K :=
  if tLaneMasked 0 g && decide (x % 2 ^ 14 < maskedInChunk 24 g (x / 2 ^ 14)) then
    (masks (2 * g) (x / 2 ^ 14)).getD (x % 2 ^ 14) 0
  else 0

/-- **`T`'s word at slot `f`, `a = 0`, group `g`, position `x`**: the data plus `μ` (slots `0, 2`), the data (slot
`1`), `μ` (slot `3`). -/
theorem tTable_kernelIndex (dt : TData) (masks : ℕ → ℕ → Array K) {f g x : ℕ} (hf : f < 4) (hg : g < 32)
    (hx : x < 2 ^ 20) :
    (tTable 24 dt masks).getD (kernelIndex 24 f 0 g x) 0 =
      if f = 3 then muAt masks g x else dt.word 24 f g x + (if f = 1 then 0 else muAt masks g x) := by
  have hk : kernelIndex 24 f 0 g x = x + f * 2 ^ 20 + 2 * g * 2 ^ 22 := by
    unfold kernelIndex kernelBits; norm_num
  have hlt : kernelIndex 24 f 0 g x < 2 ^ (24 + 4) := by rw [hk]; omega
  unfold tTable
  rw [ofFn_getD _ hlt]
  simp only [kernelBits, show 24 - 4 = 20 from rfl, maskChunk, show min (2 ^ 14) (2 ^ 20) = 2 ^ 14 from rfl]
  rw [show kernelIndex 24 f 0 g x % 2 ^ 20 = x by rw [hk]; omega,
    show kernelIndex 24 f 0 g x / 2 ^ 20 % 4 = f by rw [hk]; omega,
    show kernelIndex 24 f 0 g x / 2 ^ (20 + 2) = 2 * g by rw [hk]; omega,
    show 2 * g % 2 = 0 by omega, show 2 * g / 2 = g by omega]
  simp only [zero_ne_one, ↓reduceIte, muAt]

/-- The honest `T`: its data in `T`'s layout, with any masks. -/
@[irreducible] def tWords (dt : TData) (masks : ℕ → ℕ → Array K) : Vector K (2 ^ 28) :=
  toWords 28 (tTable 24 dt masks)

/-- `T`'s words are those of `tTable`. -/
theorem tWords_eq (dt : TData) (masks : ℕ → ℕ → Array K) : tWords dt masks = toWords 28 (tTable 24 dt masks) := by
  unfold tWords; rfl

/-- Slot `(f₀, f₁)`'s number. -/
def slotOf (f0 f1 : Bool) : ℕ := (if f0 then 1 else 0) + 2 * (if f1 then 1 else 0)

/-- `T`'s word at `(f₀, f₁, g₃, g₄, b)` (`Claims.tWord`). -/
theorem tWord_tWords (dt : TData) (masks : ℕ → ℕ → Array K) (f0 f1 g3 g4 : Bool) (b : Fin 23 → Bool) :
    Membership.Claims.tWord (tWords dt masks) f0 f1 g3 g4 b =
      let g := cubeIdx b / 2 ^ 20 + 8 * ((if g3 then 1 else 0) + 2 * (if g4 then 1 else 0))
      let x := cubeIdx b % 2 ^ 20
      if slotOf f0 f1 = 3 then muAt masks g x
      else dt.word 24 (slotOf f0 f1) g x + (if slotOf f0 f1 = 1 then 0 else muAt masks g x) := by
  have hb := cubeIdx_lt b
  unfold Membership.Claims.tWord
  rw [tWords_eq, toWords_get]
  simp only
  rw [Membership.Claims.tIndex_eq]
  exact tTable_kernelIndex dt masks (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega)

/-- **A column of the honest `T`**, read on `1, Y², Y, Y³`: its data's limbs as an element, the masks cancelling. -/
theorem tCol_tWords (dt : TData) (masks : ℕ → ℕ → Array K) (g3 g4 : Bool) (b : Fin 23 → Bool) :
    Membership.Claims.tCol (tWords dt masks) g3 g4 b =
      let g := cubeIdx b / 2 ^ 20 + 8 * ((if g3 then 1 else 0) + 2 * (if g4 then 1 else 0))
      let x := cubeIdx b % 2 ^ 20
      E.ofLimbs (dt.word 24 0 g x) (dt.word 24 2 g x) (dt.word 24 1 g x) := by
  unfold Membership.Claims.tCol
  simp only [tWord_tWords, slotOf, Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero, mul_one, zero_add]
  rw [LeanVM.Parameters.ofLimbs_eq, ← ey_eq]
  set μ := muAt masks (cubeIdx b / 2 ^ 20 + 8 * ((if g3 then 1 else 0) + 2 * (if g4 then 1 else 0)))
    (cubeIdx b % 2 ^ 20)
  simp only [show (1 : ℕ) ≠ 3 by omega, show (2 : ℕ) ≠ 3 by omega, show (0 : ℕ) ≠ 3 by omega,
    show (0 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, LeanVM.Parameters.ofK_add]
  have hm := one_add_ey_add_cube
  linear_combination (ofK μ) * hm

/-- The data word of column `k < 3` at coefficient `j < 2^23`. -/
theorem word_col (dt : TData) {k j : ℕ} (hk : k < 3) (hj : j < 2 ^ 23) (f : ℕ) :
    dt.word 24 f (j / 2 ^ 20 + 8 * k) (j % 2 ^ 20) =
      ((dt.columns.getD k #[]).getD (slotLimb f) #[]).getD j 0 := by
  unfold TData.word kernelBits
  rw [ite_eq_left (by omega), show (j / 2 ^ 20 + 8 * k) / 8 = k by omega, show (j / 2 ^ 20 + 8 * k) % 8 = j / 2 ^ 20 by
    omega, show (24 - 4 : ℕ) = 20 from rfl, show j / 2 ^ 20 * 2 ^ 20 + j % 2 ^ 20 = j by omega]

/-- `B₁`'s data word: `b`'s limb at position `0` of group `24`, zero elsewhere. -/
theorem word_b1 (dt : TData) {j : ℕ} (hj : j < 2 ^ 23) (f : ℕ) :
    dt.word 24 f (j / 2 ^ 20 + 8 * 3) (j % 2 ^ 20) = if j = 0 then dt.b1.getD (slotLimb f) 0 else 0 := by
  unfold TData.word
  rw [ite_eq_right (by omega)]
  by_cases h0 : j = 0
  · subst h0; simp
  · rw [ite_eq_right h0, ite_eq_right]
    intro ⟨h1, h2⟩
    omega

/-- A table that is `e` at the first point and zero elsewhere holds the constant `e`. -/
theorem tablePoly_single {m : ℕ} (e : E) :
    tablePoly (fun b : Fin m → Bool ↦ if cubeIdx b = 0 then e else 0) = C e := by
  unfold tablePoly
  rw [Finset.sum_eq_single (fun _ ↦ false)]
  · have h0 : cubeIdx (fun _ : Fin m ↦ false) = 0 := by simp [Base.Ntt.cubeIdx]
    simp [h0]
  · intro b _ hb
    have : cubeIdx b ≠ 0 := by
      intro h0
      apply hb
      rw [← Base.Ntt.bitsOf_cubeIdx b, h0]
      funext k
      simp [Base.Ntt.bitsOf]
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem readT_fst (T : Vector K (2 ^ 28)) :
    (Membership.Claims.readT Membership.F0.wiring T).1 =
      ⟨tablePoly (Membership.Claims.tCol T false false), tablePoly (Membership.Claims.tCol T true false),
        tablePoly (Membership.Claims.tCol T false true), tablePoly (Membership.Claims.tCol T true true)⟩ := rfl

/-- **`T` read on its slots is the second message of its data.** -/
theorem readT_tWords (dt : TData) (masks : ℕ → ℕ → Array K) :
    (Membership.Claims.readT Membership.F0.wiring (tWords dt masks)).1 = msg₂ dt := by
  have hcol : ∀ (k : ℕ) (hk : k < 3) (g3 g4 : Bool), (if g3 then 1 else 0) + 2 * (if g4 then 1 else 0) = k →
      Membership.Claims.tCol (tWords dt masks) g3 g4 = fun b ↦ tCoeff dt k (cubeIdx b) := by
    intro k hk g3 g4 hg
    funext b
    rw [tCol_tWords]
    simp only
    rw [hg, word_col dt hk (cubeIdx_lt b), word_col dt hk (cubeIdx_lt b), word_col dt hk (cubeIdx_lt b)]
    rfl
  have hB : ∀ b : Fin 23 → Bool, Membership.Claims.tCol (tWords dt masks) true true b =
      if cubeIdx b = 0 then tB dt else 0 := by
    intro b
    rw [tCol_tWords]
    simp only [↓reduceIte, show (1 : ℕ) + 2 * 1 = 3 from rfl]
    rw [word_b1 dt (cubeIdx_lt b), word_b1 dt (cubeIdx_lt b), word_b1 dt (cubeIdx_lt b)]
    by_cases h0 : cubeIdx b = 0
    · simp only [h0, ↓reduceIte]; rfl
    · simp only [h0, ↓reduceIte]; rfl
  have hb : Membership.Claims.tCol (tWords dt masks) true true =
      fun b : Fin 23 → Bool ↦ if cubeIdx b = 0 then tB dt else 0 := by
    funext b
    exact hB b
  rw [readT_fst, hcol 0 (by omega) false false rfl, hcol 1 (by omega) true false rfl,
    hcol 2 (by omega) false true rfl, hb, tablePoly_single]
  rfl

end Membership.Completeness

/-- info: 'Membership.Completeness.cells_msg₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.cells_msg₁

/-- info: 'Membership.Completeness.readW_wWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.readW_wWords

/-- info: 'Membership.Completeness.readT_tWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.readT_tWords

end
