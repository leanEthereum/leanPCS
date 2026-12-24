-- New here: the prover's rows are the Keccak-f block's matrices' rows.
module

public import Pi1.Complete.Core.Flock.Term.Marginal
public import Pi1.Complete.Core.Flock.Term.Ring
public import KeccakVmProofs.KeccakFlock.Block

/-!
# The prover's rows are the block's

The honest prover's rows (`Spec.Pi1.FlockBlock.rowForm`, as lists: `rowA`, `rowB`) are, as multisets of positions,
the rows of the Keccak-f block's matrices `KeccakFlock.matA`, `matB` (`KeccakFlock.row`): `rowA_perm`, `rowB_perm`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Finset

/-! ## The constants -/

theorem source_getD (l : ℕ) (hl : l < 25) :
    Keccak.source[l]! = (Base.Keccak.piInv l, Keccak.rho (Base.Keccak.piInv l)) := by
  revert l
  decide +kernel

theorem rho_eq (i : ℕ) (hi : i < 25) : Keccak.rho i = Base.Keccak.rho i := by
  revert i
  decide +kernel

theorem piInv_lt (l : ℕ) (hl : l < 25) : Base.Keccak.piInv l < 25 := by
  revert l
  decide +kernel

/-- `stateWord (j - 1) l` is `stWord j l` for `j ≤ 24`. -/
theorem stateWord_eq (j l : ℕ) (hj : j ≤ 24) :
    Keccak.stateWord ((j : Int) - 1) l = KeccakFlock.stWord j l := by
  unfold Keccak.stateWord KeccakFlock.stWord KeccakFlock.portWord KeccakFlock.aWord Keccak.portWord Keccak.roleC
    Keccak.roleX Keccak.rounds
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp
  · by_cases h24 : j = 24
    · subst h24; simp
    · have h1 : ¬((j : Int) - 1 < 0) := by omega
      have h2 : ((j : Int) - 1).toNat = j - 1 := by omega
      rw [ite_eq_right h1, h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem stWord_lt (j l : ℕ) (hl : l < 25) (hj : j ≤ 24) : KeccakFlock.stWord j l < 2048 := by
  unfold KeccakFlock.stWord KeccakFlock.portWord KeccakFlock.aWord
  split_ifs <;> omega

/-- The shifted low bit of `w` is `1` exactly when its bit `i` is set. -/
theorem shift_and_one_iff (w : UInt64) (i : ℕ) (hi : i < 64) :
    (w >>> i.toUInt64 &&& 1 = 1) ↔ w.toBitVec.getLsbD i = true := by
  have := bitE_eq_cellBit w i hi
  unfold bitE Lv42.Protocol.cellBit at this
  constructor
  · intro h
    rw [ite_eq_left h] at this
    by_contra h'
    rw [K.toBitVec] at this
    simp only at this
    rw [ite_eq_right h'] at this
    exact one_ne_zero this
  · intro h
    by_contra h'
    rw [ite_eq_right h', K.toBitVec] at this
    simp only at this
    rw [ite_eq_left h] at this
    exact zero_ne_one this

theorem range5 : List.range 5 = [0, 1, 2, 3, 4] := by decide

/-- **`b[l][z]`'s slots are the block's `bForm`.** -/
theorem bSlots_eq (j l z : ℕ) (hj : j ≤ 24) (hl : l < 25) :
    FlockBlock.bSlots j l z = (KeccakFlock.bForm j l z).map Fin.val := by
  have hs := piInv_lt l hl
  have hm : ∀ a, (a + 64 - Base.Keccak.rho (Base.Keccak.piInv l)) % 64 < 64 := fun _ ↦ Nat.mod_lt _ (by norm_num)
  unfold FlockBlock.bSlots KeccakFlock.bForm
  rw [source_getD l hl, rho_eq _ hs]
  simp only [range5, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  have hp : ∀ lane bit, lane < 25 → bit < 64 →
      (KeccakFlock.pos (KeccakFlock.stWord j lane) bit).val = 64 * Keccak.stateWord ((j : Int) - 1) lane + bit :=
    fun lane bit hlane hbit ↦ by
      rw [KeccakFlock.pos_val (stWord_lt j lane hlane hj) hbit, stateWord_eq j lane hj]; ring
  simp (disch := first | omega | exact Nat.mod_lt _ (by norm_num)) only [hp]
  norm_num

theorem tWord_lt (j l : ℕ) (hj : j ≤ 23) (hl : l < 25) : KeccakFlock.tWord j l < 2048 := by
  unfold KeccakFlock.tWord; omega

/-- **A lin-id row** (`stateForm`, with its constant) **is the block's `linForm`.** -/
theorem stateForm_list (j l z : ℕ) (hj : j ≤ 23) (hl : l < 25) (hz : z < 64) :
    (FlockBlock.stateForm j l z).columns ++ (if (FlockBlock.stateForm j l z).one then [Keccak.constantColumn] else []) =
      (KeccakFlock.linForm j l z).map Fin.val := by
  unfold FlockBlock.stateForm KeccakFlock.linForm
  rw [List.map_append, List.map_cons, ← bSlots_eq j l z (by omega) hl, KeccakFlock.pos_val (tWord_lt j l hj hl) hz,
    List.append_assoc, List.singleton_append]
  congr 2
  · unfold Keccak.tWord KeccakFlock.tWord; ring
  · have hrc : ((Keccak.rc j >>> z.toUInt64 &&& 1) == 1) = KeccakFlock.rcBit j z := by
      unfold KeccakFlock.rcBit Keccak.rc
      have := shift_and_one_iff (keccakRC.getD j 0) z hz
      by_cases h : (keccakRC.getD j 0).toBitVec.getLsbD z = true
      · rw [h, beq_iff_eq.mpr (this.mpr h)]
      · rw [Bool.eq_false_of_ne_true h, beq_eq_false_iff_ne.mpr (fun h' ↦ h (this.mp h'))]
    simp only [hrc]
    by_cases hl0 : l = 0 <;> by_cases hb : KeccakFlock.rcBit j z = true <;>
      simp [hl0, hb, KeccakFlock.cpos_val, Keccak.constantColumn, Keccak.portWord, Keccak.roleY]

/-! ## The rows -/

theorem itePos {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : ite c a b = a := by simp [h]

theorem iteNeg {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : ite c a b = b := by simp [h]

theorem pos_val' (w z : ℕ) (hw : w < 2048) (hz : z < 64) : (KeccakFlock.pos w z).val = 64 * w + z := by
  rw [KeccakFlock.pos_val hw hz]; ring

/-- Closes one side of a row's comparison. -/
macro "rows_close" : tactic => `(tactic| first
  | (rw [bSlots_eq _ _ _ (by omega) (by omega)]
     have hc : Keccak.constantColumn = 64 := rfl
     simp only [List.map_cons, KeccakFlock.cpos_val, hc]
     exact List.perm_append_singleton _ _)
  | (rw [show ∀ (L : List ℕ), L ++ (if false = true then [Keccak.constantColumn] else []) = L from
        fun _ ↦ List.append_nil _, bSlots_eq _ _ _ (by omega) (by omega)])
  | (apply List.Perm.of_eq; rw [show Keccak.rounds - 1 = 23 from rfl]
     exact stateForm_list _ _ _ (by omega) (by omega) (by omega))
  | (apply List.Perm.of_eq; exact stateForm_list _ _ _ (by omega) (by omega) (by omega))
  | (apply List.Perm.of_eq
     simp (disch := omega) only [FlockBlock.Form.constant, FlockBlock.Form.empty, Bool.false_eq_true, ↓reduceIte,
       List.append_nil, List.nil_append, List.map_nil, List.map_cons, KeccakFlock.cpos_val, pos_val',
       Keccak.constantColumn, Keccak.portWord, Keccak.roleY, KeccakFlock.portWord, List.cons.injEq, and_true]
     try omega))

set_option hygiene false in
/-- The rows at position `s`, unfolded at word `w = s / 64` and bit `z = s % 64`, the block's constants named. -/
local macro "rows_unfold" : tactic => `(tactic| (
  have hw : s / 64 < 2048 := by omega
  have hz : s % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hsd : s = 64 * (s / 64) + s % 64 := (Nat.div_add_mod s 64).symm
  unfold rowA rowB FlockBlock.rowForm KeccakFlock.row KeccakFlock.rowW KeccakFlock.portRow KeccakFlock.roundRow
  have k1 : Keccak.quads = 32 := rfl
  have k2 : Keccak.roleX = 0 := rfl
  have k3 : Keccak.roleY = 1 := rfl
  have k4 : Keccak.roleC = 2 := rfl
  have k5 : Keccak.roleV = 3 := rfl
  have k6 : Keccak.lanes = 25 := rfl
  have k7 : Keccak.xQuad = 25 := rfl
  have k8 : Keccak.rounds = 24 := rfl
  generalize s / 64 = w at *
  generalize s % 64 = z at *))

/-- The prover's row `s` in the port region (words below `128`, `KeccakFlock.portRow`), as the block's. -/
theorem rows_perm_port (s : ℕ) (hs : s < 2 ^ 17) (hw1 : s / 64 < 128) :
    (rowA s).Perm ((KeccakFlock.row ⟨s, hs⟩).1.map Fin.val) ∧
      (rowB s).Perm ((KeccakFlock.row ⟨s, hs⟩).2.map Fin.val) := by
  rows_unfold
  rcases (show w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 by omega) with hr | hr | hr | hr <;>
  rcases (show w / 4 < 25 ∨ w / 4 = 25 ∨ 25 < w / 4 by omega) with hq1 | hq1 | hq1 <;>
  rcases (show z = 0 ∨ z = 1 ∨ 2 ≤ z by omega) with hz1 | hz1 | hz1 <;>
  simp (disch := omega) only [itePos, iteNeg] <;>
  refine ⟨?_, ?_⟩ <;> rows_close

/-- The prover's row `s` in a round's run (words `128` to `1663`, `KeccakFlock.roundRow`) at a product (lane field
below `25`), as the block's. -/
theorem rows_perm_product (s : ℕ) (hs : s < 2 ^ 17) (hw1 : 128 ≤ s / 64) (hw2 : s / 64 < 1664)
    (ho : s / 64 % 64 < 25) :
    (rowA s).Perm ((KeccakFlock.row ⟨s, hs⟩).1.map Fin.val) ∧
      (rowB s).Perm ((KeccakFlock.row ⟨s, hs⟩).2.map Fin.val) := by
  rows_unfold
  simp (disch := omega) only [itePos, iteNeg]
  refine ⟨?_, ?_⟩ <;> rows_close

/-- The prover's row `s` in a round's run at a state (lane field `32` to `56`), as the block's. -/
theorem rows_perm_state (s : ℕ) (hs : s < 2 ^ 17) (hw1 : 128 ≤ s / 64) (hw2 : s / 64 < 1664)
    (ho : 32 ≤ s / 64 % 64 ∧ s / 64 % 64 < 57) :
    (rowA s).Perm ((KeccakFlock.row ⟨s, hs⟩).1.map Fin.val) ∧
      (rowB s).Perm ((KeccakFlock.row ⟨s, hs⟩).2.map Fin.val) := by
  rows_unfold
  rcases (show w / 64 - 2 + 1 < 24 ∨ 24 ≤ w / 64 - 2 + 1 by omega) with hj | hj <;>
  simp (disch := omega) only [itePos, iteNeg] <;>
  refine ⟨?_, ?_⟩ <;> rows_close

/-- The prover's row `s` in a round's run at an empty lane field (`25` to `31`, or from `57`), as the block's. -/
theorem rows_perm_gap (s : ℕ) (hs : s < 2 ^ 17) (hw1 : 128 ≤ s / 64) (hw2 : s / 64 < 1664)
    (ho : (25 ≤ s / 64 % 64 ∧ s / 64 % 64 < 32) ∨ 57 ≤ s / 64 % 64) :
    (rowA s).Perm ((KeccakFlock.row ⟨s, hs⟩).1.map Fin.val) ∧
      (rowB s).Perm ((KeccakFlock.row ⟨s, hs⟩).2.map Fin.val) := by
  rows_unfold
  rcases ho with ho | ho <;>
  rcases (show w / 64 - 2 + 1 < 24 ∨ 24 ≤ w / 64 - 2 + 1 by omega) with hj | hj <;>
  simp (disch := omega) only [itePos, iteNeg] <;>
  refine ⟨?_, ?_⟩ <;> rows_close

/-- The prover's row `s` past the rounds' runs (words from `1664`, empty), as the block's. -/
theorem rows_perm_empty (s : ℕ) (hs : s < 2 ^ 17) (hw1 : 1664 ≤ s / 64) :
    (rowA s).Perm ((KeccakFlock.row ⟨s, hs⟩).1.map Fin.val) ∧
      (rowB s).Perm ((KeccakFlock.row ⟨s, hs⟩).2.map Fin.val) := by
  rows_unfold
  simp (disch := omega) only [itePos, iteNeg]
  refine ⟨?_, ?_⟩ <;> rows_close

/-- **The prover's row `s`, left and right, as the block's.** -/
theorem rows_perm (s : ℕ) (hs : s < 2 ^ 17) :
    (rowA s).Perm ((KeccakFlock.row ⟨s, hs⟩).1.map Fin.val) ∧
      (rowB s).Perm ((KeccakFlock.row ⟨s, hs⟩).2.map Fin.val) := by
  rcases (show s / 64 < 128 ∨ (128 ≤ s / 64 ∧ s / 64 < 1664) ∨ 1664 ≤ s / 64 by omega) with h | ⟨h1, h2⟩ | h
  · exact rows_perm_port s hs h
  · rcases (show s / 64 % 64 < 25 ∨ (32 ≤ s / 64 % 64 ∧ s / 64 % 64 < 57) ∨
        ((25 ≤ s / 64 % 64 ∧ s / 64 % 64 < 32) ∨ 57 ≤ s / 64 % 64) by omega) with ho | ho | ho
    · exact rows_perm_product s hs h1 h2 ho
    · exact rows_perm_state s hs h1 h2 ho
    · exact rows_perm_gap s hs h1 h2 ho
  · exact rows_perm_empty s hs h

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.rows_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.rows_perm
