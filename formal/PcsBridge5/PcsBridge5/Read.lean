-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M): v5z's committed tables read as `formal/Kc5`'s messages and index.
import PcsBridge5.Basic
import Kc5
import Kc5Circuit.Deployed
import Bridge.Setup

/-!
# The tables, read as `Kc5`'s messages and index

On `P = Kc5Deployed.deployedParams5` (`T' = span(β₀ … β₂₂)`, `n' = 2^23`), over mumbai's `K ⊂ E`:

* **`readW5`**: `W` (`26` variables, the `h, a` layout) holds its data at `h = 1` (coordinate `19`), `a = 0`
  (coordinate `20`), `wData`; the data's last coordinate chooses `ũ` (`0`) or `ṽ` (`1`), each the `K[X]` polynomial
  of its `23` novel-basis coefficients (`tablePoly`);
* **`readT5`**: `T` (`28` variables, the kernel layout) at `a = 0` (coordinate `22`), the limb slots `(f₀, f₁)`
  (coordinates `20`, `21`) read with the fixed weights `1, Y², Y, Y³` (`limbPoly5`), the digit (coordinate `26`) and
  the kind (`27`) choosing `A₀, A₁, B₀, B₁`;
* **`index5`**: the index (`wiringCol5`, `halfCircuit22.wiringTable5`, `24` variables), its last coordinate choosing
  `σ_u` or `σ_v`, each carrying σ on its positions (`hu`, `hv`, from `Bridge.Ntt.tablePoly_coefficients`);
* `idx_insertNth`: an inserted coordinate's index arithmetic (for the extractor's `MaskHA.dataIndex`).
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open Finset Polynomial

namespace PcsBridge5

open LeanVM.Parameters LeanVM.Protocol QuotientSecurity PcsQuotient.Domain
open PcsQuotient (ey)
open V5zCore.Kc5 (Cell)
open Kc5Deployed (deployedParams5)

/-- The deployed parameters. -/

theorem card_R'_P : deployedParams5.R'.card = 2 ^ 22 :=
  Kc5.ofCantor5_card_R' Kc5Circuit.cB 22 (by norm_num) Kc5Deployed.wiring5

theorem card_T'_P : deployedParams5.T'.card = 2 ^ 23 := by
  rw [Kc5.card_T', card_R'_P]; norm_num

/-! ## Index arithmetic -/

theorem testBit_idx' {n : ℕ} (b : Fin n → Bool) (k : ℕ) :
    (Completeness.idx b).testBit k = if h : k < n then b ⟨k, h⟩ else false := by
  split_ifs with h
  · exact Completeness.testBit_idx b ⟨k, h⟩
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Completeness.idx_lt b)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- **A coordinate inserted at `i`**: the index's low `i` bits, then the coordinate, then the high bits. -/
theorem idx_insertNth {m : ℕ} (b : Fin m → Bool) (i : ℕ) (hi : i ≤ m) (x : Bool) :
    Completeness.idx (Fin.insertNth (⟨i, by omega⟩ : Fin (m + 1)) x b) =
      2 ^ i * ((if x then 1 else 0) + 2 * (Completeness.idx b / 2 ^ i)) + Completeness.idx b % 2 ^ i := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [testBit_idx', Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  by_cases hk : k < i
  · rw [ite_eq_left hk, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, testBit_idx',
      dite_eq_left (by omega), dite_eq_left (by omega)]
    have e : (⟨k, by omega⟩ : Fin (m + 1)) = (⟨i, by omega⟩ : Fin (m + 1)).succAbove ⟨k, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hk])]; rfl
    rw [e, Fin.insertNth_apply_succAbove]
  · rw [ite_eq_right hk]
    have e2 : (if x then 1 else 0) + 2 * (Completeness.idx b / 2 ^ i) =
        2 ^ 1 * (Completeness.idx b / 2 ^ i) + (if x then 1 else 0) := by ring
    rw [e2, Nat.testBit_two_pow_mul_add _ (by split_ifs <;> norm_num)]
    by_cases hki : k = i
    · subst hki
      rw [dite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_self]
      have e : (⟨k, by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ := rfl
      rw [Fin.insertNth_apply_same]
      cases x <;> simp
    · rw [ite_eq_right (by omega), Nat.testBit_div_two_pow, testBit_idx']
      by_cases hkm : k < m + 1
      · rw [dite_eq_left hkm, dite_eq_left (by omega)]
        have e : (⟨k, hkm⟩ : Fin (m + 1)) = (⟨i, by omega⟩ : Fin (m + 1)).succAbove ⟨k - 1, by omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
          ext; simp; omega
        rw [e, Fin.insertNth_apply_succAbove]
        congr 2
        omega
      · rw [dite_eq_right hkm, dite_eq_right (by omega)]

/-- **`W`'s data index**: the data word `j` of `W` sits at `MaskHA.dataIndex 26 j`, its bits with `1, 0` inserted
at `19`. -/
theorem idx_wInsert (b : Fin 24 → Bool) :
    Completeness.idx (Fin.insertNth (19 : Fin 26) true (Fin.insertNth (19 : Fin 25) false b)) =
      PcsQuotient5.MaskHA.dataIndex 26 (Completeness.idx b) := by
  have h1 := idx_insertNth b 19 (by norm_num) false
  have h2 := idx_insertNth (Fin.insertNth (⟨19, by norm_num⟩ : Fin 25) false b) 19 (by norm_num) true
  have hd : PcsQuotient5.MaskHA.dataIndex 26 (Completeness.idx b) =
      Completeness.idx b % 524288 + 524288 + Completeness.idx b / 524288 * 2097152 := rfl
  rw [hd]
  simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2
  norm_num at h1 h2
  omega

/-! ## `W` -/

/-- **`W`'s data** (`2^24` words): the table at `h = 1`, `a = 0`. -/
def wData (q : Column 26) (b : Fin 24 → Bool) : K :=
  colK q (Fin.insertNth (19 : Fin 26) true (Fin.insertNth (19 : Fin 25) false b))

/-- `ũ`'s coefficients: the data's first half. -/
def uTab (q : Column 26) (b : Fin 23 → Bool) : K := wData q (Fin.snoc b false)

/-- `ṽ`'s coefficients: the data's second half. -/
def vTab (q : Column 26) (b : Fin 23 → Bool) : K := wData q (Fin.snoc b true)

theorem natDegree_tablePoly_lt_T' (c : (Fin 23 → Bool) → K) : (tablePoly c).natDegree < deployedParams5.T'.card := by
  rw [card_T'_P]; exact natDegree_tablePoly_lt c

/-- **`W` read as `Kc5`'s first message.** -/
noncomputable def readW5 (q : Column 26) : Kc5.Msg₁ deployedParams5 :=
  (⟨⟨tablePoly (uTab q), tablePoly (vTab q)⟩, by
      dsimp only; exact ⟨natDegree_tablePoly_lt_T' (uTab q), natDegree_tablePoly_lt_T' (vTab q)⟩⟩ :
    { g : Kc5.WMsg K // g.u.natDegree < deployedParams5.T'.card ∧ g.v.natDegree < deployedParams5.T'.card })

theorem readW5_u (q : Column 26) : (readW5 q).1.u = tablePoly (uTab q) := by rw [readW5]
theorem readW5_v (q : Column 26) : (readW5 q).1.v = tablePoly (vTab q) := by rw [readW5]

/-- `W`'s data word through the extractor's index. -/
theorem wData_eq (q : Column 26) (b : Fin 24 → Bool) :
    wData q b = q.values.toArray.getD (PcsQuotient5.MaskHA.dataIndex 26 (Completeness.idx b)) 0 := by
  unfold wData colK
  rw [idx_wInsert]

/-! ## `T` -/

/-- `T`'s slot `(f₀, f₁)` at `a = 0`, digit `d`, kind `κ`, on the `23` coefficient coordinates. -/
def tSub (q : Column 28) (f₀ f₁ d κ : Bool) (b : Fin 23 → Bool) : K :=
  colK q (Fin.snoc (Fin.snoc (Fin.insertNth (20 : Fin 26) f₀ (Fin.insertNth (20 : Fin 25) f₁
    (Fin.insertNth (20 : Fin 24) false b))) d) κ)

/-- **A digit's polynomial of a kind**: the four slots on `1, Y², Y, Y³` (slot `(f₀, f₁)` weighs `Y^(2 f₀ + f₁)`). -/
noncomputable def limbPoly5 (q : Column 28) (d κ : Bool) : E[X] :=
  Kc5.mapE (tablePoly (tSub q false false d κ)) + C (ey ^ 2) * Kc5.mapE (tablePoly (tSub q true false d κ)) +
    C ey * Kc5.mapE (tablePoly (tSub q false true d κ)) + C (ey ^ 3) * Kc5.mapE (tablePoly (tSub q true true d κ))

theorem natDegree_mapE_tablePoly_lt (c : (Fin 23 → Bool) → K) :
    (Kc5.mapE (tablePoly c) : E[X]).natDegree < 2 ^ 23 :=
  lt_of_le_of_lt natDegree_map_le (natDegree_tablePoly_lt c)

theorem natDegree_limbPoly5_lt (q : Column 28) (d κ : Bool) : (limbPoly5 q d κ).natDegree < deployedParams5.T'.card := by
  rw [card_T'_P]
  have h := fun c => natDegree_mapE_tablePoly_lt c
  have hC := fun (a : E) (c : (Fin 23 → Bool) → K) =>
    lt_of_le_of_lt (natDegree_C_mul_le a (Kc5.mapE (tablePoly c))) (h c)
  unfold limbPoly5
  exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (lt_of_le_of_lt (natDegree_add_le _ _)
    (max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (h _) (hC _ _))) (hC _ _))) (hC _ _))

/-- **`T` read as `Kc5`'s second message**: `A₀, A₁` the kind `0`'s digits, `B₀, B₁` the kind `1`'s. -/
noncomputable def readT5 (q : Column 28) : Kc5.Msg₂ deployedParams5 E :=
  (⟨⟨limbPoly5 q false false, limbPoly5 q true false, limbPoly5 q false true, limbPoly5 q true true⟩, by
      dsimp only
      exact ⟨natDegree_limbPoly5_lt q false false, natDegree_limbPoly5_lt q true false,
        natDegree_limbPoly5_lt q false true, natDegree_limbPoly5_lt q true true⟩⟩ :
    { R : Kc5.TMsg E // R.A₀.natDegree < deployedParams5.T'.card ∧ R.A₁.natDegree < deployedParams5.T'.card ∧
      R.B₀.natDegree < deployedParams5.T'.card ∧ R.B₁.natDegree < deployedParams5.T'.card })

theorem readT5_A₀ (q : Column 28) : (readT5 q).1.A₀ = limbPoly5 q false false := rfl
theorem readT5_A₁ (q : Column 28) : (readT5 q).1.A₁ = limbPoly5 q true false := rfl
theorem readT5_B₀ (q : Column 28) : (readT5 q).1.B₀ = limbPoly5 q false true := rfl
theorem readT5_B₁ (q : Column 28) : (readT5 q).1.B₁ = limbPoly5 q true true := rfl

/-! ## The index -/

/-- **The index column**: the deployed half circuit's wiring table (`σ_u`'s coefficients, then `σ_v`'s). -/
def wiringCol5 : Column 24 := Bridge.Setup.columnOf 24 halfCircuit22.wiringTable5

/-- `σ_u`'s coefficients: the index's first half. -/
def suTab (b : Fin 23 → Bool) : K := colK wiringCol5 (Fin.snoc b false)

/-- `σ_v`'s coefficients: the index's second half. -/
def svTab (b : Fin 23 → Bool) : K := colK wiringCol5 (Fin.snoc b true)

end PcsBridge5
