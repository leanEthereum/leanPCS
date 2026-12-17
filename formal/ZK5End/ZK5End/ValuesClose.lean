-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P, `StepReveal`): `ValuesClose εRevealBad` from WP-N's
-- `Zk5Reveal.revealedUniform5_table` on v5z's deployed columns. The cells' sums are
-- `formal/EndToEnd/ZK/PcsGroup1Weights.lean`'s (`nov_coefficients_eval'`, `sq_iterate_pt`, `telescope`) at `2^23`.
import ZK5End.StepRevealMass
import Zk5Reveal.Table
import ZK.PcsGroup1Weights
import ZK.PcsExtract
import Kc5Circuit.Labels

/-!
# `X, C, Y, V` within `εRevealBad` of uniform

`ValuesClose εRevealBad` (`StepRevealMass`): at `s ∉ K`, over the padding rows' words, the prover's four revealed
values `X, C, Y, V` take every value with at least `1 − |K|^11/|K|^padRows` times its uniform mass.

* **The values are the columns' interpolants** (`valuesAt5_fst`, `novSum_coefficients`): `valuesAt5`'s novel-basis
  evaluation (`ũ`'s even and odd coefficients at `w₁(s) … w₂₂(s)`) is `Σ_{i < 2^23} u_i Λ_i(z)` at `z = s, s + 1`,
  `u_i` the column's value at `T'`'s point `B(i)`, `Λ_i(z) = Π_{b < 23} (1 + w_b(z) + B(⌊i/2^b⌋))`, so
  (`interp_eq`) Zk5Reveal's `interp Lw Tp` over `T' = {B(i) : i < 2^23} = span(β₀ … β₂₂)` with the weights
  `Lw (B(i)) = Λ_i`. These are the Lagrange weights of `T'`: `Λ_i(z) (z + B(i)) = w₂₃(z)` (`lam23_mul`), the same
  for every `i`, so they meet `LagrangeAt` with `κ = w₂₃(s)` (`lagrangeAt_Lw`; `w₂₃(s + 1) = w₂₃(s)`, and
  `w₂₃(s) ∉ K` for `s ∉ K`).
* **The padding rows** (`cells_u`, `cells_v`): padding row `k` (row `usedRows + k`) holds its `X, C` at
  `ũ`'s points `B(2r), B(2r) + 1` and its `Y, V` at `ṽ`'s, `r = usedRows + k`; every other cell is the witness's
  (`u0`, `v0`: the cells with the padding rows' words zero). So the revealed values are Zk5Reveal's
  `revealedTable` (`revealed_eq`) with the `x`-words `X`, the `c`-words `C`, the `e`-words `Y`.
* **The probability** (`valuesClose_of`): the words uniform (`prEvent_wordsDist_ge`), `revealedUniform5_table`
  makes the values exactly uniform off `Bad`, of mass at most `|K|^11/|K|^padRows`.

**The one hypothesis** (`PadFits`): `usedRows + padRows ≤ 2^22` for the deployed circuit, i.e.
`Kc5Circuit.usedR ≤ V5zCore.usedRows = 3,878,615` (`padFits_iff`): the circuit's used rows leave the
`padRows = 315,689` padding rows inside `2^22`. It is proved in the kernel: `Kc5Circuit.usedR_eq_count`
(`usedR = 3,878,615`, a structural count), which `ZK5End/RowCount.lean` uses for `valuesClose_closed` and
`zeroKnowledge_plain_closed`.
-/

set_option linter.unusedSectionVars false

namespace V5z.Values

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain PcsQuotient5 V5zCore
open QuotientSecurity (sq_iterate_add)
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (eDist cwDist c64 prEvent_cwDist prEvent_eDist prEvent_mapM_const)
open Finset
open scoped ENNReal

noncomputable section

/-- `w₁ = X² + X`. -/
local notation "sq" => QuotientSecurity.sq

/-! ### The values as novel-basis sums -/

/-- A column's novel-basis polynomial (`2^23` coefficients) at `x`. -/
def novSum (C : Array K) (x : E) : E :=
  ∑ i ∈ range (2 ^ 23), ofK (C.getD i 0) * ∏ k ∈ range 23, (if i.testBit k then sq^[k] x else 1)

/-- The digits `valuesAt5` folds a column's halves with: `w₁(s) … w₂₂(s)`. -/
def digs (s : E) : List E := ((digitsOf s 23).take 23).drop 1

theorem digs_length (s : E) : (digs s).length = 22 := by
  simp [digs, E2ECompleteness.Pcs.H.digitsOf_eq']

theorem digs_getD (s : E) {k : ℕ} (hk : k < 22) : (digs s).getD k 0 = sq^[k + 1] s := by
  unfold digs
  rw [E2ECompleteness.Pcs.H.digitsOf_eq', List.getD_eq_getElem?_getD]
  simp only [List.getElem?_drop, List.getElem?_take, List.getElem?_map, List.getElem?_range,
    show 1 + k < 23 by omega, show 1 + k < 24 by omega, if_true, Option.map_some, Option.getD_some]
  rw [Nat.add_comm]

theorem sq_add_one (s : E) : sq (s + 1) = sq s := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  unfold QuotientSecurity.sq
  linear_combination (s + 1) * h2

theorem sq_iter_add_one (s : E) (k : ℕ) : sq^[k + 1] (s + 1) = sq^[k + 1] s := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sq_add_one]

/-- The novel-basis sum split on its lowest coordinate, the higher digits those of `s`. -/
theorem novSum_split (C : Array K) (s x : E) (hx : ∀ k, sq^[k + 1] x = sq^[k + 1] s) :
    novSum C x = ∑ i ∈ range (2 ^ 22), (ofK (C.getD (2 * i) 0) + ofK (C.getD (2 * i + 1) 0) * x) *
      ∏ k ∈ range 22, (if i.testBit k then sq^[k + 1] s else 1) := by
  unfold novSum
  rw [show (2 : ℕ) ^ 23 = 2 ^ (22 + 1) from rfl,
    PcsQuotient.EndToEnd.Group1.sum_split_one 22 (fun i ↦ ofK (C.getD i 0)) (fun k ↦ sq^[k] x)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Function.iterate_zero, id, hx]

theorem pair_eq (C : Array K) (s : E) :
    novelEval C 0 2 (digs s) + s * novelEval C 1 2 (digs s) = novSum C s ∧
      novelEval C 0 2 (digs s) + (s + 1) * novelEval C 1 2 (digs s) = novSum C (s + 1) := by
  have hp : ∀ i : ℕ, ∏ k ∈ range (digs s).length, (if i.testBit k then (digs s).getD k 0 else 1) =
      ∏ k ∈ range 22, (if i.testBit k then sq^[k + 1] s else 1) := fun i ↦ by
    rw [digs_length]
    exact prod_congr rfl fun k hk ↦ by rw [digs_getD s (mem_range.1 hk)]
  simp only [E2ECompleteness.Pcs.H.novelEval_eq_sum]
  simp only [hp]
  rw [digs_length, novSum_split C s s fun _ ↦ rfl, novSum_split C s (s + 1) (sq_iter_add_one s)]
  simp only [zero_add, mul_sum, ← sum_add_distrib]
  constructor
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [add_comm 1 (2 * i)]; ring
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [add_comm 1 (2 * i)]; ring

/-- **`valuesAt5`'s values** at the deployed circuit: the columns' novel-basis sums at `s` and `s + 1`. -/
theorem valuesAt5_fst (uC vC : Array K) (s : E) :
    (valuesAt5 V5z.circuit5 uC vC s).1 =
      ![novSum uC s, novSum uC (s + 1), novSum vC s, novSum vC (s + 1)] := by
  have e : (valuesAt5 V5z.circuit5 uC vC s).1 =
      ![novelEval uC 0 2 (digs s) + s * novelEval uC 1 2 (digs s),
        novelEval uC 0 2 (digs s) + (s + 1) * novelEval uC 1 2 (digs s),
        novelEval vC 0 2 (digs s) + s * novelEval vC 1 2 (digs s),
        novelEval vC 0 2 (digs s) + (s + 1) * novelEval vC 1 2 (digs s)] := rfl
  rw [e, (pair_eq uC s).1, (pair_eq uC s).2, (pair_eq vC s).1, (pair_eq vC s).2]

theorem valuesAt5_0 (uC vC : Array K) (s : E) : (valuesAt5 V5z.circuit5 uC vC s).1 0 = novSum uC s :=
  (show (valuesAt5 V5z.circuit5 uC vC s).1 0 = novelEval uC 0 2 (digs s) + s * novelEval uC 1 2 (digs s)
    from rfl).trans (pair_eq uC s).1

theorem valuesAt5_1 (uC vC : Array K) (s : E) : (valuesAt5 V5z.circuit5 uC vC s).1 1 = novSum uC (s + 1) :=
  (show (valuesAt5 V5z.circuit5 uC vC s).1 1 = novelEval uC 0 2 (digs s) + (s + 1) * novelEval uC 1 2 (digs s)
    from rfl).trans (pair_eq uC s).2

theorem valuesAt5_2 (uC vC : Array K) (s : E) : (valuesAt5 V5z.circuit5 uC vC s).1 2 = novSum vC s :=
  (show (valuesAt5 V5z.circuit5 uC vC s).1 2 = novelEval vC 0 2 (digs s) + s * novelEval vC 1 2 (digs s)
    from rfl).trans (pair_eq vC s).1

theorem valuesAt5_3 (uC vC : Array K) (s : E) : (valuesAt5 V5z.circuit5 uC vC s).1 3 = novSum vC (s + 1) :=
  (show (valuesAt5 V5z.circuit5 uC vC s).1 3 = novelEval vC 0 2 (digs s) + (s + 1) * novelEval vC 1 2 (digs s)
    from rfl).trans (pair_eq vC s).2

/-! ### The novel-basis sums as sums over `T'` -/

open PcsQuotient.EndToEnd.Group1 (pt)

/-- **The weight of `T'`'s point `B(i)` at `x`**: `Π_{b < 23} (1 + w_b(x) + B(⌊i/2^b⌋))`. -/
def lam23 (x : E) (i : ℕ) : E := ∏ b ∈ range 23, (1 + sq^[b] x + pt (i / 2 ^ b))

/-- **A column's polynomial is the cells' weighted sum**, its coefficients `coefficients 23 0 A`. -/
theorem novSum_coefficients (A : Array K) (hA : A.size = 2 ^ 23) (x : E) :
    novSum (coefficients 23 0 A) x = ∑ i ∈ range (2 ^ 23), ofK (A.getD i 0) * lam23 x i := by
  have h := PcsQuotient.EndToEnd.Group1.nov_coefficients_eval' 23 (by norm_num) A hA x
  rw [E2ECompleteness.Pcs.H.nov_eval] at h
  exact h

/-- **`Λ_i(x) (x + B(i)) = w₂₃(x)`**: the Lagrange weights of `T'`. -/
theorem lam23_mul (x : E) {i : ℕ} (hi : i < 2 ^ 23) : lam23 x i * (x + pt i) = sq^[23] x := by
  have hi24 : i < 2 ^ 24 := by omega
  have hf : ∀ b ∈ range 23, 1 + sq^[b] x + pt (i / 2 ^ b) = 1 + sq^[b] (x + pt i) := fun b hb ↦ by
    rw [sq_iterate_add, PcsQuotient.EndToEnd.Group1.sq_iterate_pt hi24 (by have := mem_range.1 hb; omega),
      add_assoc]
  rw [lam23, prod_congr rfl hf, PcsQuotient.EndToEnd.Group1.telescope, sq_iterate_add,
    PcsQuotient.EndToEnd.Group1.sq_iterate_pt hi24 (by norm_num), Nat.div_eq_of_lt hi,
    PcsQuotient.EndToEnd.Group1.pt_zero, add_zero]

/-- **`T' = span(β₀ … β₂₂)`**, by number: `{B(i) : i < 2^23}`. -/
def Tp : Finset K := (range (2 ^ 23)).image point

theorem point_inj23 {i j : ℕ} (hi : i < 2 ^ 23) (hj : j < 2 ^ 23) (h : point i = point j) : i = j :=
  Kc5Circuit.point_injOn (by omega) (by omega) h

open Classical in
/-- The number of a point of `T'` (`0` off `T'`). -/
def idxOf (y : K) : ℕ := if h : ∃ i, i < 2 ^ 23 ∧ point i = y then h.choose else 0

theorem idxOf_point {i : ℕ} (hi : i < 2 ^ 23) : idxOf (point i) = i := by
  have h : ∃ j, j < 2 ^ 23 ∧ point j = point i := ⟨i, hi, rfl⟩
  unfold idxOf
  rw [dif_pos h]
  exact point_inj23 h.choose_spec.1 hi h.choose_spec.2

/-- **The weights over `T'`**: `Lw (B(i)) = Λ_i`. -/
def Lw (y : K) (x : E) : E := lam23 x (idxOf y)

/-- **The interpolant over `T'`** with the weights `Lw`, by number. -/
theorem interp_eq (u : K → K) (x : E) :
    Zk5Reveal.interp Lw Tp u x = ∑ i ∈ range (2 ^ 23), ofK (u (point i)) * lam23 x i := by
  unfold Zk5Reveal.interp Tp
  rw [sum_image fun i hi j hj h ↦ point_inj23 (mem_range.1 hi) (mem_range.1 hj) h]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Lw, idxOf_point (mem_range.1 hi)]
  rfl

/-! ### The padding rows -/

/-- **The fit**: the deployed circuit's used rows and the `padRows` padding rows within `2^22` rows. -/
def PadFits : Prop := V5z.circuit5.usedRows + padRows ≤ 2 ^ 22

/-- `PadFits` is `usedR ≤ 3,878,615`. -/
theorem circuit5_eq : V5z.circuit5 = HalfCircuit.of (PcsQuotient.membership 22) := rfl

theorem usedRows_of (c : Circuit) : (HalfCircuit.of c).usedRows = c.usedRows := rfl

theorem circuit5_usedRows : V5z.circuit5.usedRows = Kc5Circuit.usedR := by
  rw [circuit5_eq, usedRows_of, Kc5Circuit.usedRows_eq]

theorem padFits_iff : PadFits ↔ Kc5Circuit.usedR ≤ V5zCore.usedRows := by
  unfold PadFits
  rw [circuit5_usedRows, padRows_eq]
  unfold V5zCore.usedRows
  omega

/-- Padding row `k`'s point in `ũ`, `ṽ`: `B(2 (usedRows + k))` (its `X`, `Y` cells; its `C`, `V` at `+ 1`). -/
def tPad (k : Fin padRows) : K := point (2 * (V5z.circuit5.usedRows + k))

theorem tPad_succ (k : Fin padRows) : tPad k + 1 = point (2 * (V5z.circuit5.usedRows + k) + 1) :=
  (Kc5Circuit.point_two_mul_add_one _).symm

theorem distinct_tPad (hfit : PadFits) : Zk5Reveal.Distinct tPad := by
  unfold PadFits at hfit
  refine ⟨fun a b h ↦ Fin.ext ?_, fun a b h ↦ ?_⟩
  · have := point_inj23 (by have := a.isLt; omega) (by have := b.isLt; omega) h
    omega
  · rw [tPad_succ] at h
    have := point_inj23 (by have := a.isLt; omega) (by have := b.isLt; omega) h
    omega

theorem tPad_mem (hfit : PadFits) (k : Fin padRows) : tPad k ∈ Tp ∧ tPad k + 1 ∈ Tp := by
  unfold PadFits at hfit
  have := k.isLt
  refine ⟨mem_image.2 ⟨_, mem_range.2 (by omega), rfl⟩, ?_⟩
  rw [tPad_succ]
  exact mem_image.2 ⟨_, mem_range.2 (by omega), rfl⟩

/-- A padding row's cell `j` (`X, Y, C, V`) from its words, as `padCells` writes it. -/
def padWord (p : K × K × K) (j : ℕ) : K :=
  let (x, y, cc) := p
  match j with
  | 0 => x
  | 1 => y
  | 2 => cc
  | _ => y + cc + x * cc

theorem padWord_0 (p : K × K × K) : padWord p 0 = p.1 := by obtain ⟨a, b, c⟩ := p; rfl
theorem padWord_1 (p : K × K × K) : padWord p 1 = p.2.1 := by obtain ⟨a, b, c⟩ := p; rfl
theorem padWord_2 (p : K × K × K) : padWord p 2 = p.2.2 := by obtain ⟨a, b, c⟩ := p; rfl
theorem padWord_3 (p : K × K × K) : padWord p 3 = p.2.1 + p.2.2 + p.1 * p.2.2 := by obtain ⟨a, b, c⟩ := p; rfl

theorem padCells_getD (c : HalfCircuit) (cells₀ : Array K) (coins : RunCoins) {i : ℕ} (hi : i < cells₀.size) :
    (padCells c cells₀ coins).getD i 0 =
      if c.usedRows ≤ i / 4 then padWord (coins.pad (i / 4 - c.usedRows)) (i % 4) else cells₀.getD i 0 := by
  unfold padCells
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hi]
  rfl

/-- No padding words. -/
def zeroRun : RunCoins := ⟨fun _ ↦ (0, 0, 0), fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ ↦ 0⟩

/-- **The witness's part of `ũ`**: the cells with no padding words, at `T'`'s points. -/
def u0 (cells₀ : Array K) (y : K) : K := (padCells V5z.circuit5 cells₀ zeroRun).getD (2 * idxOf y) 0

/-- The witness's part of `ṽ`. -/
def v0 (cells₀ : Array K) (y : K) : K := (padCells V5z.circuit5 cells₀ zeroRun).getD (2 * idxOf y + 1) 0

/-- The `x`-, `y`- and `c`-words of the padding. -/
def xs (p : Fin padRows → K × K × K) (k : Fin padRows) : K := (p k).1
def ys (p : Fin padRows → K × K × K) (k : Fin padRows) : K := (p k).2.1
def cs (p : Fin padRows → K × K × K) (k : Fin padRows) : K := (p k).2.2

/-- A cell of a row that is no padding row of the coins: the zero padding's. -/
theorem cell_off (cells₀ : Array K) (p : Fin padRows → K × K × K) (mW mT) {n : ℕ} (hn : n < cells₀.size)
    (hR : ¬ (V5z.circuit5.usedRows ≤ n / 4 ∧ n / 4 - V5z.circuit5.usedRows < padRows)) :
    (padCells V5z.circuit5 cells₀ (RunCoins.ofCoins5 ⟨p, mW, mT⟩)).getD n 0 =
      (padCells V5z.circuit5 cells₀ zeroRun).getD n 0 := by
  rw [padCells_getD _ _ _ hn, padCells_getD _ _ _ hn]
  split_ifs with h
  · have hk : ¬ (n / 4 - V5z.circuit5.usedRows < padRows) := fun h' ↦ hR ⟨h, h'⟩
    simp only [RunCoins.ofCoins5, dif_neg hk, zeroRun]
  · rfl

theorem point_ne_tPad (hfit : PadFits) {i : ℕ} (hi : i < 2 ^ 23)
    (hR : ¬ (V5z.circuit5.usedRows ≤ i / 2 ∧ i / 2 - V5z.circuit5.usedRows < padRows)) :
    (∀ k, tPad k ≠ point i) ∧ ∀ k, tPad k + 1 ≠ point i := by
  unfold PadFits at hfit
  refine ⟨fun k h ↦ hR ?_, fun k h ↦ hR ?_⟩
  · have := point_inj23 (by have := k.isLt; omega) hi h
    have := k.isLt
    omega
  · rw [tPad_succ] at h
    have := point_inj23 (by have := k.isLt; omega) hi h
    have := k.isLt
    omega

/-- **`ũ`'s values**: the padding rows' `X` at `B(2r)`, `C` at `B(2r) + 1`, the witness's elsewhere. -/
theorem cells_u (hfit : PadFits) (cells₀ : Array K) (hsz : cells₀.size = 2 ^ 24) (p : Fin padRows → K × K × K)
    (mW mT) {i : ℕ} (hi : i < 2 ^ 23) :
    (padCells V5z.circuit5 cells₀ (RunCoins.ofCoins5 ⟨p, mW, mT⟩)).getD (2 * i) 0 =
      Zk5Reveal.fill tPad (u0 cells₀) (xs p) (cs p) (point i) := by
  have hD := distinct_tPad hfit
  have hn : 2 * i < cells₀.size := by rw [hsz]; omega
  have h4 : 2 * i / 4 = i / 2 := by omega
  by_cases hR : V5z.circuit5.usedRows ≤ i / 2 ∧ i / 2 - V5z.circuit5.usedRows < padRows
  · set k : Fin padRows := ⟨i / 2 - V5z.circuit5.usedRows, hR.2⟩
    have hk : V5z.circuit5.usedRows + (k : ℕ) = i / 2 := by simp only [k]; omega
    rw [padCells_getD _ _ _ hn, h4, if_pos hR.1]
    simp only [RunCoins.ofCoins5, dif_pos hR.2]
    rcases Nat.mod_two_eq_zero_or_one i with he | he
    · have hp : point i = tPad k := by unfold tPad; rw [hk, show 2 * (i / 2) = i by omega]
      rw [hp, Zk5Reveal.fill_at hD, show 2 * i % 4 = 0 by omega, padWord_0]
      rfl
    · have hp : point i = tPad k + 1 := by rw [tPad_succ, hk, show 2 * (i / 2) + 1 = i by omega]
      rw [hp, Zk5Reveal.fill_at_succ hD, show 2 * i % 4 = 2 by omega, padWord_2]
      rfl
  · obtain ⟨h1, h2⟩ := point_ne_tPad hfit hi hR
    rw [Zk5Reveal.fill_off _ _ _ h1 h2, u0, idxOf_point hi]
    exact cell_off cells₀ p mW mT hn (by rw [h4]; exact hR)

/-- **`ṽ`'s values**: the padding rows' `Y` at `B(2r)`, `V = Y + C + X C` at `B(2r) + 1`, the witness's elsewhere. -/
theorem cells_v (hfit : PadFits) (cells₀ : Array K) (hsz : cells₀.size = 2 ^ 24) (p : Fin padRows → K × K × K)
    (mW mT) {i : ℕ} (hi : i < 2 ^ 23) :
    (padCells V5z.circuit5 cells₀ (RunCoins.ofCoins5 ⟨p, mW, mT⟩)).getD (2 * i + 1) 0 =
      Zk5Reveal.fill tPad (v0 cells₀) (ys p) (fun k ↦ ys p k + cs p k + xs p k * cs p k) (point i) := by
  have hD := distinct_tPad hfit
  have hn : 2 * i + 1 < cells₀.size := by rw [hsz]; omega
  have h4 : (2 * i + 1) / 4 = i / 2 := by omega
  by_cases hR : V5z.circuit5.usedRows ≤ i / 2 ∧ i / 2 - V5z.circuit5.usedRows < padRows
  · set k : Fin padRows := ⟨i / 2 - V5z.circuit5.usedRows, hR.2⟩
    have hk : V5z.circuit5.usedRows + (k : ℕ) = i / 2 := by simp only [k]; omega
    rw [padCells_getD _ _ _ hn, h4, if_pos hR.1]
    simp only [RunCoins.ofCoins5, dif_pos hR.2]
    rcases Nat.mod_two_eq_zero_or_one i with he | he
    · have hp : point i = tPad k := by unfold tPad; rw [hk, show 2 * (i / 2) = i by omega]
      rw [hp, Zk5Reveal.fill_at hD, show (2 * i + 1) % 4 = 1 by omega, padWord_1]
      rfl
    · have hp : point i = tPad k + 1 := by rw [tPad_succ, hk, show 2 * (i / 2) + 1 = i by omega]
      rw [hp, Zk5Reveal.fill_at_succ hD, show (2 * i + 1) % 4 = 3 by omega, padWord_3]
      rfl
  · obtain ⟨h1, h2⟩ := point_ne_tPad hfit hi hR
    rw [Zk5Reveal.fill_off _ _ _ h1 h2, v0, idxOf_point hi]
    exact cell_off cells₀ p mW mT hn (by rw [h4]; exact hR)

/-! ### The revealed values are `revealedTable` -/

theorem cells5_eq (w : Secret) : V5z.cells5 w = (PcsQuotient.membership 22).cells (membershipInputs w) := rfl

theorem cells5_size (w : Secret) : (V5z.cells5 w).size = 2 ^ 24 := by
  rw [cells5_eq, Kc3Closed.cells_size]
  norm_num

/-- The column array of `padCells`' even (`e = 0`) or odd (`e = 1`) cells. -/
theorem ofFn_getD (cells : Array K) (e : ℕ) {i : ℕ} (hi : i < 2 ^ 23) :
    (Array.ofFn (n := 2 ^ 23) fun j ↦ cells.getD (2 * j.val + e) 0).getD i 0 = cells.getD (2 * i + e) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hi]
  rfl

/-- **The revealed values are `revealedTable`** over `T'` with the weights `Lw`, the padding rows' `x`-words `X`,
`c`-words `C`, `e`-words `Y`, and the witness's tables `u0`, `v0`. -/
theorem revealed_eq (hfit : PadFits) (stmt : Statement) (w : Secret) (p : Fin padRows → K × K × K) (mW mT)
    (s : E) :
    (revG5 stmt w ⟨p, mW, mT⟩ (.value 0 s), revG5 stmt w ⟨p, mW, mT⟩ (.value 1 s),
      revG5 stmt w ⟨p, mW, mT⟩ (.value 2 s), revG5 stmt w ⟨p, mW, mT⟩ (.value 3 s)) =
      Zk5Reveal.revealedTable Lw Tp s tPad (u0 (V5z.cells5 w)) (v0 (V5z.cells5 w)) (xs p) (cs p) (ys p) := by
  set cells := padCells V5z.circuit5 (V5z.cells5 w) (RunCoins.ofCoins5 ⟨p, mW, mT⟩)
  set Au : Array K := Array.ofFn (n := 2 ^ 23) fun j ↦ cells.getD (2 * j.val + 0) 0
  set Av : Array K := Array.ofFn (n := 2 ^ 23) fun j ↦ cells.getD (2 * j.val + 1) 0
  have hcols : colsOf V5z.circuit5 (V5z.cells5 w) (RunCoins.ofCoins5 ⟨p, mW, mT⟩) =
      (coefficients 23 0 Au, coefficients 23 0 Av) := by
    unfold colsOf columnCoeffs
    rw [cellVars_circuit5]
    rfl
  have hv : ∀ j, revG5 stmt w ⟨p, mW, mT⟩ (.value j s) =
      (valuesAt5 V5z.circuit5 (coefficients 23 0 Au) (coefficients 23 0 Av) s).1 j := fun j ↦ by
    show (valuesAt5 V5z.circuit5 (colsOf V5z.circuit5 (V5z.cells5 w) (RunCoins.ofCoins5 ⟨p, mW, mT⟩)).1
      (colsOf V5z.circuit5 (V5z.cells5 w) (RunCoins.ofCoins5 ⟨p, mW, mT⟩)).2 s).1 j = _
    rw [hcols]
  have hAu : Au.size = 2 ^ 23 := Array.size_ofFn
  have hAv : Av.size = 2 ^ 23 := Array.size_ofFn
  have hU : ∀ z, novSum (coefficients 23 0 Au) z =
      Zk5Reveal.interp Lw Tp (Zk5Reveal.fill tPad (u0 (V5z.cells5 w)) (xs p) (cs p)) z := fun z ↦ by
    rw [novSum_coefficients Au hAu, interp_eq]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [ofFn_getD cells 0 (mem_range.1 hi), add_zero,
      cells_u hfit _ (cells5_size w) p mW mT (mem_range.1 hi)]
  have hV : ∀ z, novSum (coefficients 23 0 Av) z =
      Zk5Reveal.interp Lw Tp
        (Zk5Reveal.fill tPad (v0 (V5z.cells5 w)) (ys p) fun k ↦ ys p k + cs p k + xs p k * cs p k) z := fun z ↦ by
    rw [novSum_coefficients Av hAv, interp_eq]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [ofFn_getD cells 1 (mem_range.1 hi), cells_v hfit _ (cells5_size w) p mW mT (mem_range.1 hi)]
  have h0 : revG5 stmt w ⟨p, mW, mT⟩ (.value 0 s) = novSum (coefficients 23 0 Au) s := by
    rw [hv, valuesAt5_0]
  have h1 : revG5 stmt w ⟨p, mW, mT⟩ (.value 1 s) = novSum (coefficients 23 0 Au) (s + 1) := by
    rw [hv, valuesAt5_1]
  have h2 : revG5 stmt w ⟨p, mW, mT⟩ (.value 2 s) = novSum (coefficients 23 0 Av) s := by
    rw [hv, valuesAt5_2]
  have h3 : revG5 stmt w ⟨p, mW, mT⟩ (.value 3 s) = novSum (coefficients 23 0 Av) (s + 1) := by
    rw [hv, valuesAt5_3]
  rw [h0, h1, h2, h3, hU, hU, hV, hV]
  unfold Zk5Reveal.revealedTable
  rfl

/-! ### The weights meet `LagrangeAt` -/

theorem sq_iterate_notMem {s : E} (hs : s ∉ Set.range (algebraMap K E)) :
    ∀ n, sq^[n] s ∉ Set.range (algebraMap K E)
  | 0 => hs
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have h := Zk5Reveal.sigma_notMem (sq_iterate_notMem hs n)
    unfold QuotientSecurity.sq
    rwa [pow_two] at h

theorem sq_iterate_one : ∀ n, sq^[n + 1] (1 : E) = 0
  | 0 => PcsQuotient.EndToEnd.Group1.sq_one
  | n + 1 => by
    rw [Function.iterate_succ_apply', sq_iterate_one n]
    exact PcsQuotient.EndToEnd.Group1.sq_zero

/-- **The weights `Lw` are `T'`'s Lagrange weights** at `s` and `s + 1`, `κ = w₂₃(s)`. -/
theorem lagrangeAt_Lw (hfit : PadFits) {s : E} (hs : s ∉ Set.range (algebraMap K E)) :
    Zk5Reveal.LagrangeAt Lw (sq^[23] s) s tPad := by
  refine ⟨fun h0 ↦ sq_iterate_notMem hs 23 ⟨0, by rw [map_zero, h0]⟩, ?_⟩
  intro k q z hq hz
  unfold PadFits at hfit
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < 2 ^ 23 ∧ point j = q := by
    have := k.isLt
    rcases hq with rfl | rfl
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, (tPad_succ k).symm⟩
  rw [Lw, idxOf_point hj]
  have hm := lam23_mul z hj
  rcases hz with rfl | rfl
  · exact hm
  · rw [show sq^[23] s = sq^[23] (s + 1) by
      rw [sq_iterate_add, sq_iterate_one 22, add_zero]]
    exact hm

/-! ### The probability -/

theorem card_K' : Nat.card K = 2 ^ 64 := by
  have h := BF64.card_bf64
  rw [← Nat.card_eq_fintype_card] at h
  exact h

theorem card_E' : Nat.card E = 2 ^ 192 := by
  rw [Nat.card_eq_fintype_card]
  convert card_E

theorem card_words (n : ℕ) : ((Fintype.card (Fin n → K) : ℕ) : ℝ≥0∞) = (2 ^ 64) ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_eq_nat_card, card_K']
  norm_num

theorem c64_eq : c64 = (2 ^ 64)⁻¹ := by
  unfold c64
  norm_num

theorem c64_eq' : c64 = 2⁻¹ ^ 64 := by
  rw [c64_eq, ENNReal.inv_pow]

/-- **The words are uniform**: each `n`-word has mass at least `|K|^-n` (exactly). -/
theorem prEvent_wordsDist_ge (n : ℕ) (f : Fin n → K) :
    (Fintype.card (Fin n → K) : ℝ≥0∞)⁻¹ ≤ Pr{let y ← wordsDist n}[y = f] := by
  classical
  have hw : wordsDist n = ((List.range n).mapM fun _ ↦ cwDist) >>= fun w ↦
      pure (fun j : Fin n ↦ K.ofLane (w.getD j.val 0)) := by
    simp only [wordsDist, V5z.sampleWords, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure, cwDist]
  set w₀ : List UInt64 := List.ofFn fun j : Fin n ↦ (f j).lane
  have hlen : w₀.length = n := List.length_ofFn
  have hg : (fun j : Fin n ↦ K.ofLane (w₀.getD j.val 0)) = f := by
    funext j
    simp [w₀, List.getD_eq_getElem?_getD]
  rw [hw, prEvent_bind_eq_tsum]
  refine le_trans ?_ (ENNReal.le_tsum w₀)
  rw [hg, V5z.prEvent_pure_ite, if_pos rfl, mul_one,
    prEvent_mapM_const cwDist (List.range n) w₀ (by rw [hlen, List.length_range])]
  have hm : (w₀.map fun r ↦ Pr{let y ← cwDist}[y = r]) = List.replicate n c64 := by
    simp only [prEvent_cwDist, List.map_const', hlen]
  rw [hm, List.prod_replicate, c64_eq, card_words, ENNReal.inv_pow]

/-- The uniform mass of a finite type, as `ℝ≥0∞`. -/
theorem uniform_apply {α : Type} [Fintype α] [Nonempty α] (a : α) :
    PMF.uniformOfFintype α a = (Fintype.card α : ℝ≥0∞)⁻¹ := PMF.uniformOfFintype_apply a

theorem card_E4 : ((Fintype.card (E × E × E × E) : ℕ) : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ 192) ^ 4 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_eq_nat_card, card_E']
  push_cast
  ring

/-- The four uniform values' mass. -/
theorem prod_eDist (v : Fin 4 → E) :
    ∏ j, Pr{let y ← eDist}[y = v j] = (Fintype.card (E × E × E × E) : ℝ≥0∞)⁻¹ := by
  have h : ∀ a : ℝ≥0∞, (a ^ 64 * (a ^ 64 * a ^ 64)) ^ 4 = (a ^ 192) ^ 4 := fun a ↦ by ring
  rw [Finset.prod_congr rfl (fun j _ ↦ prEvent_eDist (v j)), prod_const, card_univ, Fintype.card_fin, card_E4,
    c64_eq', h, ENNReal.inv_pow, ENNReal.inv_pow]

theorem padRows_ge : 6 ≤ Fintype.card (Fin padRows) := by
  rw [Fintype.card_fin, padRows_eq]; norm_num

/-- **`ValuesClose εRevealBad`** for the deployed circuit, given `PadFits`. -/
theorem valuesClose_of (hfit : PadFits) : ValuesClose εRevealBad := by
  classical
  intro stmt w _ s hs mW mT v
  set N := padRows
  set ι := Fin N
  set u : ℝ≥0∞ := (Fintype.card (ι → K) : ℝ≥0∞)⁻¹
  set e4 : ℝ≥0∞ := (Fintype.card (E × E × E × E) : ℝ≥0∞)⁻¹
  set vt : E × E × E × E := (v 0, v 1, v 2, v 3)
  set F : (ι → K) → (ι → K) × (ι → K) → E × E × E × E := fun x ce ↦
    Zk5Reveal.revealedTable Lw Tp s tPad (u0 (V5z.cells5 w)) (v0 (V5z.cells5 w)) x ce.1 ce.2
  obtain ⟨hbad, hunif⟩ := Zk5Reveal.revealedUniform5_table (E := E) (distinct_tPad hfit) (tPad_mem hfit) padRows_ge
  have hL := lagrangeAt_Lw hfit hs
  -- the event, as the revealed table
  have hev : ∀ x y c : ι → K,
      (revG5 stmt w ⟨fun k ↦ (x k, y k, c k), mW, mT⟩ (.value 0 s) = v 0 ∧
        revG5 stmt w ⟨fun k ↦ (x k, y k, c k), mW, mT⟩ (.value 1 s) = v 1 ∧
        revG5 stmt w ⟨fun k ↦ (x k, y k, c k), mW, mT⟩ (.value 2 s) = v 2 ∧
        revG5 stmt w ⟨fun k ↦ (x k, y k, c k), mW, mT⟩ (.value 3 s) = v 3) ↔ F x (c, y) = vt := by
    intro x y c
    have h : F x (c, y) = (revG5 stmt w ⟨fun k ↦ (x k, y k, c k), mW, mT⟩ (.value 0 s),
        revG5 stmt w ⟨fun k ↦ (x k, y k, c k), mW, mT⟩ (.value 1 s),
        revG5 stmt w ⟨fun k ↦ (x k, y k, c k), mW, mT⟩ (.value 2 s),
        revG5 stmt w ⟨fun k ↦ (x k, y k, c k), mW, mT⟩ (.value 3 s)) :=
      (revealed_eq hfit stmt w (fun k ↦ (x k, y k, c k)) mW mT s).symm
    rw [h]
    simp only [vt, Prod.mk.injEq]
  -- off `Bad`, the inner mass is uniform
  have hin : ∀ x ∉ Zk5Reveal.Bad tPad,
      ∑' y, u * ∑' c, u * (if F x (c, y) = vt then (1 : ℝ≥0∞) else 0) = e4 := by
    intro x hx
    have hm : (PMF.map (F x) (PMF.uniformOfFintype ((ι → K) × (ι → K)))) vt =
        PMF.uniformOfFintype (E × E × E × E) vt := by
      rw [hunif s hs Lw _ hL x hx (u0 (V5z.cells5 w)) (v0 (V5z.cells5 w))]
    rw [PMF.map_apply, uniform_apply] at hm
    refine Eq.trans ?_ hm
    simp only [uniform_apply]
    have huu : ((Fintype.card ((ι → K) × (ι → K)) : ℝ≥0∞))⁻¹ = u * u := by
      rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
        (Or.inl (ENNReal.natCast_ne_top _))]
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun y ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun c ↦ ?_
    rw [huu]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring
  -- the probability as a sum
  have hpr : Pr{let p ← padDist}[revG5 stmt w ⟨p, mW, mT⟩ (.value 0 s) = v 0 ∧
      revG5 stmt w ⟨p, mW, mT⟩ (.value 1 s) = v 1 ∧ revG5 stmt w ⟨p, mW, mT⟩ (.value 2 s) = v 2 ∧
      revG5 stmt w ⟨p, mW, mT⟩ (.value 3 s) = v 3] =
      ∑' x, Pr{let z ← wordsDist N}[z = x] * ∑' y, Pr{let z ← wordsDist N}[z = y] *
        ∑' c, Pr{let z ← wordsDist N}[z = c] * (if F x (c, y) = vt then 1 else 0) := by
    unfold padDist
    simp only [prEvent_bind_eq_tsum, V5z.prEvent_pure_ite, hev]
    rfl
  rw [hpr]
  -- each word's mass at least `u`
  have hge := prEvent_wordsDist_ge N
  have hlow : ∑' x, u * (if x ∈ Zk5Reveal.Bad tPad then 0 else e4) ≤
      ∑' x, Pr{let z ← wordsDist N}[z = x] * ∑' y, Pr{let z ← wordsDist N}[z = y] *
        ∑' c, Pr{let z ← wordsDist N}[z = c] * (if F x (c, y) = vt then 1 else 0) := by
    refine ENNReal.tsum_le_tsum fun x ↦ mul_le_mul' (hge x) ?_
    split_ifs with hx
    · exact zero_le
    · rw [← hin x hx]
      exact ENNReal.tsum_le_tsum fun y ↦ mul_le_mul' (hge y)
        (ENNReal.tsum_le_tsum fun c ↦ mul_le_mul' (hge c) le_rfl)
  refine le_trans ?_ hlow
  -- the good `x`-words' mass
  set U := PMF.uniformOfFintype (ι → K)
  have hgood : ∑' x, u * (if x ∈ Zk5Reveal.Bad tPad then 0 else e4) =
      e4 * U.toOuterMeasure (Zk5Reveal.Bad tPad)ᶜ := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ Zk5Reveal.Bad tPad
    · rw [if_pos hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), mul_zero, mul_zero]
    · rw [if_neg hx, Set.indicator_of_mem (Set.mem_compl hx), uniform_apply, mul_comm]
  have hcompl : U.toOuterMeasure (Zk5Reveal.Bad tPad)ᶜ = 1 - U.toOuterMeasure (Zk5Reveal.Bad tPad) := by
    have hsum : U.toOuterMeasure (Zk5Reveal.Bad tPad)ᶜ + U.toOuterMeasure (Zk5Reveal.Bad tPad) = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
      simp only [Set.indicator_compl_add_self_apply]
      exact U.tsum_coe
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_of_le_of_eq le_add_self hsum)) hsum
  have hδ : U.toOuterMeasure (Zk5Reveal.Bad tPad) ≤ εRevealBad := by
    refine hbad.trans (le_of_eq ?_)
    unfold εRevealBad
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, card_K', Nat.cast_pow, Nat.cast_ofNat]
  rw [hgood, hcompl, prod_eDist, mul_comm]
  exact mul_le_mul' le_rfl (tsub_le_tsub_left hδ 1)

/-- **`ValuesClose εRevealBad`**, given that the deployed circuit uses at most `3,878,615` rows. -/
theorem valuesClose (h : Kc5Circuit.usedR ≤ V5zCore.usedRows) : ValuesClose εRevealBad :=
  valuesClose_of (padFits_iff.2 h)

/-- **v5z is zero knowledge over plain WHIR**, `StepReveal`'s parts with `ValuesClose` discharged: within
`[εMerkle QpW Q + εBad + εSinK] + [εMerkle QpT Q + εBad + εSinK] + [εRevealBad + εph]`, given `usedR ≤ 3,878,615`
(`PadFits`), `StepW`, `StepT`, the masks' uniformity (`MaskWUniform`, `MaskTUniform`) and `PhaseGood5`. -/
theorem zeroKnowledge_plain_values {QpW QpT : ℕ} {εph : ℝ≥0∞} {GW GT : List E → Prop}
    (hU : Kc5Circuit.usedR ≤ V5zCore.usedRows)
    (hWs : StepW fun Q ↦ εMerkle QpW Q + εBad + εSinK) (hTs : StepT fun Q ↦ εMerkle QpT Q + εBad + εSinK)
    (hW : MaskWUniform GW) (hT : MaskTUniform GT) (hp : PhaseGood5 εph (Good5 GW GT)) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ (εMerkle QpW Q + εBad + εSinK) + (εMerkle QpT Q + εBad + εSinK) + (εRevealBad + εph)) :=
  zeroKnowledge_plain_parts hWs hTs hW hT (valuesClose hU) hp

end

end V5z.Values
