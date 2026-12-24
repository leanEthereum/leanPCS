module

public import Membership.Zk.Compose.Link.Columns
import Base.Ntt.Novel

/-!
# The reveal step on the Spec prover

The honest prover (`Spec.Membership.proveCellsWith`) reveals `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)` of its
columns (`columnsOf`), the padding rows filled from its padding words (`STREAM_PADDING`: `x, y, c` of row `i` at
words `3i`, `3i + 1`, `3i + 2`, `V = y + c + x c`).

* **`revealedAt_columns`**: those values are `revealedTable` (`Reveal/Table.lean`) on the half domain `T'` with its
  Lagrange basis, the witness tables the columns drawn with no padding;
* **`revealed_uniform`**: for `N ≥ 6` padding rows, off a set of `x`-words of probability at most `|K|^17/|K|^N`,
  and for every `s ∉ K`, the revealed `(X, C, S)` are exactly uniform on `E³` over the padding rows' `c`- and
  `y`-words, whatever the circuit's cells (`revealedUniform_lagrange`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open scoped ENNReal

namespace Membership.Zk.Compose

open LeanVM.Parameters Spec.Membership

/-- Three values as the prover's list. -/
def revealedList (r : E × E × E) : List E := [r.1, r.2.1, r.2.2]

/-- **The revealed values are the tables' on `T'`**: the first three of `revealedAt` on the columns' coefficients
are `revealedTable` with the Lagrange basis of `T'`, the padding cells `t_i`, the columns drawn with no padding as
the witness tables, and the padding words as `x`, `c`, `y`. -/
theorem revealedAt_columns (index : Index) (hh : index.circuit.logRows + 1 ≤ basisSize)
    (hused : index.circuit.usedRows ≤ 2 ^ index.circuit.logRows) (cells padding : Array K) (s : E) :
    (revealedAt index (coefficients (index.vars - 1) 0 (columnsOf index cells padding).1)
        (coefficients (index.vars - 1) 0 (columnsOf index cells padding).2) s).take 3 =
      revealedList (revealedTable (lagrangeW (halfDomain (index.circuit.logRows + 1)))
        (halfDomain (index.circuit.logRows + 1)) s (padPoint index)
        (colFun (index.circuit.logRows + 1) (columnsOf index cells #[]).1)
        (colFun (index.circuit.logRows + 1) (columnsOf index cells #[]).2)
        (padWord padding 0) (padWord padding 2) (padWord padding 1)) := by
  rw [show index.vars - 1 = index.circuit.logRows + 1 from rfl, revealedAt_take index rfl]
  have hu := size_columnsOf_fst hh hused cells padding
  have hv := size_columnsOf_snd hh hused cells padding
  simp only [revealedList, revealedTable, polyOf_eq_interpOn hh _ hu, polyOf_eq_interpOn hh _ hv]
  rw [interpOn_congr _ _ (colFun_columnsOf_fst hh hused cells padding),
    interpOn_congr _ _ (colFun_columnsOf_fst hh hused cells padding),
    interpOn_congr _ _ (colFun_columnsOf_snd hh hused cells padding),
    interpOn_congr _ _ (colFun_columnsOf_snd hh hused cells padding)]

/-- **The padding words of `N` rows** from their `x`, `c`, `y` words: row `i`'s `x, y, c` at words `3i`, `3i + 1`,
`3i + 2`. -/
def paddingOf {N : ℕ} (x c e : Fin N → K) : Array K :=
  Array.ofFn (n := 3 * N) fun k ↦
    if k.val % 3 = 0 then x ⟨k.val / 3, by omega⟩
    else if k.val % 3 = 1 then e ⟨k.val / 3, by omega⟩ else c ⟨k.val / 3, by omega⟩

/-- The words of `paddingOf x c e` for a row are `x`, `e`, `c`. -/
theorem padWord_paddingOf {index : Index} (x c e : PadRow index → K) :
    padWord (paddingOf x c e) 0 = x ∧ padWord (paddingOf x c e) 1 = e ∧ padWord (paddingOf x c e) 2 = c := by
  have h : ∀ (k : ℕ) (i : PadRow index), k < 3 → padWord (paddingOf x c e) k i =
      if k = 0 then x i else if k = 1 then e i else c i := fun k i hk ↦ by
    have hi := i.isLt
    simp only [padWord, paddingOf]
    rw [Base.Novel.getD_ofFn _ (by omega)]
    have h1 : (3 * i.val + k) % 3 = k := by omega
    have h2 : (⟨(3 * i.val + k) / 3, by omega⟩ : PadRow index) = i := Fin.ext (by simp only; omega)
    simp only [h1, h2]
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> rw [h _ i (by norm_num)] <;> simp

/-- **The reveal step on the Spec prover.** For an index whose `N ≥ 6` padding rows fit in `2^logRows`, and any
cells: off a set `Bad` of the padding rows' `x`-words of probability at most `|K|^17/|K|^N`, and for every `s ∉ K`,
the values the prover reveals at `s` (`X`, `C`, `S`: the first three of `revealedAt` on its columns) are exactly
uniform on `E³` over the padding rows' `c`- and `y`-words. -/
theorem revealed_uniform (index : Index) (hh : index.circuit.logRows + 1 ≤ basisSize)
    (hused : index.circuit.usedRows ≤ 2 ^ index.circuit.logRows)
    (hN : 6 ≤ 2 ^ index.circuit.logRows - index.circuit.usedRows) (cells : Array K) :
    (uniformPmf (PadRow index → K)).toOuterMeasure (Bad (padPoint index)) ≤
        (Fintype.card K : ℝ≥0∞) ^ 17 /
          (Fintype.card K : ℝ≥0∞) ^ (2 ^ index.circuit.logRows - index.circuit.usedRows) ∧
      ∀ s : E, s ∉ Set.range (algebraMap K E) → ∀ x ∉ Bad (padPoint index),
        PMF.map (fun ce : (PadRow index → K) × (PadRow index → K) ↦
            (revealedAt index
              (coefficients (index.vars - 1) 0 (columnsOf index cells (paddingOf x ce.1 ce.2)).1)
              (coefficients (index.vars - 1) 0 (columnsOf index cells (paddingOf x ce.1 ce.2)).2) s).take 3)
          (uniformPmf _) = PMF.map revealedList (uniformPmf (E × E × E)) := by
  obtain ⟨hbad, hunif⟩ := revealedUniform_lagrange (addClosed_halfDomain hh) (one_mem_halfDomain (by omega))
    (distinct_padPoint hh hused) (padPoint_mem hh hused) (by simpa using hN)
  refine ⟨by simpa using hbad, fun s hs x hx ↦ ?_⟩
  rw [← hunif s hs x hx (colFun (index.circuit.logRows + 1) (columnsOf index cells #[]).1)
    (colFun (index.circuit.logRows + 1) (columnsOf index cells #[]).2), PMF.map_comp]
  congr 1
  funext ce
  obtain ⟨h0, h1, h2⟩ := padWord_paddingOf x ce.1 ce.2
  rw [Function.comp_apply, revealedAt_columns index hh hused, h0, h1, h2]

/-- info: 'Membership.Zk.Compose.revealedAt_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms revealedAt_columns

/-- info: 'Membership.Zk.Compose.revealed_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms revealed_uniform

end Membership.Zk.Compose

end
