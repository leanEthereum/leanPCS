-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Kc5Circuit.Relation

/-!
# v5z's honest cells satisfy every gate, the padded copies and the pins

v5z's prover (`crates/membership/quotient/src/v5z/prover.rs`) takes the circuit's cells (`Circuit.cells` of the
secret's inputs) on the used rows and fills every padding row with `X, Y, C` drawn and `V = Y + C + X C`
(`Randomness::derive`: the words `[x, y, c]`, the cells `[x, y, c, y + c + x c]` as `X, Y, C, V`). `cells5 w pad`
is that, `pad k` the `k`-th padding row's `(X, Y, C)`; `wH5` reads it in `E`.

* `gates_honest5`: every gate holds, the padding rows' included (`padding_sat`);
* `copies_honest5`: the padded wiring keeps the values (a padding cell is fixed; a used cell's successor is a used
  cell of its slot of today's circuit, where the honest cells agree, `Kc3Closed.slot_val`);
* `pins_honest5`: the pins hold the statement's words and the constants;
* `relation_of_honest5`: together with `relation_of_sat5`, the honest cells spell back the secret's statement.
-/

set_option linter.unusedSectionVars false

namespace Kc5Circuit

open PcsQuotient Kc3Closed Kc3Wiring LeanVM.Parameters

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership

/-- **A padding row's gate holds**: `V = Y + C + X C`. -/
theorem padding_sat (x y c : K) : Kc3.gate (ofK x) (ofK y) (ofK c) (ofK (gateK x y c)) = 0 := gate_ofK x y c

/-- A padding row's cell `j` (`X, Y, C, V`) for its words `(X, Y, C)`. -/
def padCell (p : K × K × K) (j : ℕ) : K :=
  if j = 0 then p.1 else if j = 1 then p.2.1 else if j = 2 then p.2.2 else gateK p.1 p.2.1 p.2.2

/-- **The honest cells of v5z**: the circuit's cells on the used rows, padding row `usedR + k` from `pad k`. -/
def cells5 (w : Secret) (pad : ℕ → K × K × K) (c : ℕ) : K :=
  if c < 4 * usedR then ((membership 22).cells (membershipInputs w)).getD c 0
  else padCell (pad (c / 4 - usedR)) (c % 4)

/-- The honest cells in `E`. -/
noncomputable def wH5 (w : Secret) (pad : ℕ → K × K × K) (c : ℕ) : E := ofK (cells5 w pad c)

/-- No random words: today's honest cells with the random rows zero, which agree with v5z's on the used rows. -/
def noRandom : Fin randomWords → K := fun _ => 0

theorem wH5_used (w : Secret) (pad : ℕ → K × K × K) {c : ℕ} (hc : c < 4 * usedR) :
    wH5 w pad c = wH w noRandom c := by
  have hu := usedR_le
  unfold wH5 wH cells5 hArr
  rw [if_pos hc, randomize_getD _ _ _ _ (by rw [cells_size]; omega) (by rw [rows_size]; omega)
    (by rw [rows_size]; norm_num), rows_size, if_neg (by omega)]

theorem wH5_pad (w : Secret) (pad : ℕ → K × K × K) {r j : ℕ} (hr : usedR ≤ r) (hj : j < 4) :
    wH5 w pad (4 * r + j) = ofK (padCell (pad (r - usedR)) j) := by
  unfold wH5 cells5
  rw [if_neg (by omega), show (4 * r + j) / 4 = r by omega, show (4 * r + j) % 4 = j by omega]

/-- **The honest cells hold every gate**, the padding rows' included. -/
theorem gates_honest5 (w : Secret) (pad : ℕ → K × K × K) : GatesIdx (wH5 w pad) := by
  intro r hr
  by_cases hU : r < usedR
  · rw [wH5_used w pad (by omega), wH5_used w pad (by omega), wH5_used w pad (by omega),
      wH5_used w pad (by omega)]
    exact gates_honest w noRandom r hr
  · have e0 := wH5_pad w pad (j := 0) (not_lt.mp hU) (by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, wH5_pad w pad (not_lt.mp hU) (by norm_num : 1 < 4), wH5_pad w pad (not_lt.mp hU) (by norm_num : 2 < 4),
      wH5_pad w pad (not_lt.mp hU) (by norm_num : 3 < 4)]
    simp only [padCell, if_true, show (1 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 0 by norm_num,
      show (2 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, if_false]
    exact padding_sat _ _ _

/-- **The honest cells hold the padded copies.** -/
theorem copies_honest5 (w : Secret) (pad : ℕ → K × K × K) : CopiesP (wH5 w pad) := by
  intro c hc
  by_cases hU : c < 4 * usedR
  · rcases hsl : slotOfCell (membership 22).rows c with _ | a
    · rw [← pslot_used hU] at hsl
      rw [sigP_free hc hsl]
    · obtain ⟨hlt, hsl'⟩ := sigP_used hU hsl
      rw [wH5_used w pad hlt, wH5_used w pad hU, slot_val w noRandom (by have := usedR_le; omega) hsl',
        slot_val w noRandom hc hsl]
  · rw [sigP_fixed (not_lt.mp hU) hc]

/-- **The honest cells hold the pins** of the secret's statement. -/
theorem pins_honest5 (w : Secret) (pad : ℕ → K × K × K) : PinsIdx w.statement (wH5 w pad) := by
  intro k hk
  have hu := usedR_ge
  rw [wH5_used w pad (by omega)]
  exact pins_honest w noRandom k hk

/-- **Completeness of v5z's circuit**: for a secret of `s`, the honest cells hold every gate, the padded copies and
`s`'s pins, for every padding. -/
theorem sat_honest5 {s : Statement} {w : Secret} (h : Relation s w) (pad : ℕ → K × K × K) :
    GatesIdx (wH5 w pad) ∧ CopiesP (wH5 w pad) ∧ PinsIdx s (wH5 w pad) := by
  rw [← show w.statement = s from h]
  exact ⟨gates_honest5 w pad, copies_honest5 w pad, pins_honest5 w pad⟩

end Kc5Circuit
