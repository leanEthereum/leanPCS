-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Mldsa.Circuit.Gb
public import Mldsa.Bits.Gadgets

/-!
# The ML-DSA circuit's builder: satisfying valuations

The semantics of the circuit's builder (`Spec.Mldsa.Circuit.Gb`, `GbM`) that the soundness proof composes: a
valuation `val : Src → K` of the sources **satisfies** a builder state `g` (`GSat val g`) when

- it reads the constants as themselves: `val .zero = 0`, `val .one = 1`, `val .three = three` (the field element
  `x + 1`, `Spec.Membership.three`);
- every row of `g` holds its gate: row `8 + i` (`g.rows[i]`, the rows from the anchors on) reads
  `V = Y + C + X·C` (`gateV`);
- every equality asserted (`g.equal`, `assert_eq`) holds.

A free cell `.free` is unconstrained. Bits need no clause of their own: a bit's row `(r, r, r)` gives `v = v + v + v²`,
so `v² = v` in characteristic two (`Mldsa.Link.spec_bit`).

**Extensions** (`Ext g g'`): `g'`'s rows, bit rows and equalities have `g`'s as prefixes, and `g'.ok` implies `g.ok`
(an assertion that failed stays failed). Every gadget extends its state, and a valuation satisfying an extension
satisfies the original (`GSat.of_ext`): what a gadget's rows force stays forced.

This is the target of the wiring's side of the proof (cells satisfying v5p's relation on the finished circuit give a
valuation satisfying every row and asserted equality of the builder's last state).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Link

open Spec.Field Spec.Membership Spec.Mldsa.Circuit

/-- The gate's value `V = Y + C + X·C` of a row under `val`. -/
def gateV (val : Src → K) (r : Row) : K := Mldsa.Bits.gate (val r.x) (val r.y) (val r.c)

/-- **`val` satisfies `g`'s rows**: the constants zero and one read as `0` and `1`, and row `publicRows + i` (the `i`-th
row of `g`) holds its gate's value. The rows alone, `Mldsa.Shake.Sat` (`RSat` of `g` is `Sat` of
`Mldsa.Circuit`'s `gTr g`): what the bit gadgets need. -/
structure RSat (val : Src → K) (g : Gb) : Prop where
  /-- The constant zero reads `0`. -/
  zero : val .zero = 0
  /-- The constant one reads `1`. -/
  one : val .one = 1
  /-- Every row from the anchors on holds its gate. -/
  rows : ∀ i < g.rows.size, val (.row (publicRows + i)) = gateV val (g.rows.getD i idle)

/-- **`val` satisfies `g`**: the constants read as `0`, `1`, `x + 1`; row `publicRows + i` (the `i`-th row of `g`)
holds its gate's value; every asserted equality holds. -/
structure GSat (val : Src → K) (g : Gb) : Prop extends RSat val g where
  /-- The constant three reads `x + 1` (`Spec.Membership.three`, `K.ofBits 3`). -/
  three : val .three = Spec.Membership.three
  /-- Every asserted equality holds. -/
  equal : ∀ p ∈ g.equal, val p.1 = val p.2

/-- **`g'` extends `g`**: its rows, bit rows and equalities have `g`'s as prefixes, and an assertion failed in `g`
stays failed. -/
structure Ext (g g' : Gb) : Prop where
  /-- `g`'s rows come first. -/
  rows : g.rows.toList <+: g'.rows.toList
  /-- `g`'s bit rows come first. -/
  bitRows : g.bitRows.toList <+: g'.bitRows.toList
  /-- `g`'s equalities come first. -/
  equal : g.equal.toList <+: g'.equal.toList
  /-- `ok` only goes from `true` to `false`. -/
  ok : g'.ok = true → g.ok = true

/-- A state extends itself. -/
theorem Ext.refl (g : Gb) : Ext g g :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, id⟩

/-- Extensions compose. -/
theorem Ext.trans {g g' g'' : Gb} (h : Ext g g') (h' : Ext g' g'') : Ext g g'' :=
  ⟨h.rows.trans h'.rows, h.bitRows.trans h'.bitRows, h.equal.trans h'.equal, fun ho => h.ok (h'.ok ho)⟩

/-- An array whose list has `a`'s as a prefix agrees with `a` below `a.size`. -/
theorem getD_of_prefix {α : Type} {a b : Array α} (h : a.toList <+: b.toList) {i : Nat} (hi : i < a.size)
    (d : α) : b.getD i d = a.getD i d := by
  obtain ⟨t, ht⟩ := h
  have hb : b = a ++ t.toArray := Array.ext' (by rw [Array.toList_append, ht, List.toList_toArray])
  subst hb
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_left hi]

/-- An extension has at least the rows. -/
theorem Ext.size_le {g g' : Gb} (h : Ext g g') : g.rows.size ≤ g'.rows.size := by
  have := h.rows.length_le
  simpa using this

/-- An extension keeps the rows. -/
theorem Ext.getD {g g' : Gb} (h : Ext g g') {i : Nat} (hi : i < g.rows.size) :
    g'.rows.getD i idle = g.rows.getD i idle :=
  getD_of_prefix h.rows hi idle

/-- A valuation satisfying an extension's rows satisfies the original's. -/
theorem RSat.of_ext {val : Src → K} {g g' : Gb} (h : Ext g g') (hv : RSat val g') : RSat val g where
  zero := hv.zero
  one := hv.one
  rows i hi := by rw [hv.rows i (Nat.lt_of_lt_of_le hi h.size_le), h.getD hi]

/-- **A valuation satisfying an extension satisfies the original.** -/
theorem GSat.of_ext {val : Src → K} {g g' : Gb} (h : Ext g g') (hv : GSat val g') : GSat val g where
  toRSat := hv.toRSat.of_ext h
  three := hv.three
  equal p hp := hv.equal p (by
    rw [← Array.mem_toList_iff] at hp ⊢
    exact h.equal.subset hp)

/-- Row `r ≥ publicRows` of `g`, by its index. -/
theorem RSat.row {val : Src → K} {g : Gb} (hv : RSat val g) {r : Nat} (h8 : publicRows ≤ r)
    (hr : r < publicRows + g.rows.size) : val (.row r) = gateV val (g.rows.getD (r - publicRows) idle) := by
  have := hv.rows (r - publicRows) (by omega)
  rwa [Nat.add_sub_cancel' h8] at this

end Mldsa.Link

end
