-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Bits.Decompose
public import Mldsa.Bits.Range
public import Mldsa.Bits.Weighted

/-!
# The circuit's three bit sections, on cells

The statements the composition uses, for cells (over any field of characteristic two: `K`, or `E` for an extracted
witness) of the sections "z: range, exponent", "h: weight" and "w: decompose, UseHint" of
`crates/mldsa/circuit/src/circuit.rs`. Every input cell is a bit row (`x² = x`), so the cells are `bitF` of `Bool`s
(`exists_bools_of_isBit`); the exponent integers' relations, which `int_from_bits` and the NTT give
(`Mldsa.Run.Inputs`), are taken in the form `weightedSum weights bits + offset ≡ …`:

- `z_section`: the 20 bits of a coefficient of `z` spell `z = val v − (γ1 − β − 1)` with `|z| < γ1 − β`, and its
  exponent `Σ 2^k v_k + q − (γ1 − β − 1)` is `z + q`;
- `h_section`: the hint bits' exponent `Σ h_i` plus 7 bits' equal to `ω = 75` mod `2^64 − 1` (the order of `g`), with
  at most `2^64 − 129` hint bits (the circuit has 2048), means at most `ω` hints;
- `w_section`: for each `w` the coefficient's exponent is congruent to mod `q`, `Decompose(w) = (r1, e − γ2)` and the
  four output bits spell `UseHint(h, w)`.
-/

@[expose] public section

namespace Mldsa.Bits

open LeanPCS.Spec.Mldsa.Fips204 (decompose useHint)

variable {F : Type*} [Field F] [CharP F 2]

omit [CharP F 2] in
/-- Cells all bit rows are `bitF` of `Bool`s, of their length. -/
theorem bools_of_bitRows (xs : List F) (h : ∀ x ∈ xs, x * x = x) : ∃ bs : List Bool, xs = bs.map bitF :=
  exists_bools_of_isBit xs fun x hx ↦ isBit_of_mul_self (h x hx)

/-- **z's range on cells**: 20 bit cells with `gt_const(v, 2 (γ1 − β − 1))` asserted zero are bits `v` with
`|val v − (γ1 − β − 1)| < γ1 − β`, and the coefficient's exponent `Σ 2^k v_k + q − (γ1 − β − 1)` is
`(val v − (γ1 − β − 1)) + q`. -/
theorem z_section (vc : List F) (hb : ∀ x ∈ vc, x * x = x) (hv : vc.length = 20)
    (hover : gtConstG vc (2 * zmax) = 0) :
    ∃ v : List Bool, vc = v.map bitF ∧ v.length = 20 ∧ |(val v : ℤ) - zmax| < gamma1 - beta ∧
      weightedSum (pow2Weights 1 20) v + (q - zmax) = ((val v : ℤ) - zmax) + q := by
  obtain ⟨v, rfl⟩ := bools_of_bitRows vc hb
  rw [List.length_map] at hv
  refine ⟨v, rfl, hv, z_sound v hv hover, ?_⟩
  rw [← hv, weightedSum_pow2, one_mul, add_sub_assoc', sub_add_eq_add_sub]

omit [CharP F 2] in
/-- **The hints' weight on cells**: hint bit cells `hc` and 7 bit cells `dc` whose exponents
`Σ h_i + Σ 2^k d_k` equal `ω = 75` mod `2^64 − 1` (the order of `g`) are bits with at most `ω` set, given at most
`2^64 − 129` hint cells (the circuit has 2048). -/
theorem h_section (hc dc : List F) (hb : ∀ x ∈ hc ++ dc, x * x = x) (hd : dc.length = 7)
    (hn : hc.length + 128 ≤ 2 ^ 64 - 1) :
    ∃ hs d : List Bool, hc = hs.map bitF ∧ dc = d.map bitF ∧
      (weightedSum (List.replicate hs.length 1) hs + weightedSum (pow2Weights 1 7) d ≡ 75 [ZMOD 2 ^ 64 - 1] →
        hs.count true ≤ 75) := by
  obtain ⟨hs, rfl⟩ := bools_of_bitRows hc fun x hx ↦ hb x (List.mem_append_left _ hx)
  obtain ⟨d, rfl⟩ := bools_of_bitRows dc fun x hx ↦ hb x (List.mem_append_right _ hx)
  rw [List.length_map] at hd hn
  refine ⟨hs, d, rfl, rfl, fun hsum ↦ ?_⟩
  rw [weightedSum_ones, ← hd, weightedSum_pow2, one_mul] at hsum
  have hc := List.count_le_length (a := true) (l := hs)
  have hv := val_lt d
  rw [hd, show (2 : ℕ) ^ 7 = 128 from rfl] at hv
  rw [show (2 : ℕ) ^ 64 - 1 = 18446744073709551615 from rfl] at hn
  unfold Int.ModEq at hsum
  rw [show (2 : ℤ) ^ 64 - 1 = 18446744073709551615 from rfl] at hsum
  omega

/-- **w's decomposition and UseHint on cells**: a hint bit cell `hcell`, 4 bit cells `r1c` and 19 bit cells `ec`
with `gt_const(e, 2γ2)` and `andn(any e, any r1)` asserted zero are bits `h`, `r1`, `e` such that, for every `w` the
coefficient's exponent `int_from_bits(r1 ‖ e, 2γ2 · 2^k ‖ 2^k, q − γ2)` is congruent to mod `q`,
`Decompose(w) = (r1, e − γ2)` and the circuit's four output bits are `UseHint(h, w)`'s. -/
theorem w_section (hcell : F) (r1c ec : List F) (hb : ∀ x ∈ hcell :: (r1c ++ ec), x * x = x)
    (hr1 : r1c.length = 4) (he : ec.length = 19) (hover : gtConstG ec 523776 = 0)
    (hbad : andnG (anyG ec) (anyG r1c) = 0) :
    ∃ (h : Bool) (r1 e : List Bool), hcell = bitF h ∧ r1c = r1.map bitF ∧ ec = e.map bitF ∧
      ∀ w : ℤ, weightedSum (pow2Weights (2 * 261888) 4 ++ pow2Weights 1 19) (r1 ++ e) + (q - gamma2) ≡ w [ZMOD q] →
        decompose w = ((val r1 : ℤ), (val e : ℤ) - gamma2) ∧
          useHintBitsG hcell (gtConstG ec 261888) r1c = (bitsOf (useHint h w).toNat 4).map bitF := by
  obtain ⟨h, rfl⟩ := (isBit_of_mul_self (hb hcell List.mem_cons_self)).exists_bool
  obtain ⟨r1, rfl⟩ := bools_of_bitRows r1c fun x hx ↦ hb x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
  obtain ⟨e, rfl⟩ := bools_of_bitRows ec fun x hx ↦ hb x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  rw [List.length_map] at hr1 he
  refine ⟨h, r1, e, rfl, rfl, rfl, fun w hw ↦ circuit_useHint h hr1 he hover hbad ?_⟩
  rw [← he, q_val, gamma2_val, w_exponent r1 e hr1] at hw
  exact (w_exponent_modEq r1 e).symm.trans hw

end Mldsa.Bits

end
