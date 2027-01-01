-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Bits.Ripple
public import Mathlib.Data.Int.ModEq
public import LeanPCS.Spec.Mldsa.Fips204.Rounding

/-!
# `w'`'s decomposition and UseHint

The circuit (`crates/mldsa/circuit/src/circuit.rs`, "w: decompose, UseHint") holds each coefficient of `w'_approx` as
bits `r1` (4) and `e = r0 + γ2` (19), and asserts `gt_const(e, 2γ2) = 0`, `andn(any e, any r1) = 0` (not `r1 ≠ 0`
with `e = 0`) and, through the NTT, `r1 · 2γ2 + e − γ2 ≡ w (mod q)`. Against FIPS 204's Decompose (Algorithm 36) and
UseHint (Algorithm 40), `Spec.Mldsa.Fips204.decompose` and `useHint` (`q`, `γ2` their integers here):

- `decompose_eq`: on integers, those constraints force `(r1, e − γ2) = Decompose(w)`. The pairs they allow, `r1 = 0`
  with `r0 ∈ [−γ2, γ2]` and `r1 ∈ [1, 15]` with `r0 ∈ (−γ2, γ2]`, spell `r1 · 2γ2 + r0 ∈ [−γ2, 31γ2]`, `q`
  consecutive integers, each once: one pair a residue. FIPS's special case `r⁺ − r0 = q − 1` (`r⁺ ∈ (31γ2, q)`) is
  the pair `(0, r⁺ − q)`, `r0 ∈ [−γ2, −1]`, and `e = 2γ2` is allowed at every `r1`, `r1 = 15` included
  (`r⁺ = 31γ2`). No second decomposition exists (`decomposition_unique`), and Decompose's output is one
  (`decompose_spec`).
- `circuit_useHint`: on bit cells, from the gadgets' rows, the decomposition above and the circuit's four output
  bits `mux(h, r1_k, mux(positive, dec_k, inc_k))`, `positive = gt_const(e, γ2)`, spell `UseHint(h, w)`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Bits

open LeanPCS.Spec.Mldsa.Fips204 (decompose useHint)

/-- FIPS 204's `q`, as an integer. -/
def q : ℤ := Spec.Mldsa.Fips204.q

/-- FIPS 204's `γ2 = (q − 1)/32`, as an integer. -/
def gamma2 : ℤ := Spec.Mldsa.Fips204.gamma2

/-- `q`'s value. -/
theorem q_val : q = 8380417 := rfl

/-- `γ2`'s value. -/
theorem gamma2_val : gamma2 = 261888 := rfl

/-- Decompose at ML-DSA-87's constants: `r⁺ = r mod q`, `r0 = r⁺ mod± 2γ2`, then the special case. -/
theorem decompose_lit (r : ℤ) : decompose r =
    if r % 8380417 - (if r % 8380417 % 523776 > 261888 then r % 8380417 % 523776 - 523776 else r % 8380417 % 523776)
        = 8380416
    then (0, (if r % 8380417 % 523776 > 261888 then r % 8380417 % 523776 - 523776 else r % 8380417 % 523776) - 1)
    else ((r % 8380417 - (if r % 8380417 % 523776 > 261888 then r % 8380417 % 523776 - 523776
        else r % 8380417 % 523776)) / 523776,
      if r % 8380417 % 523776 > 261888 then r % 8380417 % 523776 - 523776 else r % 8380417 % 523776) := rfl

/-! ## The decomposition the circuit allows is Decompose's -/

/-- **Decompose meets the circuit's constraints**: `r1 ∈ [0, 16)`, `r0 + γ2 ∈ [0, 2γ2]`, not `r1 ≠ 0` with
`r0 + γ2 = 0`, and `r1 · 2γ2 + r0 ≡ w (mod q)`. -/
theorem decompose_spec (w : ℤ) :
    0 ≤ (decompose w).1 ∧ (decompose w).1 < 16 ∧ 0 ≤ (decompose w).2 + gamma2 ∧
      (decompose w).2 + gamma2 ≤ 2 * gamma2 ∧ ¬((decompose w).1 ≠ 0 ∧ (decompose w).2 + gamma2 = 0) ∧
      (decompose w).1 * (2 * gamma2) + (decompose w).2 ≡ w [ZMOD q] := by
  rw [decompose_lit]
  simp only [gamma2_val, q_val]
  unfold Int.ModEq
  split_ifs <;> omega

/-- **One decomposition a residue**: two pairs `(r1, e)` meeting the circuit's constraints (`r1 ∈ [0, 16)`,
`e ∈ [0, 2γ2]`, not `r1 ≠ 0` with `e = 0`) on one residue mod `q` are equal. -/
theorem decomposition_unique {r1 e r1' e' : ℤ} (hr1 : 0 ≤ r1 ∧ r1 < 16) (he : 0 ≤ e ∧ e ≤ 2 * gamma2)
    (hz : ¬(r1 ≠ 0 ∧ e = 0)) (hr1' : 0 ≤ r1' ∧ r1' < 16) (he' : 0 ≤ e' ∧ e' ≤ 2 * gamma2)
    (hz' : ¬(r1' ≠ 0 ∧ e' = 0))
    (hc : r1 * (2 * gamma2) + e - gamma2 ≡ r1' * (2 * gamma2) + e' - gamma2 [ZMOD q]) :
    r1 = r1' ∧ e = e' := by
  obtain ⟨k, hk⟩ := Int.ModEq.dvd hc
  have z1 := not_and_or.mp hz
  have z2 := not_and_or.mp hz'
  simp only [q_val, gamma2_val] at *
  -- `omega` alone misses it (no dark shadow): the two values are within `q`, so `k = 0` first.
  have hk0 : k = 0 := by omega
  subst hk0
  omega

/-- **Decompose's output is forced**: `r1 ∈ [0, 16)`, `e ∈ [0, 2γ2]`, not `r1 ≠ 0` with `e = 0`, and
`r1 · 2γ2 + e − γ2 ≡ w (mod q)` give `Decompose(w) = (r1, e − γ2)`. -/
theorem decompose_eq {w r1 e : ℤ} (hr1 : 0 ≤ r1 ∧ r1 < 16) (he : 0 ≤ e ∧ e ≤ 2 * gamma2)
    (hz : ¬(r1 ≠ 0 ∧ e = 0)) (hc : r1 * (2 * gamma2) + e - gamma2 ≡ w [ZMOD q]) :
    decompose w = (r1, e - gamma2) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := decompose_spec w
  have hu := decomposition_unique hr1 he hz ⟨s1, s2⟩ ⟨s3, s4⟩ s5
    (hc.trans (by rw [← add_assoc, add_sub_cancel_right]; exact s6.symm))
  rw [Prod.ext_iff]
  omega

/-- UseHint on a decomposition: `r1 ± 1 mod 16` by the sign of `r0` where the hint is set. -/
theorem useHint_of_decompose {h : Bool} {r r1 r0 : ℤ} (hd : decompose r = (r1, r0)) :
    useHint h r = if h then (if r0 > 0 then (r1 + 1) % 16 else (r1 - 1) % 16) else r1 := by
  have hm : (((Spec.Mldsa.Fips204.q - 1) / (2 * Spec.Mldsa.Fips204.gamma2) : ℕ) : ℤ) = 16 := rfl
  simp only [useHint, hd, hm]
  cases h <;> simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

/-! ## The circuit's bits -/

variable {F : Type*} [Field F] [CharP F 2]

/-- The circuit's UseHint bits: `out_k = mux(h, r1_k, mux(positive, dec_k, inc_k))`. -/
def useHintBitsG (h pos : F) (r1 : List F) : List F :=
  List.zipWith3 (fun r i d ↦ muxG h r (muxG pos d i)) r1 (incG r1) (decG r1)

/-- The output muxes on bit cells select `r1`, `inc` or `dec`. -/
theorem zipWith3_mux (h pos : Bool) (r : List Bool) : ∀ (i d : List Bool), i.length = r.length →
    d.length = r.length →
    List.zipWith3 (fun r i d ↦ muxG (bitF h : F) r (muxG (bitF pos) d i)) (r.map bitF) (i.map bitF)
        (d.map bitF) = (bif h then (bif pos then i else d) else r).map bitF := by
  induction r with
  | nil =>
    intro i d hi hd
    rw [List.length_eq_zero_iff.mp hi, List.length_eq_zero_iff.mp hd]
    cases h <;> cases pos <;> rfl
  | cons a r ih =>
    intro i d hi hd
    obtain ⟨b, i, rfl⟩ := List.exists_cons_of_length_eq_add_one hi
    obtain ⟨c, d, rfl⟩ := List.exists_cons_of_length_eq_add_one hd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hi hd
    simp only [List.map_cons, List.zipWith3]
    rw [ih i d hi hd, muxG_bit, muxG_bit]
    cases h <;> cases pos <;> rfl

/-- The circuit's UseHint bits on bit cells. -/
theorem useHintBitsG_map (h pos : Bool) (r : List Bool) :
    useHintBitsG (bitF h : F) (bitF pos) (r.map bitF) =
      (bif h then (bif pos then incB r else decB r) else r).map bitF := by
  rw [useHintBitsG, incG_map, decG_map]
  exact zipWith3_mux h pos r _ _ (length_incFromB _ _) (length_decFromB _ _)

/-- **The decomposition and UseHint in the circuit.** Bits `r1` (4) and `e` (19), a hint bit `h`, the rows of
`gt_const(e, 2γ2)` and of `andn(any e, any r1)` asserted zero, and the congruence `r1 · 2γ2 + e − γ2 ≡ w (mod q)`
(the exponent integers' and the NTT's) give `Decompose(w) = (r1, e − γ2)`, and the four output bits, with
`positive = gt_const(e, γ2)`, are those of `UseHint(h, w)`. -/
theorem circuit_useHint {w : ℤ} {r1 e : List Bool} (h : Bool) (hr1 : r1.length = 4) (he : e.length = 19)
    (hover : gtConstG (e.map bitF) 523776 = (0 : F))
    (hbad : andnG (anyG (e.map bitF)) (anyG (r1.map bitF)) = (0 : F))
    (hc : (val r1 : ℤ) * (2 * gamma2) + val e - gamma2 ≡ w [ZMOD q]) :
    decompose w = ((val r1 : ℤ), (val e : ℤ) - gamma2) ∧
      useHintBitsG (bitF h) (gtConstG (e.map bitF) 261888) (r1.map bitF) =
        ((bitsOf (useHint h w).toNat 4).map bitF : List F) := by
  have h19 : (2 : ℕ) ^ 19 = 524288 := rfl
  have hle : val e ≤ 523776 := (gtConstG_eq_zero e 523776 (by rw [he, h19]; omega)).mp hover
  have hz : ¬(val r1 ≠ 0 ∧ val e = 0) := by
    rintro ⟨h1, h2⟩
    rw [anyG_spec, anyG_spec, andnG_bit, bitF_eq_zero] at hbad
    simp [h1, h2] at hbad
  have hr := val_lt r1
  rw [hr1] at hr
  have hd := decompose_eq (r1 := val r1) (e := val e) (by omega)
    (by simp only [gamma2_val]; omega) (by omega) hc
  refine ⟨hd, ?_⟩
  rw [gtConstG_spec e 261888 (by rw [he, h19]; omega), useHintBitsG_map, useHint_of_decompose hd]
  congr 1
  apply eq_of_val_eq
  · cases h <;> cases decide (261888 < val e) <;> simp [incB, decB, hr1]
  rw [val_bitsOf]
  have hi := incB_val4 r1 hr1
  have hdc := decB_val4 r1 hr1
  simp only [gamma2_val]
  cases h <;> by_cases hp : 261888 < val e <;> simp [hp] <;> omega

end Mldsa.Bits

end
