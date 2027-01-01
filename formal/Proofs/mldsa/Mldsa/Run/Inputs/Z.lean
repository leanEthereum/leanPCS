-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Inputs.Gadgets
public import Mldsa.Ntt.Bounds

/-!
# The circuit's input section "z: range, exponent"

`run`'s `z` (`Spec.Mldsa.Circuit.Gb.zInts`): per coefficient (`7 × 256`) `20` free bits `v`, `gt_const(v, 2 ZMAX)`
asserted zero, and the exponent integer `int_from_bits(v, 2^k, q − ZMAX)`.

- `zInts_eq`: the section as a loop of loops of `zCoeff` (by `rfl`);
- `spec_zCoeff`: under every satisfying valuation a coefficient's exponent integer holds `z + q` for an integer `z`
  with `|z| < γ1 − β` (`Mldsa.Bits.z_section`), its bounds `Mldsa.Ntt.zIn`;
- **`spec_zInts`**: the section's `7 × 256` exponent integers, bounds `zIn`, holding `z[j][n] + q` for one
  `z : Vector Poly 7` with `|z[j][n]| < γ1 − β`, the form of `Mldsa.Fips.verifyMu_of_circuit`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-- One coefficient of `z`: `20` free bits, `gt_const(bits, 2 ZMAX)` asserted zero, the exponent integer. -/
def zCoeff : GbM ExpInt := do
  let bs ← Gb.bits 20
  let over ← Gb.gtConst bs (2 * zMax)
  Gb.assertEq over .zero
  Gb.intFromBits bs (Gb.binaryWeights 20) ((qMod : Int) - zMax)

/-- One polynomial of `z`: `256` coefficients. -/
def zPoly : GbM (Array ExpInt) := do
  let mut poly := #[]
  for _ in [0:nCoeffs] do
    poly := poly.push (← zCoeff)
  return poly

/-- `run`'s `z` is `7` polynomials of `zPoly`. -/
theorem zInts_eq : Gb.zInts = (do
    let mut out := #[]
    for _ in [0:lCols] do
      out := out.push (← zPoly)
    return out) := rfl

/-- What an exponent integer of `z` means under a valuation: bounds `zIn`, and it holds `z + q` for an integer `z`
with `|z| < γ1 − β`. -/
def ZCoeffOk (val : Src → K) (x : ExpInt) : Prop :=
  x.lo = Mldsa.Ntt.zIn.1 ∧ x.hi = Mldsa.Ntt.zIn.2 ∧
    ∃ z : ℤ, |z| < Bits.gamma1 - Bits.beta ∧ (toE val x).Holds (z + Bits.q)

/-- **One coefficient of `z`**: under every valuation satisfying the final state, `ZCoeffOk`. -/
theorem spec_zCoeff (g : Gb) : GSpecAt zCoeff g fun x g' => Forced g' fun val => ZCoeffOk val x := by
  unfold zCoeff
  refine (spec_bits 20 g).bind fun bs g1 _ _ ⟨hs, hb⟩ => ?_
  refine (spec_gtConst bs _ g1).bind fun over g2 he2 _ hover => ?_
  refine (spec_assertEq over .zero g2).bind fun _ g3 he3 _ heq => ?_
  refine (spec_intFromBits bs _ _ g3).mono fun x g4 he4 _ ⟨hx, _⟩ val hv => ?_
  have hv3 := hv.of_ext he4
  have hv2 := hv3.of_ext he3
  have hbits : ∀ y ∈ bs.toList.map val, y * y = y := (hb.of_ext (he2.trans (he3.trans he4))).map hv
  have hz2 : 2 * zMax = 2 * Bits.zmax := by decide
  obtain ⟨v, hvb, hlen, habs, hsum⟩ := Bits.z_section (bs.toList.map val) hbits (by simp [hs])
    (by rw [← hz2, ← hover val hv2.toRSat, heq val hv3, hv.zero])
  have hxv : toE val x = _ := hx val hv
  have hW : (Gb.binaryWeights 20).size = 20 := by simp [Gb.binaryWeights]
  obtain ⟨hlo, hhi⟩ := fromBits_bounds (val := val) ((qMod : Int) - zMax) (hs.trans hW.symm)
    (by simp [Gb.binaryWeights])
  have hval := Mldsa.Exp.ExpInt.holds_fromBits ((qMod : Int) - zMax) (bitPairs_bits (ws := Gb.binaryWeights 20) hbits)
  rw [bitsValue_bitPairs hvb, binaryWeights_toList] at hval
  rw [← hxv] at hlo hhi hval
  have hsumW : (Gb.binaryWeights 20).toList.sum = 2 ^ 20 - 1 := by simp [Gb.binaryWeights, List.range_succ]
  show ZCoeffOk val x
  refine ⟨hlo.trans (by decide), hhi.trans (by rw [hsumW]; decide), (Bits.val v : ℤ) - Bits.zmax, habs, ?_⟩
  have hq : ((qMod : Int) - zMax) + Bits.weightedSum (Bits.pow2Weights 1 20) v =
      ((Bits.val v : ℤ) - Bits.zmax) + Bits.q := by
    rw [← hsum]
    have : ((qMod : Int) - zMax) = Bits.q - Bits.zmax := by decide
    rw [this]
    ring
  rw [← hq]
  exact hval

/-- `256` coefficients, each meaning `ZCoeffOk` under every valuation satisfying a state. -/
def ZPolyOk (poly : Array ExpInt) (g : Gb) : Prop :=
  poly.size = 256 ∧ ∀ n < 256, Forced g fun val => ZCoeffOk val (poly.getD n default)

/-- **One polynomial of `z`**. -/
theorem spec_zPoly (g : Gb) : GSpecAt zPoly g ZPolyOk := by
  unfold zPoly
  exact (spec_forIn_push nCoeffs zCoeff (fun x g' => Forced g' fun val => ZCoeffOk val x)
    (fun _ _ _ he h => h.of_ext he) spec_zCoeff g).bind fun _ _ _ _ h => GSpecAt.pure h

/-- **The section "z: range, exponent"**: `7 × 256` exponent integers with bounds `Mldsa.Ntt`'s `zIn` and, under every
valuation satisfying the final state, polynomials `z` with `|z[j][n]| < γ1 − β` (`Mldsa.Fips`'s `hz`) whose coefficients
plus `q` they hold. -/
theorem spec_zInts : GSpec Gb.zInts fun _ zInt g' =>
    zInt.size = 7 ∧ (∀ j < 7, (zInt.getD j #[]).size = 256) ∧
    Forced g' fun val =>
      (∀ j < 7, ∀ n < 256, ((zInt.getD j #[]).getD n default).lo = Mldsa.Ntt.zIn.1 ∧
        ((zInt.getD j #[]).getD n default).hi = Mldsa.Ntt.zIn.2) ∧
      ∃ z : Vector Spec.Mldsa.Fips204.Poly 7, (∀ (j : Fin 7) (n : Fin 256), |z[j][n]| < Bits.gamma1 - Bits.beta) ∧
        ∀ (j : Fin 7) (n : Fin 256), (toE val ((zInt.getD j #[]).getD n default)).Holds (z[j][n] + Bits.q) := by
  intro g
  rw [zInts_eq]
  refine (spec_forIn_push lCols zPoly ZPolyOk (fun _ _ _ he h => ⟨h.1, fun n hn => (h.2 n hn).of_ext he⟩)
    spec_zPoly g).bind fun zInt g' _ _ ⟨hs, hp⟩ => GSpecAt.pure ⟨hs, fun j hj => (hp j hj).1, fun val hv => ?_⟩
  have hok : ∀ j < 7, ∀ n < 256, ZCoeffOk val ((zInt.getD j #[]).getD n default) :=
    fun j hj n hn => (hp j hj).2 n hn val hv
  refine ⟨fun j hj n hn => ⟨(hok j hj n hn).1, (hok j hj n hn).2.1⟩, ?_⟩
  obtain ⟨z, hz⟩ := exists_vector (m := 7)
    (P := fun j n x => |x| < Bits.gamma1 - Bits.beta ∧
      (toE val ((zInt.getD j #[]).getD n default)).Holds (x + Bits.q))
    fun j hj n hn => (hok j hj n hn).2.2
  exact ⟨z, fun j n => (hz j n).1, fun j n => (hz j n).2⟩

end Mldsa.Run

end
