-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Inputs.Mu
public import Mldsa.Run.Inputs.Z
public import Mldsa.Run.Inputs.W
public import Mldsa.Run.Hash.All
public import Mldsa.Link.Ntt
public import Mldsa.Wire.Sound
public import Mldsa.Fips.Verify
public import LeanPCS.Spec.Mldsa.Circuit.Signature

/-!
# What the composition along `run` reads of the input and hash sections

The input sections (`Mldsa.Run.spec_zInts`, `spec_wInts`) and the hash section (`Mldsa.Run.HashPost`) state their
exponent integers' meaning with the offsets the builder uses (`z + q`, `w + q`, `cRep c`); the NTT groups read them
modulo `q`. Here:

- `HoldsRep val e v`: `e` holds an integer congruent to `v` modulo `q`; `holdsRep_add_q`, `holdsRep_cRep`;
- `Shape2`, `Bounds2`, `Bounds1`: arrays of `256` exponent integers and their bounds, as the NTT's specification reads
  them;
- reading the signature off the wires (`Spec.Mldsa.Circuit.SigWires.signature`): `Spell.wireBytes_eq`, the bytes
  spelling wires read; `zCoeffOf_eq`, the integer `v` an exponent integer of `z` holds as `g^(v + q)`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-! ## Integers modulo `q` -/

/-- **An exponent integer holds `v` modulo `q`** under `val`: it holds an integer congruent to `v`. -/
def HoldsRep (val : Src → K) (e : ExpInt) (v : ℤ) : Prop :=
  ∃ x : ℤ, (toE val e).Holds x ∧ (x : ZMod Mldsa.Ntt.q) = (v : ZMod Mldsa.Ntt.q)

/-- `q` is `0` modulo `q`. -/
theorem q_cast_zero : ((Mldsa.Bits.q : ℤ) : ZMod Mldsa.Ntt.q) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨1, by simp [Mldsa.Bits.q, Mldsa.Ntt.q]⟩

/-- Holding `v + q` is holding `v` modulo `q`. -/
theorem holdsRep_add_q {val : Src → K} {e : ExpInt} {v : ℤ} (h : (toE val e).Holds (v + Mldsa.Bits.q)) :
    HoldsRep val e v :=
  ⟨_, h, by push_cast; rw [q_cast_zero, add_zero]⟩

/-- Holding `cRep v`, `v ∈ {−1, 0, 1}`, is holding `v` modulo `q`. -/
theorem holdsRep_cRep {val : Src → K} {e : ExpInt} {v : ℤ} (hv : v = -1 ∨ v = 0 ∨ v = 1)
    (h : (toE val e).Holds (cRep v)) : HoldsRep val e v :=
  ⟨_, h, cRep_cast hv⟩

/-! ## Shapes and bounds -/

/-- `m` arrays of `256` exponent integers. -/
def Shape2 (a : Array (Array ExpInt)) (m : Nat) : Prop := a.size = m ∧ ∀ i < m, (a.getD i #[]).size = 256

/-- Every entry of `m` arrays of `256` exponent integers has the bounds `B`. -/
def Bounds2 (a : Array (Array ExpInt)) (m : Nat) (B : ℤ × ℤ) : Prop :=
  ∀ i < m, ∀ n < 256, ((a.getD i #[]).getD n default).lo = B.1 ∧ ((a.getD i #[]).getD n default).hi = B.2

/-- Every entry of `256` exponent integers has the bounds `B`. -/
def Bounds1 (a : Array ExpInt) (B : ℤ × ℤ) : Prop :=
  ∀ n < 256, (a.getD n default).lo = B.1 ∧ (a.getD n default).hi = B.2

/-! ## The signature read off the wires -/

/-- **Spelling wires read the bytes they spell** (`wireBytes`), under every valuation satisfying the state. -/
theorem Spell.wireBytes_eq {g : Gb} {ws : Array Src} {M : (Src → K) → Spec.Bytes} {L : Nat} (hm : Spell g ws M L)
    {val : Src → K} (hv : GSat val g) : wireBytes val ws = M val := by
  refine bytes_ext (by rw [wireBytes_length, hm.size, hm.length]; omega) fun p hp => ?_
  rw [wireBytes_length, hm.size] at hp
  rw [bitOf_wireBytes val ws (by rw [hm.size]; omega), hm.spell p (by omega) val hv]
  exact decide_bitF _

/-- **`z`'s coefficient read off its cell**: an exponent integer whose cell is `g^(v + q)`, `|v| < γ1 − β`, reads
`v` (`zCoeffOf`, the only such integer within `ZMAX`). -/
theorem zCoeffOf_eq {val : Src → K} {e : ExpInt} {v : ℤ} (hv : |v| < Bits.gamma1 - Bits.beta)
    (he : val e.cell = Mldsa.Exp.gz (v + Bits.q)) : zCoeffOf val e = v := by
  have hz : (zMax : ℤ) = 524167 := by decide
  have hq : (qMod : ℤ) = Bits.q := by decide
  have hb := abs_lt.1 (show |v| < 524168 from hv)
  have hfound : ∀ i < 2 * zMax + 1, gexp ((i : ℤ) - zMax + qMod) = val e.cell → (i : ℤ) - zMax = v := by
    intro i hr hi
    rw [gexp_eq_gz, he, hq] at hi
    have := Mldsa.Exp.eq_of_gz_eq hi (by
      rw [abs_lt]
      have hN : ((Mldsa.Exp.N : ℕ) : ℤ) = 18446744073709551615 := by decide
      rw [hN]
      constructor <;> omega)
    omega
  unfold zCoeffOf
  split
  · next i hi =>
    have h := List.find?_some hi
    exact hfound i (List.mem_range.1 (List.mem_of_find?_eq_some hi)) (of_decide_eq_true h)
  · next hn =>
    obtain ⟨n, hn'⟩ : ∃ n : ℕ, (n : ℤ) = v + zMax := ⟨(v + zMax).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine absurd (List.find?_eq_none.1 hn n (List.mem_range.2 (by omega))) ?_
    rw [not_not, decide_eq_true_eq, gexp_eq_gz, he, hq, show (n : ℤ) - zMax + Bits.q = v + Bits.q by omega]

end Mldsa.Run

end
