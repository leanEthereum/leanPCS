-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Chi.Membership
public import Membership.F0.ProvedCircuit

@[expose] public section

/-!
# The secret the input bits spell

`PcsCircuit.secretOfBits` reads `x`, the siblings and the directions off the circuit's input bits; any bits are a
well-formed secret's inputs (`secretOfBits_wellFormed`, `secretInputs_ofBits`).
-/

namespace Membership.F0.ChiBridge

/-! ## Bytes from bits -/

/-- `byteOfBits` depends only on the first `8` bits. -/
theorem byteOfBits_congr {f g : ℕ → Bool} (h : ∀ t < 8, f t = g t) :
    PcsCircuit.byteOfBits f = PcsCircuit.byteOfBits g := by
  unfold PcsCircuit.byteOfBits
  congr 2
  exact List.map_congr_left fun t ht => h t (List.mem_range.mp ht)

/-- `bytesOfBits n` depends only on the first `8 n` bits. -/
theorem bytesOfBits_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ t < 8 * n, f t = g t) :
    PcsCircuit.bytesOfBits n f = PcsCircuit.bytesOfBits n g := by
  unfold PcsCircuit.bytesOfBits
  exact List.map_congr_left fun p hp => byteOfBits_congr fun t ht => h _ (by
    have := List.mem_range.mp hp; omega)

/-! ## Any bits are a secret's -/

/-- The secret spelled by any bits is well-formed. -/
theorem secretOfBits_wellFormed (bits : ℕ → Bool) : (PcsCircuit.secretOfBits bits).WellFormedK := by
  refine ⟨PcsCircuit.bytesOfBits_length _ _, fun i hi => ?_⟩
  simp only [PcsCircuit.secretOfBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, PcsCircuit.bytesOfBits_length]

/-- The values on the input rows are the inputs of the secret they spell. -/
theorem secretInputs_ofBits (v : ℕ → Bool) (ins : Array ℕ) :
    ChiCircuit.SecretInputs (PcsCircuit.secretOfBits fun k => v (ins.getD k 0)) v ins := by
  refine ⟨fun k hk => (PcsCircuit.bitOf_bytesOfBits 32 (fun k => v (ins.getD k 0)) k hk).symm,
    fun i hi => ⟨fun j hj => ?_, ?_⟩⟩
  · simp only [PcsCircuit.secretOfBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    exact (PcsCircuit.bitOf_bytesOfBits 40 (fun j => v (ins.getD (256 + 321 * i + j) 0)) j hj).symm
  · simp only [PcsCircuit.secretOfBits]
    rw [PcsCircuit.bitsToNat_testBit]
    simp [List.getD_eq_getElem?_getD, hi]

end Membership.F0.ChiBridge

end
