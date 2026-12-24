-- Ported from b928045d:formal/legacy/Kc3Circuit/Kc3Circuit/Secret.lean: leanVM module style, on `Spec.Membership` (the legacy Statement's names),
-- namespaces under `Membership.F0`. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from this repository's `formal/EndToEnd/Bridge/Circuit/Secret.lean` and `formal/Circuit/Circuit/Final.lean`
-- (commit `f96a7938`): the secret the circuit's input bits spell, in the Statement's and in `formal/Circuit`'s byte
-- layouts, and the statement a secret proves.
module

public import Membership.F0.Kc3.Membership
public import Membership.F0.Today

@[expose] public section

/-!
# The secret the input bits spell

`PcsCircuit.secretOfBits` reads `x`, the siblings and the directions off the circuit's input bits
(`secretOfBits_x`, `secretOfBits_siblings`, `secretOfBits_directions`); any bits are a well-formed secret's inputs
(`secretOfBits_wellFormed`, `secretInputs_ofBits`).
-/

namespace Membership.F0.Kc3Bridge

/-! ## Bytes from bits -/

theorem byteOfBits_congr {f g : ℕ → Bool} (h : ∀ t < 8, f t = g t) :
    PcsCircuit.byteOfBits f = PcsCircuit.byteOfBits g := by
  unfold PcsCircuit.byteOfBits
  congr 2
  exact List.map_congr_left fun t ht => h t (List.mem_range.mp ht)

theorem bytesOfBits_congr {f g : ℕ → Bool} (h : ∀ t < 256, f t = g t) :
    PcsCircuit.bytesOfBits f = PcsCircuit.bytesOfBits g := by
  unfold PcsCircuit.bytesOfBits
  exact List.map_congr_left fun p hp => byteOfBits_congr fun t ht => h _ (by
    have := List.mem_range.mp hp; omega)

/-! ## The secret of bits, field by field -/

theorem secretOfBits_x (B : ℕ → Bool) : (PcsCircuit.secretOfBits B).x = PcsCircuit.bytesOfBits B := rfl

theorem secretOfBits_siblings (B : ℕ → Bool) (i : Fin Spec.Membership.depth) :
    (PcsCircuit.secretOfBits B).siblings.getD i [] =
      PcsCircuit.bytesOfBits fun j => B (256 + 257 * i.val + j) := by
  simp only [PcsCircuit.secretOfBits, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show (i : ℕ) < PcsCircuit.depth from i.isLt), Option.map_some,
    Option.getD_some]

theorem secretOfBits_directions (B : ℕ → Bool) (i : Fin Spec.Membership.depth) :
    (PcsCircuit.secretOfBits B).directions.testBit i = B (256 + 257 * i.val + 256) := by
  simp only [PcsCircuit.secretOfBits]
  rw [PcsCircuit.bitsToNat_testBit]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show (i : ℕ) < PcsCircuit.depth from i.isLt), Option.map_some,
    Option.getD_some]

/-! ## Any bits are a secret's -/

theorem secretOfBits_wellFormed (bits : ℕ → Bool) : (PcsCircuit.secretOfBits bits).WellFormedK := by
  refine ⟨PcsCircuit.bytesOfBits_length _, fun i hi => ?_⟩
  simp only [PcsCircuit.secretOfBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, PcsCircuit.bytesOfBits_length]

theorem secretInputs_ofBits (v : ℕ → Bool) (ins : Array ℕ) :
    Kc3Circuit.SecretInputs (PcsCircuit.secretOfBits fun k => v (ins.getD k 0)) v ins := by
  refine ⟨fun k hk => (PcsCircuit.bitOf_bytesOfBits (fun k => v (ins.getD k 0)) k hk).symm,
    fun i hi => ⟨fun j hj => ?_, ?_⟩⟩
  · simp only [PcsCircuit.secretOfBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    exact (PcsCircuit.bitOf_bytesOfBits (fun j => v (ins.getD (256 + 257 * i + j) 0)) j hj).symm
  · simp only [PcsCircuit.secretOfBits]
    rw [PcsCircuit.bitsToNat_testBit]
    simp [List.getD_eq_getElem?_getD, hi]

end Membership.F0.Kc3Bridge

end
