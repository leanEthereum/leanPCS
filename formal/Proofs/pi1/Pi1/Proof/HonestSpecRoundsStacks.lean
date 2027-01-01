module

public import Pi1.Proof.HonestSpecTables
public import Pi1.Proof.HonestTables

/-!
# The Spec prover's `C1` at every index

The Keccak trace, the columns of the tables and the raw lanes, lies inside `C1` (`trace_le_stack`). The model's words of
`C1` are zero past its height (`c1Words_high`), and the Spec prover's array has that height (`c1Words_agrees`). So the
Spec prover's words of `C1` are the model's at every index (**`c1Words_getD_eq`**), and its `C2` is the model's at the
model's `C1` (`secondStack_getD_eq`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit (Circuit)

variable {c : Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes} {s : Setup}
  (hnew : Setup.new c bytecode shape root = some s)
include hnew

/-- **The trace lies in `C1`**, the columns of the tables and the raw lanes. -/
theorem trace_le_stack : s.layout.packs.bWords + 64 * s.layout.packs.calls ≤ 2 ^ s.layout.stacks.getD c1 0 := by
  obtain ⟨-, -, -, hs⟩ := setup_new c bytecode hnew
  have hst : s.layout.stacks.getD c1 0 = stackVars (c1Placed c).2 := by rw [hs, setupOf_layout, layoutOf_stacks]; rfl
  have hpacks : s.layout.packs = packsOf c := by rw [hs, setupOf_layout, layoutOf_packs]
  rw [hst, hpacks, ← c1Start_eq]
  exact (place_start_le _ _ _).trans (le_two_pow_stackVars (c1Placed c).2)

/-- The model's words of `C1` are zero past its height. -/
theorem c1Words_high (w : Array UInt64) {y : ℕ} (hy : 2 ^ s.layout.stacks.getD c1 0 ≤ y) : c1Words s c w y = 0 := by
  have htrace := trace_le_stack hnew
  obtain ⟨-, -, -, hs⟩ := setup_new c bytecode hnew
  have hst : s.layout.stacks.getD c1 0 = stackVars (c1Placed c).2 := by rw [hs, setupOf_layout, layoutOf_stacks]; rfl
  have htop := le_two_pow_stackVars (c1Placed c).2
  obtain ⟨-, hw⟩ := c1Writes_spec w hs
  rw [c1Words_eq, putAll_apart fun x hx ↦ ?_]
  · simp only [honestTrace, find?_column_none s.layout.packs (show s.layout.packs.bWords ≤ y by omega),
      show ¬y < s.layout.packs.bWords + 64 * s.layout.packs.calls by omega, ↓reduceIte]
  · right
    obtain ⟨hmem, hlen⟩ := hw x hx
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hmem
    have hk' : k < (c1Sizes c).length := by rw [c1Sizes_length]; rwa [c1Placed_length] at hk
    have hend : (c1Placed c).1[k]!.offset + 2 ^ (c1Placed c).1[k]!.vars ≤ (c1Placed c).2 := by
      obtain ⟨-, hv, he⟩ := (place_spec Spec.Pi1.c1 (c1Start c) (c1Sizes c)).2.1 k hk'
      rw [show (c1Placed c).1[k]!.vars = (c1Sizes c)[k]! from hv]
      exact he
    rw [← hkx, ← getElem!_pos _ k hk] at hlen ⊢
    rw [hlen]
    rw [hst] at hy
    omega

/-- The Spec prover's array of `C1` has the height of `C1`. -/
theorem c1Words_size (w : Array UInt64) : (Prover.c1Words s c w).size = 2 ^ s.layout.stacks.getD c1 0 := by
  rw [(c1Words_agrees s c w).1, Array.size_append, Array.size_replicate]
  have := trace_le_stack hnew
  simp only [Prover.trace, Array.size_ofFn] at this ⊢
  omega

/-- **The Spec prover's words of `C1` are the model's** at every index. -/
theorem c1Words_getD_eq (w : Array UInt64) (y : ℕ) : (Prover.c1Words s c w).getD y 0 = c1Words s c w y := by
  by_cases hy : y < 2 ^ s.layout.stacks.getD c1 0
  · exact c1Words_getD s c w hy
  · rw [c1Words_high hnew w (by omega), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by rw [c1Words_size hnew]; omega)]
    rfl

/-- **The Spec prover's words of `C2` are the model's** at the model's `C1`. -/
theorem secondStack_getD_eq (hfits : SetupFits s) (w : Array UInt64) (α ζ γ : E) {x : ℕ}
    (hx : x < 2 ^ s.layout.stacks.getD c2 0) :
    (Prover.secondStack s (Prover.c1Words s c w) α ζ γ).getD x 0 =
      c2Words s (baseStacks s (c1Words s c w)) α ζ γ x := by
  rw [secondStack_getD hnew hfits _ α ζ γ hx, funext (c1Words_getD_eq hnew w)]

end Pi1.Proof.Honest

end
