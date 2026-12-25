/-
  LeanPcs.Protocol.Rpm.Duplex

  The duplex discipline of the verifier and of the honest prover: every permutation query keeps
  lanes `16..24` of the zero state or of an earlier answer.
-/

module

public import LeanPcs.Protocol.Verifier.Cost
public import LeanPcs.Protocol.Compile.Rom.Complete
public import LeanPcs.Protocol.WithHash
public import LeanPcs.Protocol.Rpm.Discipline

@[expose] public section

/-!
# The duplex discipline

The transfer from the two-oracle random-oracle model to the random-permutation model
(`LeanPcs.Common.transfer2_pow508`) asks of the honest parties' direct calls of the permutation a
*duplex discipline* (`LeanPcs.Common.Duplex`): every call absorbs a non-final block into the initial
state or into the answer of an earlier call, keeping the capacity. On lane states this is
`DuplexVm`: every query `F x` keeps lanes `16..24` of the zero state or of an earlier answer
(`AdmissibleVm`); lane `16` holds the padding's last byte, lanes `17..24` the capacity.

The verifier's Fiat-Shamir sponge (`Spec/Verifier/Transcript.lean`) follows it: its seed is
`F (seedInput iv publicInput)`, zero from lane `8` on, and each later call is
`F (duplexInput sp)`, which overwrites lanes `0..15` and keeps lanes `16..24` of the sponge's
state, itself the seed or a later answer (`admissibleVm_seedInput`, `admissibleVm_duplexInput`).
The sponge's steps keep the discipline (`duplexP_duplex`, `duplexP_absorb`, `duplexP_squeeze`,
`duplexP_absorbNonce`), and so does the honest prover's proof-of-work search (`duplexP_searchM`,
`duplexP_findNonceBelow`).

The proofs carry a postcondition (`DuplexP`): a computation follows the discipline from the
answers `hist`, and each of its outcomes satisfies `Q` with the answers at its end.
-/

namespace LeanPcs.Protocol.Rpm

open Spec.Field Spec.Keccak Spec.LeanIsa Spec.Verifier LeanPcs.Protocol.Compile Spec.Verifier.Compile Spec.Prover
  LeanPcs.Field
open LeanPcs.Protocol.Compile.Rom LeanPcs.Protocol.Verifier LeanPcs.Protocol.KeccakHash
open Spec.Prover (searchM)
open LeanPcs.Protocol (findNonceBelow)
open OracleComp OracleSpec

/-! ## The rules at the verifier's calls -/

section Rules

variable {α β : Type}

theorem duplexP_queryF_bind (x : KeccakState) (k : KeccakState → OracleComp KeccakCalls α) (h : List KeccakState)
    (Q : α → List KeccakState → Prop) :
    DuplexP (callKeccakF1600 x >>= k) h Q ↔ AdmissibleVm h x ∧ ∀ y, DuplexP (k y) (y :: h) Q :=
  Iff.rfl

end Rules

/-! ## The sponge -/

theorem lane_eq_getElem_fin (a : KeccakState) (i : Fin 25) : F1600.lane a i = a[i] := by
  simp [F1600.lane, Array.getD_eq_getD_getElem?]

/-- A permutation of the sponge keeps lanes `16..24` of its state. -/
theorem admissibleVm_duplexInput {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) :
    AdmissibleVm h (duplexInput sp) := by
  refine Or.inr ⟨sp.state, hs, fun i hi ↦ ?_⟩
  have : ¬ (i.val < 16) := by omega
  simp [duplexInput, lane_eq_getElem_fin, this]

theorem duplexP_duplex {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) :
    DuplexP (duplex callKeccakF1600 sp) h fun sp' h' ↦ sp'.state ∈ h' := by
  simp only [duplex]
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_duplexInput hs, fun y ↦ List.mem_cons_self⟩

theorem duplexP_absorb {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) (x : E) (tag : ℕ) :
    DuplexP (Compile.absorb callKeccakF1600 sp x tag) h fun sp' h' ↦ sp'.state ∈ h' := by
  simp only [Compile.absorb]
  split
  · exact (duplexP_duplex hs).bind fun sp' h' hsp ↦ hsp
  · exact hs

theorem duplexP_squeeze {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) :
    DuplexP (squeeze callKeccakF1600 sp) h fun r h' ↦ r.2.state ∈ h' := by
  simp only [squeeze]
  split
  · exact hs
  · exact (duplexP_duplex hs).bind fun sp' h' hsp ↦ hsp

/-- A proof of work's nonce: an absorption, then one permutation of the sponge. -/
theorem duplexP_absorbNonce {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) (n : E) :
    DuplexP (absorbNonce callKeccakF1600 sp n) h fun r h' ↦ r.2.state ∈ h' := by
  simp only [absorbNonce]
  exact (duplexP_absorb hs _ _).bind fun sp' h' hsp ↦ (duplexP_duplex hsp).bind
    fun sp'' h'' hsp' ↦ hsp'

/-! ## The verifier -/

/-- The seed's input is zero from lane `8` on. -/
theorem admissibleVm_seedInput (h : List KeccakState) (iv publicInput : Digest256) :
    AdmissibleVm h (seedInput iv publicInput) := by
  refine Or.inl fun i hi ↦ ?_
  have h4 : ¬ (i.val < 4) := by omega
  have h8 : ¬ (i.val < 8) := by omega
  simp [seedInput, h4, h8]

/-! ## The honest prover -/

/-- The nonce search keeps the discipline, and the sponge it searches at. -/
theorem duplexP_searchM (bits : ℕ) {h : List KeccakState} {sp : Sponge}
    (hs : sp.state ∈ h) :
    ∀ (count n : ℕ), DuplexP (searchM callKeccakF1600 bits sp n count) h fun _ h' ↦ sp.state ∈ h'
  | 0, _ => hs
  | count + 1, n => by
    simp only [searchM]
    refine (duplexP_absorbNonce hs _).grow.bind fun r h' hr ↦ ?_
    split
    · exact hr.2 hs
    · exact duplexP_searchM bits (hr.2 hs) count (n + 1)

theorem duplexP_findNonceBelow (bits : ℕ) {h : List KeccakState} {sp : Sponge}
    (hs : sp.state ∈ h) (fuel : ℕ) :
    DuplexP (findNonceBelow callKeccakF1600 bits sp fuel) h fun _ h' ↦ sp.state ∈ h' := by
  simp only [findNonceBelow]
  exact duplexP_searchM bits hs _ _

end LeanPcs.Protocol.Rpm

end
