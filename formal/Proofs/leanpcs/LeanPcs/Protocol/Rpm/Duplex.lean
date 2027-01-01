/-
  LeanPcs.Protocol.Rpm.Duplex

  The duplex discipline of the verifier and of the honest prover: every permutation query keeps
  lanes `16..24` of the zero state or of an earlier answer.
-/

module

public import LeanVM.Protocol.Verifier.Cost
public import LeanPcs.Protocol.Compile.Rom.Complete
public import LeanPcs.Protocol.WithHash
public import LeanPcs.Protocol.Rpm.Discipline
public import LeanPcs.Protocol.Compile.Rom.Bridge
public import LeanVM.Protocol.Compile.Cost
public import LeanVM.Protocol.Rpm.Duplex

@[expose] public section

/-!
# The duplex discipline

The transfer from the two-oracle random-oracle model to the random-permutation model
(`Common.transfer2_pow508`) asks of the honest parties' direct calls of the permutation a
*duplex discipline* (`Common.Duplex`): every call absorbs a non-final block into the initial
state or into the answer of an earlier call, keeping the capacity. On lane states this is
`DuplexVm`: every query `F x` keeps lanes `16..24` of the zero state or of an earlier answer
(upstream's `LeanVM.RpmVcv.AdmissibleVm`); lane `16` holds the padding's last byte, lanes `17..24`
the capacity.

The verifier's Fiat-Shamir sponge (`Spec/Verifier/Transcript.lean`) follows it: its seed is
`F (seedInput iv publicInput)`, zero from lane `8` on, and each later call is
`F (duplexInput sp)`, which overwrites lanes `0..15` and keeps lanes `16..24` of the sponge's
state, itself the seed or a later answer (upstream's `LeanVM.RpmVcv.admissibleVm_seedInput` and
`LeanVM.RpmVcv.admissibleVm_duplexInput`).
The sponge's steps keep the discipline (`duplexP_duplex`, `duplexP_absorb`, `duplexP_squeeze`,
`duplexP_absorbNonce`), and so does the honest prover's proof-of-work search (`duplexP_searchM`,
`duplexP_findNonceBelow`).

The proofs carry a postcondition (`DuplexP`): a computation follows the discipline from the
answers `hist`, and each of its outcomes satisfies `Q` with the answers at its end.
-/

namespace LeanPcs.Protocol.Rpm
open LeanVM.Protocol

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanPcs.Protocol.Compile
  LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)
open LeanPcs.Field LeanVM.Parameters
open LeanPcs.Protocol.Compile.Rom
open LeanVM.Prover (searchM)
open LeanVM.Prover (findNonceBelow)
open OracleComp OracleSpec

/-! ## The rules at the verifier's calls -/

section Rules

variable {α β : Type}

theorem duplexP_queryF_bind (x : KeccakState) (k : KeccakState → OracleComp LeanVM.KeccakCalls α) (h : List KeccakState)
    (Q : α → List KeccakState → Prop) :
    DuplexP (LeanVM.callKeccakF1600 x >>= k) h Q ↔ LeanVM.RpmVcv.AdmissibleVm h x ∧ ∀ y, DuplexP (k y) (y :: h) Q :=
  Iff.rfl

end Rules

/-! ## The sponge -/

theorem duplexP_duplex {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) :
    DuplexP (duplex LeanVM.callKeccakF1600 sp) h fun sp' h' ↦ sp'.state ∈ h' := by
  simp only [duplex]
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨LeanVM.RpmVcv.admissibleVm_duplexInput hs, fun y ↦ List.mem_cons_self⟩

theorem duplexP_absorb {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) (x : E) (tag : ℕ) :
    DuplexP (LeanVM.Protocol.Compile.absorb LeanVM.callKeccakF1600 sp x tag) h fun sp' h' ↦ sp'.state ∈ h' := by
  simp only [LeanVM.Protocol.Compile.absorb]
  split
  · exact (duplexP_duplex hs).bind fun sp' h' hsp ↦ hsp
  · exact hs

theorem duplexP_squeeze {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) :
    DuplexP (squeeze LeanVM.callKeccakF1600 sp) h fun r h' ↦ r.2.state ∈ h' := by
  simp only [squeeze]
  split
  · exact hs
  · exact (duplexP_duplex hs).bind fun sp' h' hsp ↦ hsp

/-- A proof of work's nonce: an absorption, then one permutation of the sponge. -/
theorem duplexP_absorbNonce {h : List KeccakState} {sp : Sponge} (hs : sp.state ∈ h) (n : E) :
    DuplexP (absorbNonce LeanVM.callKeccakF1600 sp n) h fun r h' ↦ r.2.state ∈ h' := by
  simp only [absorbNonce]
  exact (duplexP_absorb hs _ _).bind fun sp' h' hsp ↦ (duplexP_duplex hsp).bind
    fun sp'' h'' hsp' ↦ hsp'

/-! ## The honest prover -/

/-- The nonce search keeps the discipline, and the sponge it searches at. -/
theorem duplexP_searchM (bits : ℕ) {h : List KeccakState} {sp : Sponge}
    (hs : sp.state ∈ h) :
    ∀ (count n : ℕ), DuplexP (searchM LeanVM.callKeccakF1600 bits sp n count) h fun _ h' ↦ sp.state ∈ h'
  | 0, _ => hs
  | count + 1, n => by
    simp only [searchM]
    refine (duplexP_absorbNonce hs _).grow.bind fun r h' hr ↦ ?_
    split
    · exact hr.2 hs
    · exact duplexP_searchM bits (hr.2 hs) count (n + 1)

theorem duplexP_findNonceBelow (bits : ℕ) {h : List KeccakState} {sp : Sponge}
    (hs : sp.state ∈ h) (fuel : ℕ) :
    DuplexP (findNonceBelow LeanVM.callKeccakF1600 bits sp fuel) h fun _ h' ↦ sp.state ∈ h' := by
  simp only [findNonceBelow]
  exact duplexP_searchM bits hs _ _

end LeanPcs.Protocol.Rpm

end
