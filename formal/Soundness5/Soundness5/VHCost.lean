-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/EndToEnd/Soundness/PcsVHCost.lean` of this repository (`length_label`,
-- `qc_reduceWithH_bind`, `cost_verifyWithH`) to v5z; the calculus, the setup's commitment and the openings' cost
-- (`qc_*`, `comCost`, `vOpen`, `cost_checkAllWithH`) are today's.
import Soundness5.VH
import Soundness.PcsVHCost

/-!
# The block count of v5z's verifier and setup

The cost is weighted as today's (`hashBlocks`: a Keccak-256 of `n` bytes costs `⌊n / 136⌋ + 1`):

* **the reduction** (`qc_reduceWithH5_bind`): its six hashes, `7` blocks (the label `134` bytes, the two
  commitments' inputs `128` each, the values' `224` (two blocks), two `32`-byte states);
* **the verifier** (`cost_verifyWithH5`): then the three openings (`vOpen` each), `verifierPermCalls5 = 7 + 3 vOpen`;
* **the setup** (`qc_setupWithH5`): the index's commitment at `24` variables (`comCost 24`, as today's).
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Prover
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript PcsQuotient5 PcsKS.VH PcsKS.VH.Cost

set_option autoImplicit false

namespace PcsKS5.VH

open E2ECompleteness (length_digestBytes)

/-- The label: `134` bytes. -/
theorem length_label5 (index : Commitment) (stmt : Statement) : (label5 index stmt).length = 134 := by
  simp only [label5, List.length_append, length_digestBytes, length_elementBytes, Vector.length_toList]
  have h14 : protocolName5.length = 14 := by decide +kernel
  omega

/-- **The reduction's transcript**, then a continuation: the label (`134` bytes, one block), `α` after three
scalars (`128` bytes), `s` after three scalars (`128`), `c₀` after six values (`224` bytes, two blocks), `c₂₃`, `r`
after a state (`32` bytes each). -/
theorem qc_reduceWithH5_bind {β : Type} (logRows : ℕ) (index : Commitment) (stmt : Statement)
    (p : V5zCore.ReductionProof5) (f : Option Reduced → OracleComp KeccakCalls β) (b : ℕ)
    (hf : ∀ o, QC (f o) b) :
    QC (reduceWithH5 callKeccak256 logRows index stmt p >>= f) (7 + b) := by
  by_cases hs : Supported logRows
  · simp only [reduceWithH5, hs, not_true_eq_false, ↓reduceIte, startWithH, squeezeWithH,
      bind_assoc, pure_bind]
    refine (qc_H_le (k := 1) ?_).bind_le (b := 6 + b) (fun s₀ ↦ ?_) (by omega)
    · rw [length_label5]; omega
    split
    next w c₁ hc₁ =>
      have e₁ := (readCommitment_pending hc₁).2
      simp only [bind_assoc]
      refine (qc_H_le (k := 1) ?_).bind_le (b := 5 + b) (fun s₁ ↦ ?_) (by omega)
      · rw [length_squeezeIn, e₁]; simp
      split
      next h c₂ hc₂ =>
        have e₂ := (readCommitment_pending hc₂).2
        simp only [bind_assoc]
        refine (qc_H_le (k := 1) ?_).bind_le (b := 4 + b) (fun s₂ ↦ ?_) (by omega)
        · rw [length_squeezeIn, e₂]; simp
        refine (qc_H_le (k := 2) ?_).bind_le (b := 2 + b) (fun s₃ ↦ ?_) (by omega)
        · rw [length_squeezeIn]
          simp only [Chain.absorb, foldl_absorb, List.length_append, List.nil_append,
            List.length_ofFn, List.length_cons, List.length_nil]
          omega
        refine (qc_H_le (k := 1) ?_).bind_le (b := 1 + b) (fun s₄ ↦ ?_) (by omega)
        · simp [length_digestBytes]
        refine (qc_H_le (k := 1) ?_).bind_le (b := b) (fun s₅ ↦ ?_) (by omega)
        · simp [length_digestBytes]
        rw [pure_bind]
        exact hf _
      next => rw [pure_bind]; exact (hf none).mono (by omega)
    next => rw [pure_bind]; exact (hf none).mono (by omega)
  · simp only [reduceWithH5, hs, not_false_eq_true, ↓reduceIte, pure_bind]
    exact (hf none).mono (by omega)

/-- **v5z's verifier's block calls**: the reduction's `7`, three openings. -/
def verifierPermCalls5 : ℕ := 7 + 3 * vOpen

/-- **The verifier**: the reduction, then the three openings. -/
theorem cost_verifyWithH5 (logRows : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) :
    QC (verifyWithH5 callKeccak256 callKeccakF1600 logRows index stmt proof) verifierPermCalls5 := by
  unfold verifyWithH5 verifierPermCalls5
  refine qc_reduceWithH5_bind _ _ _ _ _ _ fun o ↦ ?_
  split
  · exact qc_pure _ _
  · exact (cost_checkAllWithH _).mono (by simp [Reduced.checks])

/-- **The setup**: the index's commitment at `24` variables. -/
theorem qc_setupWithH5 : QC (setupWithH5 callKeccak256) (comCost 24) :=
  qc_commitmentWithH _ _

end PcsKS5.VH
