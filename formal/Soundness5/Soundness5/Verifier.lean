-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/EndToEnd/Soundness/PcsVerifier.lean` of this repository (`restOf`, `conv0`, `claimsD_conv`,
-- `verifyWithH_eq_contD`, `RootsOK`, `reduceWithH_none`, `verifyWithH_reject`) to v5z; `stmtOf_bytes`,
-- `hash256_eq`, `optV_gate`, `gated3` and the opening's bridge (`pcsOpeningWithH_eq_O`) are today's.
import Soundness5.Chain
import Soundness5.DExp
import Soundness.PcsVerifier

/-!
# v5z's verifier is the deployed run's

v5z's verifier with Keccak-256 and Keccak-f[1600] the two calls (`verifyWithH5 callKeccak256 callKeccakF1600`), on
the index commitment `index`:

* **`verifyWithH5_eq_contD5`**: on a proof whose two roots' scalars name digests, it is `SoundPcs5`'s chain and
  three gated openings (`contD5`, the verdict) on the converted proof (`rootProofOf5`, `restOf5`);
* **`verifyWithH5_reject`**: on another proof it rejects, whatever the calls answer.
-/

set_option linter.unusedSectionVars false

open OracleSpec OracleComp

namespace PcsKS5

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open QuotientRpm QuotientSecurity Compose ComposePcs ComposePcs5 PcsQuotient PcsQuotient.Transcript PcsQuotient5
open WhirBridge.Pcs SoundPcs SoundPcs5

/-- **The claims' points have their commitments' numbers of variables**: `W`'s `26`, the index's `24`, `T`'s `28`. -/
theorem claimsAt5_len_eq {stmt : Statement} {α s c0 c23 r : E} {vals : Fin 4 → E} {nU nV : E}
    {cl : Claims} (h : claimsAt5 22 stmt α s c0 c23 r vals nU nV = some cl) :
    cl.witness.point.length = 26 ∧ cl.wiring.point.length = 24 ∧ cl.copy.point.length = 28 :=
  PcsKS5.VH.claimsAt5_lengths (by norm_num) h

/-! ## The proof, converted -/

/-- The three openings' proofs. -/
def restOf5 (proof : Proof5) : Rest :=
  ⟨proof.openings.witness, proof.openings.wiring, proof.openings.copy⟩

/-- **A statement and a proof as `dExp5`'s adversary outputs them** (its index commitment any: the setup's is put
there, `setc5`). -/
def conv5 (a : Statement × Proof5) : RootProof5 E × Rest :=
  (rootProofOf5 ⟨default, 0⟩ a.1 a.2.reduction, restOf5 a.2)

theorem setc5_conv5 (index : Commitment) (a : Statement × Proof5) :
    setc5 (toB index.root, index.ood) (conv5 a) = (rootProofOf5 index a.1 a.2.reduction, restOf5 a.2) := rfl

theorem claimsD5_conv (index : Commitment) (stmt : Statement) (proof : Proof5) (tA : Transcript)
    (ch : Chals5 E) :
    claimsD5 ⟨rootProofOf5 index stmt proof.reduction, restOf5 proof, tA, ch⟩ =
      claimsAt5 22 stmt ch.α ch.s ch.c0 ch.c23 ch.r proof.reduction.vals proof.reduction.nextU
        proof.reduction.nextV := by
  unfold claimsD5
  simp only [rootProofOf5, PcsKS.stmtOf_bytes]

/-- **v5z's verifier is the deployed run's chain and three gated openings**, on a proof whose two roots' scalars
name digests (for any index in the wire: the chain reads only its limbs). -/
theorem verifyWithH5_eq_contD5 (I : Kc5.Index Kc5Deployed.deployedParams5) (index : Commitment)
    (stmt : Statement) (proof : Proof5) (rW rT : Digest)
    (hW : rootOfHalves proof.reduction.witness.root = some rW)
    (hT : rootOfHalves proof.reduction.table.root = some rT) (tA : Transcript) :
    PcsKS5.VH.verifyWithH5 callKeccak256 callKeccakF1600 22 index stmt proof =
      Prod.snd <$> contD5 (pcsWire5 I) pcsOpen (rootProofOf5 index stmt proof.reduction, restOf5 proof) tA := by
  unfold PcsKS5.VH.verifyWithH5 contD5
  rw [reduceWithH5_eq_chain5 I callKeccak256 index stmt proof.reduction rW rT hW hT,
    bind_map_left, map_bind, PcsKS.hash256_eq]
  refine bind_congr fun ch => ?_
  rw [Functor.map_map]
  simp only [id_map']
  have hcd := claimsD5_conv index stmt proof tA ch
  rcases hcl : claimsAt5 22 stmt ch.α ch.s ch.c0 ch.c23 ch.r proof.reduction.vals proof.reduction.nextU
      proof.reduction.nextV with _ | cl
  · rw [hcl] at hcd
    simp [verS5, inW5, inσ5, inT5, hcd, optV, SoundPcs.gate]
  · rw [hcl] at hcd
    obtain ⟨l1, l2, l3⟩ := claimsAt5_len_eq hcl
    simp only [Option.map_some, Reduced.checks, PcsKS.VH.checkAllWithH,
      PcsKS.pcsOpeningWithH_eq_O callKeccak256 callKeccakF1600 _ cl.witness l1,
      PcsKS.pcsOpeningWithH_eq_O callKeccak256 callKeccakF1600 _ cl.wiring l2,
      PcsKS.pcsOpeningWithH_eq_O callKeccak256 callKeccakF1600 _ cl.copy l3]
    simp only [verS5, inW5, inσ5, inT5, hcd, Option.bind_some, mkIn, l1, l2, l3, dite_true, PcsKS.optV_gate]
    rw [← PcsKS.gated3]
    simp only [optV, pcsOpen, pcsVerifierO, rootProofOf5, restOf5, LeanVM.Rpm.digestOfRpm_toRpm, hW, hT,
      Option.getD_some]

/-- The two roots' scalars name digests. -/
def RootsOK5 (p : V5zCore.ReductionProof5) : Prop :=
  (rootOfHalves p.witness.root).isSome ∧ (rootOfHalves p.table.root).isSome

/-- **A proof whose roots' scalars name no digests is rejected** by the reduction, whatever the calls answer. -/
theorem reduceWithH5_none (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5)
    (h : ¬ RootsOK5 p) :
    ∀ o ∈ support (PcsKS5.VH.reduceWithH5 callKeccak256 22 index stmt p), o = none := by
  have hS : Supported 22 := by decide
  intro o ho
  simp only [PcsKS5.VH.reduceWithH5, hS, not_true_eq_false, ↓reduceIte,
    PcsKS.VH.startWithH, PcsKS.VH.squeezeWithH, bind_assoc, pure_bind] at ho
  rw [mem_support_bind_iff] at ho
  obtain ⟨s₀, -, ho⟩ := ho
  rcases hw : rootOfHalves p.witness.root with _ | rW
  · simpa [readCommitment, hw] using ho
  simp only [readCommitment, hw, Option.map_some] at ho
  simp only [mem_support_bind_iff] at ho
  obtain ⟨s₁, -, ho⟩ := ho
  rcases ht : rootOfHalves p.table.root with _ | rT
  · simpa [ht] using ho
  exact absurd ⟨by simp [hw], by simp [ht]⟩ h

/-- **A proof whose roots' scalars name no digests is rejected**, whatever the calls answer. -/
theorem verifyWithH5_reject (index : Commitment) (stmt : Statement) (proof : Proof5)
    (h : ¬ RootsOK5 proof.reduction) :
    ∀ b ∈ support (PcsKS5.VH.verifyWithH5 callKeccak256 callKeccakF1600 22 index stmt proof), b = false := by
  intro b hb
  unfold PcsKS5.VH.verifyWithH5 at hb
  rw [mem_support_bind_iff] at hb
  obtain ⟨o, ho, hb⟩ := hb
  rw [reduceWithH5_none index stmt proof.reduction h o ho] at hb
  simpa using hb

end PcsKS5
