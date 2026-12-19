-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsAccept.lean` and `PcsStaging.lean` (today's protocol) to v5z; leanerVM
-- (https://github.com/Verified-zkEVM/leanerVM, branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0): the two calls
-- answered by functions (`totalImpl`).
import Completeness5.WithHash5
import Completeness5.Duplex5
import E2ECompleteness.PcsAccept

/-!
# v5c's prover bridge on the staged run

At every hash function `H` and permutation `F`, on v5z's staged run (`stagedRun5`, `Defs.lean`), given the stages'
run there (**`StagesAt5`**: stage A returns `x`, `s₁ = H(s₀ ‖ W)`, stage B returns `some y`, `s₂ = H(s₁ ‖ T)`) and
challenges `α = chal s₁ ∉ A`, `s = chal s₂ ∉ S α` for which the honest tables satisfy the claims
(**`HonestClaims5 A S`**):

* **`stageB5_some`**: off `α ∈ A` stage B returns `T`'s commitment (the prover does not fail there);
* **`tailReduces5`** (Red): the prover's reduction returns claims;
* **`tailAccepts5`** (Acc): when the prover's tail returns a proof, the verifier accepts it;

by the WHIR opening's completeness (`opening_ok`, `PcsAccept.lean`) on the three tables (`W`: `2^26` words, the
index: `2^24`, `T`: `2^28`; `honestW_size`, `wiringTable5_size`, `honestT_size`) at the claims' points
(`claimsAt5_lengths`). The prover's and the verifier's reductions are the chain (`reduceWith5H_eq_chain`): the
label's hash `s₀`, `s₁`, `s₂`, then two squeezes (`t, r`), which `HonestClaims5` quantifies over.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Prover (Tree)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript
open E2ECompleteness (runAt)
open E2ECompleteness.Pcs (startWithH squeezeWithH commitmentWithH proveClaimWithH checkAllWithH in3
  readCommitment_of foldl_absorb simulateQ_commitmentWithH simulateQ_proveClaimWithH id_bind' id_pure'
  checkAll_true opening_ok coefficients_size' membership_logRows)
open scoped ENNReal

set_option autoImplicit false

-- The membership circuit is a closed term of `2^22` rows: never evaluate it.
attribute [local irreducible] PcsQuotient.membershipBuilder PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5

-- `T`'s data is a closed computation over the deployed circuit: never evaluate it (`Duplex5.lean`, `stageB5_eq`).
attribute [local irreducible] tableData honestTData

/-! The helpers live in `PcsQuotient5.Accept5`. -/
namespace Accept5

/-! ## The deployed sizes -/

theorem hc5_logRows : hc5.logRows = 22 := membership5_logRows

theorem hc5_cellVars : hc5.cellVars = 24 := by
  rw [HalfCircuit.cellVars, hc5_logRows]

theorem supported_hc5 : Supported hc5.logRows := by
  rw [hc5_logRows]; decide

theorem columnCoeffs_size (cells : Array K) :
    (columnCoeffs hc5 cells).1.size = 2 ^ 23 ∧ (columnCoeffs hc5 cells).2.size = 2 ^ 23 := by
  simp [columnCoeffs, coefficients_size', hc5_cellVars]

/-- **`W` has `2^26` words.** -/
theorem honestW_size (w : Secret) (coins : V5zCore.Coins5) :
    (honestW w coins).size = 2 ^ (hc5.cellVars + 2) := by
  have h := columnCoeffs_size (honestCells w coins)
  simp only [honestW, witnessTable5, MaskHA.embed, Array.size_ofFn, Array.size_append, honestUV, h.1, h.2,
    hc5_cellVars]
  norm_num

/-- **The index has `2^24` words.** -/
theorem wiringTable5_size : hc5.wiringTable5.size = 2 ^ hc5.cellVars := by
  simp only [HalfCircuit.wiringTable5, HalfCircuit.sigmaCoeffs, HalfCircuit.sigmaVals, coefficients_size',
    Array.size_ofFn, Array.size_append, hc5_cellVars]
  norm_num

/-- **`T` has `2^28` words.** -/
theorem honestT_size (coins : V5zCore.Coins5) (dt : MaskKer.TData) :
    (honestT coins dt).size = 2 ^ (hc5.cellVars + 4) := by
  simp only [honestT, MaskKer.embed, Array.size_ofFn, hc5_cellVars]

/-- **The claims' points**: `W`'s `26` coordinates, the index's `24`, `T`'s `28`. -/
theorem claimsAt5_lengths {stmt : Statement} {α s t r : E} {vals : Fin 3 → E} {nU nV : E} {cl : Claims}
    (h : claimsAt5 hc5.logRows stmt α s t r vals nU nV = some cl) :
    cl.witness.point.length = hc5.cellVars + 2 ∧ cl.wiring.point.length = hc5.cellVars ∧
      cl.copy.point.length = hc5.cellVars + 4 := by
  rw [hc5_logRows] at h
  rw [hc5_cellVars]
  unfold claimsAt5 at h
  simp only at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_, ?_⟩ <;> simp [MaskHA.embedPoint, MaskKer.point, coords5, cellVars, MaskKer.kernelBits]
    omega

/-! ## The calls answered by functions -/

section Stages

variable (H : Bytes → Digest) (F : KeccakState → KeccakState)

theorem runAt_reduceWith5H (lr : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    runAt H F (reduceWith5H callKeccak256 lr index stmt p) = reduceWith5H (m := Id) H lr index stmt p := by
  rw [runAt, simulateQ_reduceWith5H, implH_totalImpl]

theorem runAt_verifyWith5H (lr : ℕ) (index : Commitment) (stmt : Statement) (π : Proof5) :
    runAt H F (verifyWith5H callKeccak256 callKeccakF1600 lr index stmt π) =
      verifyWith5H (m := Id) H F lr index stmt π := by
  rw [runAt, simulateQ_verifyWith5H, implH_totalImpl, implF_totalImpl]

/-- **Stage A at functions.** -/
theorem stageA5_id (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) :
    runAt H F (stageA5 stmt w coins) =
      ((runAt H F (Prod.snd <$> setupWith5H callKeccak256),
        (commitmentWithH (m := Id) H hc5.cellVars hc5.wiringTable5).1,
        (commitmentWithH (m := Id) H hc5.cellVars hc5.wiringTable5).2,
        (commitmentWithH (m := Id) H (hc5.cellVars + 2) (honestW w coins)).1,
        (commitmentWithH (m := Id) H (hc5.cellVars + 2) (honestW w coins)).2),
      H (label5 (commitmentWithH (m := Id) H hc5.cellVars hc5.wiringTable5).2 stmt),
      .of (commitmentWithH (m := Id) H (hc5.cellVars + 2) (honestW w coins)).2) := by
  simp only [stageA5, runAt, simulateQ_bind, simulateQ_pure, simulateQ_commitmentWithH, simulateQ_queryH,
    implH_totalImpl]
  rfl

/-- The setup's commitment is the prover's index commitment. -/
theorem setup5_index :
    runAt H F (Prod.snd <$> setupWith5H callKeccak256) =
      (commitmentWithH (m := Id) H hc5.cellVars hc5.wiringTable5).2 := by
  rw [runAt, simulateQ_map, setupWith5H, simulateQ_commitmentWithH, implH_totalImpl]
  rfl

set_option linter.auxLemma false in
/-- Stage B's body (`stageB5_eq`) at data `some dt`. -/
theorem stageB5Body_some (coins : V5zCore.Coins5) (dt : MaskKer.TData) :
    runAt H F (stageB5.match_1 (fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars)))
        (some dt) (fun _ ↦ pure none) fun dt ↦ (do
        let __x ← commitmentWithH callKeccak256 (hc5.cellVars + 4) (honestT coins dt)
        completenessExperiment5.match_3 (fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars))) __x
          fun tTree tCom ↦ pure (some ((dt, tTree, tCom), CommitmentScalars.of tCom)))) =
      some ((dt, (commitmentWithH (m := Id) H (hc5.cellVars + 4) (honestT coins dt)).1,
        (commitmentWithH (m := Id) H (hc5.cellVars + 4) (honestT coins dt)).2),
        .of (commitmentWithH (m := Id) H (hc5.cellVars + 4) (honestT coins dt)).2) := by
  simp only [runAt, simulateQ_bind, simulateQ_pure, simulateQ_commitmentWithH, implH_totalImpl]
  rfl

/-- **Stage B at functions**, where `T`'s data exists (by its body, `stageB5_eq`: `honestTData` is never
evaluated). -/
theorem stageB5_id (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) (a : AuxA5) (s₁ : Digest)
    {dt : MaskKer.TData} (hd : honestTData stmt w coins (challengeOf s₁) = some dt) :
    runAt H F (stageB5 stmt w coins a s₁) =
      some ((dt, (commitmentWithH (m := Id) H (hc5.cellVars + 4) (honestT coins dt)).1,
        (commitmentWithH (m := Id) H (hc5.cellVars + 4) (honestT coins dt)).2),
        .of (commitmentWithH (m := Id) H (hc5.cellVars + 4) (honestT coins dt)).2) := by
  rw [stageB5_eq]
  beta_reduce
  rw [hd]
  exact stageB5Body_some H F coins dt

end Stages

/-! ## The reduction is the chain -/

/-- **The reduction on commitments it names** is the chain: the label's hash `s₀`, `α`'s query `s₁ = H(s₀ ‖ W)`,
`s`'s `s₂ = H(s₁ ‖ T)`, then the values absorbed and `t`'s, `r`'s queries, then the claims. -/
theorem reduceWith5H_eq_chain {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest)
    {lr : ℕ} (hS : Supported lr) (index : Commitment) (stmt : Statement) (cw ct : Commitment)
    (vals : Fin 3 → E) (nU nV : E) :
    reduceWith5H H lr index stmt ⟨.of cw, .of ct, vals, nU, nV⟩ = do
      let s₀ ← H (label5 index stmt)
      let s₁ ← H (in3 s₀ (.of cw))
      let s₂ ← H (in3 s₁ (.of ct))
      let s₃ ← H (digestBytes s₂ ++ (List.ofFn vals ++ [nU, nV]).flatMap scalarBytes)
      let s₄ ← H (digestBytes s₃)
      return (claimsAt5 lr stmt (challengeOf s₁) (challengeOf s₂) (challengeOf s₃) (challengeOf s₄)
        vals nU nV).map fun claims ↦ ⟨⟨cw, ct⟩, claims⟩ := by
  simp only [reduceWith5H, hS, not_true_eq_false, ite_false, startWithH, squeezeWithH,
    readCommitment_of, bind_assoc, pure_bind, foldl_absorb]
  simp only [Chain.absorbCommitment, Chain.absorb, List.nil_append, List.cons_append,
    List.append_nil, in3, CommitmentScalars.stream, CommitmentScalars.of,
    List.flatMap_nil, List.flatMap_cons, List.flatMap_append, List.append_assoc]

/-- **The reduction at functions, on the run's states**: claims at the run's `α`, `s`, `t = chal s₃` (`s₃` the
hash of `s₂`'s digest and the values) and some `r`. -/
theorem reduce5_core (H : Bytes → Digest) (stmt : Statement) (index cw ct : Commitment) (s₀ s₁ s₂ : Digest)
    (vals : Fin 3 → E) (nU nV : E)
    (h₀ : H (label5 index stmt) = s₀) (h₁ : H (in3 s₀ (.of cw)) = s₁) (h₂ : H (in3 s₁ (.of ct)) = s₂) :
    ∃ r : E, reduceWith5H (m := Id) H hc5.logRows index stmt ⟨.of cw, .of ct, vals, nU, nV⟩ =
      (claimsAt5 hc5.logRows stmt (challengeOf s₁) (challengeOf s₂)
        (challengeOf (H (digestBytes s₂ ++ (List.ofFn vals ++ [nU, nV]).flatMap scalarBytes))) r vals nU nV).map
        fun claims ↦ ⟨⟨cw, ct⟩, claims⟩ := by
  rw [reduceWith5H_eq_chain (m := Id) H supported_hc5]
  subst h₀ h₁ h₂
  exact ⟨_, rfl⟩

/-- **The third challenge's input**: `s₂`'s digest and the honest revealed values at `s = chal s₂`, `t = chal` of its
hash. -/
def tQuery5 (w : Secret) (coins : V5zCore.Coins5) (s₂ : Digest) : Bytes :=
  digestBytes s₂ ++ (List.ofFn (honestVals w coins (challengeOf s₂)).1 ++
    [(honestVals w coins (challengeOf s₂)).2.1, (honestVals w coins (challengeOf s₂)).2.2]).flatMap scalarBytes

/-- **`t` is not degenerate**: `1 + t + s ≠ 0` (the verifier's `Degenerate`), at a hash function `H`. -/
def TOk5 (w : Secret) (coins : V5zCore.Coins5) (H : Bytes → Digest) (s₂ : Digest) : Prop :=
  1 + challengeOf (H (tQuery5 w coins s₂)) + challengeOf s₂ ≠ 0

end Accept5

open Accept5

/-! ## The stages, (Red), (Acc) -/

/-- **The stages at a hash function and a permutation**: stage A returns `x`, `s₁ = H(s₀ ‖ W)`, stage B returns
`some y`, `s₂ = H(s₁ ‖ T)`. -/
structure StagesAt5 (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) (H : Bytes → Digest)
    (F : KeccakState → KeccakState) (x : AuxA5 × Digest × CommitmentScalars) (s₁ : Digest)
    (y : AuxB5 × CommitmentScalars) (s₂ : Digest) : Prop where
  hA : runAt H F (stageA5 stmt w coins) = x
  h₁ : H (in3 x.2.1 x.2.2) = s₁
  hB : runAt H F (stageB5 stmt w coins x.1 s₁) = some y
  h₂ : H (in3 s₁ y.2) = s₂

section Bridge

variable {A : Finset E} {S : E → Finset E} (hH : HonestClaims5 A S)
include hH

/-- **Stage B does not fail off `α ∈ A`.** -/
theorem stageB5_some {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (coins : V5zCore.Coins5)
    (H : Bytes → Digest) (F : KeccakState → KeccakState) (a : AuxA5) (s₁ : Digest)
    (hα : challengeOf s₁ ∉ A) : ∃ y, runAt H F (stageB5 stmt w coins a s₁) = some y := by
  obtain ⟨dt, hdt, -⟩ := hH stmt w hrel coins _ hα
  exact ⟨_, stageB5_id H F stmt w coins a s₁ hdt⟩

/-- **(Red)**: at non-degenerate challenges the prover's reduction returns claims. -/
theorem tailReduces5 {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (coins : V5zCore.Coins5)
    (H : Bytes → Digest) (F : KeccakState → KeccakState) {x : AuxA5 × Digest × CommitmentScalars}
    {s₁ : Digest} {y : AuxB5 × CommitmentScalars} {s₂ : Digest} (hst : StagesAt5 stmt w coins H F x s₁ y s₂)
    (hα : challengeOf s₁ ∉ A) (hs : challengeOf s₂ ∉ S (challengeOf s₁)) (ht : TOk5 w coins H s₂) :
    ∃ r, runAt H F (reduceWith5H callKeccak256 hc5.logRows x.1.2.2.1 stmt (proofOf5 w coins x.1 y.1 s₂)) =
      some r := by
  obtain ⟨hA, h₁, hB, h₂⟩ := hst
  rw [stageA5_id] at hA
  subst hA
  obtain ⟨dt, hdt, hcl⟩ := hH stmt w hrel coins _ hα
  rw [stageB5_id H F stmt w coins _ s₁ hdt, Option.some.injEq] at hB
  subst hB
  dsimp only at h₁ h₂ ⊢
  rw [runAt_reduceWith5H]
  obtain ⟨r, hred⟩ := reduce5_core H stmt _ _ _ _ s₁ s₂ (honestVals w coins (challengeOf s₂)).1
    (honestVals w coins (challengeOf s₂)).2.1 (honestVals w coins (challengeOf s₂)).2.2 rfl h₁ h₂
  obtain ⟨cl, hcl', -⟩ := hcl _ hs _ r ht
  unfold tQuery5 at hcl'
  rw [hcl', Option.map_some] at hred
  exact ⟨_, hred⟩

set_option maxHeartbeats 2000000 in
/-- **(Acc)**: at non-degenerate challenges, when the prover's tail returns a proof, the verifier accepts it. -/
theorem tailAccepts5 {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (coins : V5zCore.Coins5)
    (H : Bytes → Digest) (F : KeccakState → KeccakState) {x : AuxA5 × Digest × CommitmentScalars}
    {s₁ : Digest} {y : AuxB5 × CommitmentScalars} {s₂ : Digest} (hst : StagesAt5 stmt w coins H F x s₁ y s₂)
    (hα : challengeOf s₁ ∉ A) (hs : challengeOf s₂ ∉ S (challengeOf s₁)) (ht : TOk5 w coins H s₂) (π : Proof5)
    (hπ : runAt H F (proverTail5 stmt w coins x.1 y.1 s₂) = some π) :
    runAt H F (verifyWith5H callKeccak256 callKeccakF1600 hc5.logRows x.1.1 stmt π) = true := by
  obtain ⟨hA, h₁, hB, h₂⟩ := hst
  rw [stageA5_id] at hA
  generalize hcI : commitmentWithH (m := Id) H hc5.cellVars hc5.wiringTable5 = cI at hA
  generalize hcW : commitmentWithH (m := Id) H (hc5.cellVars + 2) (honestW w coins) = cW at hA
  subst hA
  obtain ⟨dt, hdt, hcl⟩ := hH stmt w hrel coins _ hα
  rw [stageB5_id H F stmt w coins _ s₁ hdt, Option.some.injEq] at hB
  generalize hcT : commitmentWithH (m := Id) H (hc5.cellVars + 4) (honestT coins dt) = cT at hB
  subst hB
  dsimp only at h₁ h₂ hπ ⊢
  obtain ⟨r, hred⟩ := reduce5_core H stmt cI.2 cW.2 cT.2 _ s₁ s₂ (honestVals w coins (challengeOf s₂)).1
    (honestVals w coins (challengeOf s₂)).2.1 (honestVals w coins (challengeOf s₂)).2.2 rfl h₁ h₂
  obtain ⟨cl, hcl', hW, hσ, hT⟩ := hcl _ hs _ r ht
  unfold tQuery5 at hcl'
  have hlen := claimsAt5_lengths hcl'
  rw [hcl', Option.map_some] at hred
  -- The prover's tail.
  simp only [proverTail5, proofOf5, runAt, simulateQ_bind, simulateQ_reduceWith5H, implH_totalImpl] at hπ
  rw [hred] at hπ
  simp only [id_bind', simulateQ_bind, simulateQ_proveClaimWithH, implH_totalImpl, implF_totalImpl] at hπ
  split at hπ
  swap
  · simp at hπ
  rename_i oW hoW
  simp only [id_bind', simulateQ_bind, simulateQ_proveClaimWithH, implH_totalImpl, implF_totalImpl] at hπ
  split at hπ
  swap
  · simp at hπ
  rename_i oσ hoσ
  simp only [id_bind', simulateQ_bind, simulateQ_proveClaimWithH, implH_totalImpl, implF_totalImpl] at hπ
  split at hπ
  swap
  · simp at hπ
  rename_i oT hoT
  simp only [id_pure', simulateQ_pure, Option.some.injEq] at hπ
  subst hπ
  -- The verifier.
  have hidx : runAt H F (Prod.snd <$> setupWith5H callKeccak256) = cI.2 := by
    rw [← hcI]; exact setup5_index H F
  rw [runAt_verifyWith5H, hidx]
  unfold verifyWith5H
  dsimp only
  rw [hred]
  simp only [id_bind']
  have hr : ∀ n, n ∈ [hc5.cellVars, hc5.cellVars + 2, hc5.cellVars + 4] → minVars ≤ n ∧ n ≤ maxVars := by
    rw [hc5_cellVars]; decide
  subst hcI hcW hcT
  apply checkAll_true
  intro e he
  simp only [Reduced.checks, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact opening_ok H F _ _ (hr _ (by simp)) _ (honestW_size w coins) _ hlen.1 hW hoW
  · exact opening_ok H F _ _ (hr _ (by simp)) _ wiringTable5_size _ hlen.2.1 hσ hoσ
  · exact opening_ok H F _ _ (hr _ (by simp)) _ (honestT_size coins dt) _ hlen.2.2 hT hoT

end Bridge

/-! ## Axioms -/

/-- info: 'PcsQuotient5.Accept5.claimsAt5_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.Accept5.claimsAt5_lengths

/-- info: 'PcsQuotient5.Accept5.reduceWith5H_eq_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.Accept5.reduceWith5H_eq_chain

/-- info: 'PcsQuotient5.stageB5_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.stageB5_some

/-- info: 'PcsQuotient5.tailReduces5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.tailReduces5

/-- info: 'PcsQuotient5.tailAccepts5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.tailAccepts5

end PcsQuotient5
