-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsHashLen.lean` (today's protocol's stages) to v5z's (`stageA5`, `stageB5`);
-- leanerVM (https://github.com/Verified-zkEVM/leanerVM, branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0): the
-- Merkle tree with a hash (`buildTreeWithHash`).
import Completeness5.Chain5
import Completeness5.Duplex5
import E2ECompleteness.PcsHashLen

/-!
# What v5z's stages hash

Before `α` (stage A: the setup's, the prover's index and `W`'s commitments, `2^24` and `2^26` words, and the label)
and between `α` and `s` (stage B: `T`'s commitment, `2^28` words) the honest run hashes Merkle leaves (`512` bytes),
Merkle nodes (`64`), out-of-domain inputs (`46`) and the label `label5` (`14 + 32 + 24 + 32 + 32 = 134` bytes): never
`128` bytes, the length of the chain's inputs (`Good5`).

**`hashOK_setupWith5H`**, **`hashOK_stageA5`**, **`hashOK_stageB5`**.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript
open E2ECompleteness (HashOK hashOK_callKeccak256 length_digestBytes)
open E2ECompleteness.Pcs (CommitLen commitmentWithH hashOK_commitmentWithH length_elementBytes)

set_option autoImplicit false

-- The membership circuit is a closed term of `2^22` rows: never evaluate it.
attribute [local irreducible] PcsQuotient.membershipBuilder PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5

/-- The commitments' inputs (leaves, nodes, out-of-domain inputs) are not `128` bytes. -/
theorem good5_of_commitLen {m : Bytes} (h : CommitLen m) : Good5 m := by
  unfold CommitLen at h
  unfold Good5
  omega

theorem length_protocolName5 : protocolName5.length = 14 := by
  unfold protocolName5
  decide +kernel

/-- **v5z's label** is `14 + 32 + 24 + 32 + 32 = 134` bytes. -/
theorem length_label5_hl (index : Commitment) (stmt : Statement) : (label5 index stmt).length = 134 := by
  simp only [label5, List.length_append, length_digestBytes, length_elementBytes, Vector.length_toList,
    length_protocolName5]

theorem good5_label5 (index : Commitment) (stmt : Statement) : Good5 (label5 index stmt) := by
  unfold Good5
  rw [length_label5_hl]
  omega

/-- **The setup hashes no `128`-byte input.** -/
theorem hashOK_setupWith5H : HashOK Good5 (setupWith5H callKeccak256) :=
  hashOK_commitmentWithH (fun _ h ↦ good5_of_commitLen h) _ _

/-- Stage A's shape, its heavy arguments (the deployed circuit's tables) abstracted: three commitments and a
label. -/
theorem hashOK_stageA_gen (μ₀ μ₁ : ℕ) (t₀ t₁ : Array K) (lab : Commitment → Bytes) (hlab : ∀ i, Good5 (lab i)) :
    HashOK Good5 (do
      let idx ← Prod.snd <$> commitmentWithH callKeccak256 μ₀ t₀
      let (indexTree, index) ← commitmentWithH callKeccak256 μ₀ t₀
      let (wTree, wCom) ← commitmentWithH callKeccak256 μ₁ t₁
      let s₀ ← callKeccak256 (lab index)
      return (((idx, indexTree, index, wTree, wCom) : AuxA5), s₀, CommitmentScalars.of wCom)) := by
  have hP : ∀ m, CommitLen m → Good5 m := fun _ h ↦ good5_of_commitLen h
  refine HashOK.bind (HashOK.map _ (hashOK_commitmentWithH hP _ _)) fun _ ↦
    HashOK.bind (hashOK_commitmentWithH hP _ _) fun x ↦ ?_
  rcases x with ⟨_, _⟩
  refine HashOK.bind (hashOK_commitmentWithH hP _ _) fun y ↦ ?_
  rcases y with ⟨_, _⟩
  exact HashOK.bind (hashOK_callKeccak256 (hlab _)) fun _ ↦ HashOK.pure _ _

set_option linter.auxLemma false in
/-- Stage B's body hashes no `128`-byte input, for any data. -/
theorem hashOK_stageB5Body (coins : V5zCore.Coins5) (o : Option MaskKer.TData) :
    HashOK Good5 (stageB5.match_1 (fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars)))
        o (fun _ ↦ pure none) fun dt ↦ (do
        let __x ← commitmentWithH callKeccak256 (hc5.cellVars + 4) (honestT coins dt)
        completenessExperiment5.match_3 (fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars))) __x
          fun tTree tCom ↦ pure (some ((dt, tTree, tCom), CommitmentScalars.of tCom)))) := by
  have hP : ∀ m, CommitLen m → Good5 m := fun _ h ↦ good5_of_commitLen h
  rcases o with _ | dt
  · exact HashOK.pure _ _
  · exact HashOK.bind (hashOK_commitmentWithH hP _ _) fun x ↦ by rcases x with ⟨_, _⟩; exact HashOK.pure _ _

section Stages

variable (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5)

/-- **Stage A hashes no `128`-byte input**: three commitments and the label. -/
theorem hashOK_stageA5 : HashOK Good5 (stageA5 stmt w coins) := by
  unfold stageA5 setupWith5H
  exact hashOK_stageA_gen hc5.cellVars (hc5.cellVars + 2) hc5.wiringTable5 (honestW w coins) (fun i ↦ label5 i stmt)
    fun i ↦ good5_label5 i stmt

/-- **Stage B hashes no `128`-byte input**: `T`'s commitment, if any. Read through `stageB5_eq` (`Duplex5`), so
that the kernel never evaluates `T`'s data on the deployed circuit. -/
theorem hashOK_stageB5 : ∀ a s₁, HashOK Good5 (stageB5 stmt w coins a s₁) := by
  intro a s₁
  rw [stageB5_eq]
  exact hashOK_stageB5Body coins _

end Stages

/-- info: 'PcsQuotient5.hashOK_stageA5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hashOK_stageA5

/-- info: 'PcsQuotient5.hashOK_stageB5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hashOK_stageB5

end PcsQuotient5
