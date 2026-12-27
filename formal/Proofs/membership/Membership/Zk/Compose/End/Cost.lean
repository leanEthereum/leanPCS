-- New here: the calls of membership's zero-knowledge environments (`envW`, `envT`), worst case.
module

public import Membership.Zk.Compose.End.Games
public import Membership.Completeness.Tables
public import LeanPcs.Zk.Masked.Step.HashedLe
public import PcsUse.Cost
public import Membership.Soundness.Chals

/-!
# The calls of membership's zero-knowledge environments

leanPCS's steps apply to an environment of at most `Q` calls (`Environment.CallsAtMost`, the cost `envCost`: a coin
nothing, `H`, `π`, `π⁻¹` one, a reprogramming two). `envW` and `envT` (`Games.lean`) make the distinguisher's calls
and their own: the index's honest commitment and opening, `T`'s honest commitment and opening (`envW`) or `W`'s
Merkle-lazy ones (`envT`), the transcript's chain (one call a block: the label, `α`'s and `s`'s steps one each, the
wide step two) and the verifier's run. Their own are at most `envCalls = 2^33`, for a statement whose resolved claim
has at most `claimLen` bytes (a label of one block, `128` bytes): **`envWWith_callsAtMost`**,
**`envTWith_callsAtMost`**.

The counts are those of the deployed shapes (`2^24`, `2^26`, `2^28` words at rate `1/2`), from `PcsUse.Cost`'s
(`commitH_cost'`, `proveH_cost'`, `zkCommitH_cost'`, `zkProveStopH_cost''` and their numbers by kernel evaluation of
the ladders) and, for `W`'s Merkle-lazy commitment and opening, from the driver's count with a reprogramming of `H`
at each opened leaf charged two calls (`lazyCommitE_cost'`, `lazyProveE_cost'`). The crude counts (`commitCalls`,
`openCalls`, …, for any shape) serve the masked prover's transfer (`Real/Cost.lean`).
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Protocol
  LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile Spec.Prover Spec.Verifier
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (History LazyCommitted LazyDriver Pick chain cost_bind_of_support length_of_mem_support_draws)
open LeanPcs.Zk.Calls (HashCost Costs PCost blocks cost_bind cost_pure)
open Spec.Prover (Script grindTries)
open LeanPcs.Protocol (findNonceBelow)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

-- The deployed index is a large computation: never unfold it.
attribute [local irreducible] deployedIndex

/-! ## The budgets -/

/-- The honest commitment's bound (`LeanPcs.Zk.Calls.commitH_cost`). -/
def commitCalls : Nat := 2 ^ 54 * 5 + 32

/-- `T`'s honest commitment on `zkAttempts` masks (`Calls.zkCommitH_cost`). -/
def tCommitCalls : Nat := 2 * (2 ^ 54 * 5 + 64)

/-- **The environments' own calls**: at most `2^33`. -/
def envCalls : Nat := 2 ^ 33

/-- The index's honest commitment at its shape (`commitCost_24`). -/
def indexCommitCalls : Nat := 5 * 2 ^ 19 + 24

/-- The index's honest opening at its shape (`openCost_24`). -/
def indexOpenCalls : Nat := 25 * 2 ^ 26 + 2 ^ 23

/-- `T`'s honest commitment on `zkAttempts` masks at its shape (`commitCost_28`). -/
def tCommitCallsD : Nat := 2 * (5 * 2 ^ 23 + 28 + 28)

/-- `T`'s stopped opening and the verifier's run at its shape (`openCost_28`, `foldsCost_28`). -/
def tOpenCalls : Nat := 31 * 2 ^ 26 + 2 ^ 25 + 2 ^ 15

/-- The label's blocks for a resolved claim of at most `claimLen` bytes: one (`14 + 40 + 74 = 128` bytes). -/
def labelBlocks : Nat := 1

section Generic

-- `LeanPcs.Zk.Masked.Calls`' counts are stated under a layout; any serves.

/-! ## The environment's oracles -/

/-- **An environment's tree hash and permutation** cost one call each: at most the blocks of the hash's message. -/
theorem hashCost_envOps : HashCost envCost envOps.hash envOps.perm where
  hash data := (Common.isWeightBound_query (spec := ESpec) envCost (.inl (.inr (.inl data)))).mono (by
    simp only [envCost, blocks]; omega)
  perm x := Common.isWeightBound_query (spec := ESpec) envCost (.inl (.inr (.inr (.forward x))))

/-- **Coins, then a continuation**: the coins cost nothing, and the continuation runs on a possible draw. -/
theorem liftE_liftCoins_bind_cost {α β : Type} (c : Rpm.Coins α) (f : α → OracleComp ESpec β) (E : Nat)
    (hf : ∀ a ∈ support c.toProbComp, Common.QueryCostAtMost (f a) envCost E) :
    Common.QueryCostAtMost (liftE (Rpm.liftCoins c) >>= f) envCost E := by
  induction c with
  | pure a => simpa [liftE, Rpm.liftCoins] using hf a (by simp)
  | query n k ih =>
    have e : liftE (Rpm.liftCoins (Rpm.Free.query n k)) >>= f =
        liftM (ESpec.query (.inl (.inl n))) >>= fun i ↦ liftE (Rpm.liftCoins (k i)) >>= f := by
      simp only [liftE, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askEnv, bind_assoc]
      rfl
    rw [e, Common.isWeightBound_query_bind_iff]
    refine ⟨Nat.zero_le _, fun i ↦ ?_⟩
    refine ih i fun a ha ↦ hf a ?_
    simp only [Rpm.Coins.toProbComp_query, mem_support_bind_iff]
    exact ⟨i, by simp, ha⟩

/-! ## The chain -/

/-! ### Over any oracles whose hash costs its blocks and whose permutation one -/

section AnyOracles

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {cost : ι → Nat}
  {H : List UInt8 → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}

/-- A chain on a label holds a 40-byte state and no bytes. -/
theorem mem_support_initWithG {label : Spec.Bytes} {chain : Chain}
    (h : chain ∈ support (Chain.initWith F label)) : chain.state.length = 40 ∧ chain.pending = [] := by
  unfold Chain.initWith Spec.Chain.chainStateWith Spec.Chain.chainRateWith at h
  simp only [bind_pure_comp, support_map, Set.mem_image] at h
  obtain ⟨_, ⟨_, ⟨s, -, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨by simp [Spec.Chain.stateBytes], rfl⟩

/-- A chain after a challenge holds a 40-byte state and no bytes. -/
theorem mem_support_sampleWithG {chain : Chain} {r : E × Chain} (h : r ∈ support (chain.sampleWith F)) :
    r.2.state.length = 40 ∧ r.2.pending = [] := by
  unfold Chain.sampleWith Spec.Chain.chainStateWith Spec.Chain.chainRateWith at h
  simp only [bind_pure_comp, support_map, Set.mem_image] at h
  obtain ⟨_, ⟨_, ⟨s, -, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨by simp [Spec.Chain.stateBytes], rfl⟩

variable (hc : HashCost cost H F)
include hc

/-- The chain's sponge absorbing `k + 1` blocks makes `k + 1` calls. -/
theorem spongeAbsorbWithG_cost (domain : UInt8) : ∀ (k : Nat) (st : KeccakState) (d : List UInt8),
    Common.QueryCostAtMost (Spec.Chain.spongeAbsorbWith F domain k st d) cost (k + 1)
  | 0, _, _ => hc.perm _
  | k + 1, _, _ => cost_bind (hc.perm _) (fun _ ↦ spongeAbsorbWithG_cost domain k _ _) (by omega)

/-- **The chain's hash** costs the blocks of its message. -/
theorem chainRateWithG_cost (data : Spec.Bytes) :
    Common.QueryCostAtMost (Spec.Chain.chainRateWith F data) cost (blocks data.length) := by
  unfold Spec.Chain.chainRateWith Spec.Chain.spongeStateWith
  exact (Common.isWeightBound_map _ (spongeAbsorbWithG_cost hc _ _ _ _)).mono (by unfold blocks; rfl)

/-- **The chain's state** costs the blocks of its message. -/
theorem chainStateWithG_cost (data : Spec.Bytes) :
    Common.QueryCostAtMost (Spec.Chain.chainStateWith F data) cost (blocks data.length) :=
  Common.isWeightBound_map _ (chainRateWithG_cost hc data)

/-- **The chain on a label** costs the blocks of the label. -/
theorem initWithG_cost (label : Spec.Bytes) :
    Common.QueryCostAtMost (Chain.initWith F label) cost (blocks label.length) := by
  unfold Chain.initWith
  exact cost_bind (chainStateWithG_cost hc label) (fun _ ↦ cost_pure _ 0) (by omega)

/-- **A challenge** from a fresh chain with at most `95` bytes absorbed costs one call. -/
theorem sampleWithG_cost {chain : Chain} (h1 : chain.state.length = 40) (h2 : chain.pending = []) {bytes : Spec.Bytes}
    (hb : bytes.length ≤ 95) : Common.QueryCostAtMost ((chain.absorb bytes).sampleWith F) cost 1 := by
  unfold Chain.sampleWith
  refine cost_bind (b := 0) (chainStateWithG_cost hc _) (fun _ ↦ cost_pure _ 0) ?_
  simp only [Chain.absorb, h2, List.nil_append, List.length_append, h1]
  unfold blocks
  omega

/-- **Two challenges of one step** from a fresh chain with at most `231` bytes absorbed cost two calls. -/
theorem sampleTwoWithG_cost {chain : Chain} (h1 : chain.state.length = 40) (h2 : chain.pending = [])
    {bytes : Spec.Bytes} (hb : bytes.length ≤ 231) :
    Common.QueryCostAtMost ((chain.absorb bytes).sampleTwoWith F) cost 2 := by
  unfold Chain.sampleTwoWith
  refine cost_bind (b := 0) (chainRateWithG_cost hc _) (fun _ ↦ cost_pure _ 0) ?_
  simp only [Chain.absorb, h2, List.nil_append, List.length_append, h1]
  unfold blocks
  omega

/-- **The verifier's run** (`verifyWith`) costs at most the label's blocks and four calls. -/
theorem verifyWithG_cost (index : Commitment) (statement : Statement) (stream : List E)
    (logRows : Nat) :
    Common.QueryCostAtMost (Spec.Membership.verifyWith F index statement stream logRows) cost
      (blocks (label index statement).length + 4) := by
  unfold Spec.Membership.verifyWith Spec.Membership.verifyBy
  split
  · exact cost_pure _ _
  refine cost_bind (a := blocks (label index statement).length + 4) (b := 0) ?_ (fun r ↦ ?_) (by omega)
  · unfold reduceWith reduceBy
    split
    · split
      · exact cost_pure _ _
      split
      · rename_i wR hw
        split
        · rename_i tR ht
          have hwl := Membership.Soundness.length_halvesRoot hw
          have htl := Membership.Soundness.length_halvesRoot ht
          refine LeanPcs.Zk.Calls.cost_bind_of_support (initWithG_cost hc _) fun c0 hc0 ↦ ?_
          obtain ⟨h1, h2⟩ := mem_support_initWithG hc0
          refine (LeanPcs.Zk.Calls.cost_bind_of_support (b := 3) (sampleWithG_cost hc h1 h2 (by simp [hwl]))
            fun r1 hr1 ↦ ?_).mono (by omega)
          obtain ⟨h1, h2⟩ := mem_support_sampleWithG hr1
          refine (LeanPcs.Zk.Calls.cost_bind_of_support (b := 2) (sampleWithG_cost hc h1 h2 (by simp [htl]))
            fun r2 hr2 ↦ ?_).mono (by omega)
          obtain ⟨h1, h2⟩ := mem_support_sampleWithG hr2
          exact (LeanPcs.Zk.Calls.cost_bind_of_support (b := 0) (sampleTwoWithG_cost hc h1 h2 (by simp))
            fun r3 _ ↦ cost_pure _ _).mono (by omega)
        · exact cost_pure _ _
      · exact cost_pure _ _
    · exact cost_pure _ _
  · rcases r with _ | reduced
    · exact cost_pure _ _
    · dsimp only
      split
      · split <;> exact cost_pure _ _
      · exact cost_pure _ _

end AnyOracles

/-- **The label's length**: the name, the IV, the resolved claim. -/
theorem label_length (index : Commitment) (statement : Statement) :
    (label index statement).length = 54 + statement.resolvedClaim.bytes.length := by
  unfold label
  simp only [List.length_append, Membership.Soundness.length_iv, Membership.Soundness.length_name]

/-- The label's blocks, for a resolved claim of at most `2^80` bytes. -/
def labelCalls : Nat := blocks (54 + 2 ^ 80)

/-- The label of a statement whose claim has at most `2^80` bytes is at most `labelCalls` blocks. -/
theorem blocks_label_le {statement : Statement} (hst : statement.resolvedClaim.bytes.length ≤ 2 ^ 80)
    (index : Commitment) : blocks (label index statement).length ≤ labelCalls := by
  rw [label_length]
  exact LeanPcs.Zk.Calls.blocks_mono (by omega)

/-- The label of a statement whose claim has at most `claimLen` bytes is one block. -/
theorem blocks_label_le_one {statement : Statement} (hst : statement.resolvedClaim.bytes.length ≤ claimLen)
    (index : Commitment) : blocks (label index statement).length ≤ labelBlocks := by
  rw [label_length]
  exact (LeanPcs.Zk.Calls.blocks_mono (by omega : 54 + statement.resolvedClaim.bytes.length ≤ 54 + claimLen)).trans
    (by decide)

/-- `W`'s or `T`'s root and answer: `64` bytes. -/
theorem sent_length (c : Commitment) : (digestBytes c.root ++ Spec.elementBytes c.oodValue).length = 64 := by
  simp [LeanPcs.Zk.Calls.digestBytes_length, Base.Keccak.length_elementBytes]

/-- **`α`** costs the label's blocks and one call. -/
theorem alphaE_cost (statement : Statement) (indexCom wCom : Commitment) :
    Common.QueryCostAtMost (alphaE statement indexCom wCom) envCost
      (blocks (label indexCom statement).length + 1) := by
  unfold alphaE
  refine LeanPcs.Zk.Calls.cost_bind_of_support (initWithG_cost hashCost_envOps _) fun chain hc ↦ ?_
  obtain ⟨h1, h2⟩ := mem_support_initWithG hc
  exact sampleWithG_cost hashCost_envOps h1 h2 (by rw [sent_length]; omega)

theorem mem_support_alphaE {statement : Statement} {indexCom wCom : Commitment} {r : E × Chain}
    (h : r ∈ support (alphaE statement indexCom wCom)) : r.2.state.length = 40 ∧ r.2.pending = [] := by
  unfold alphaE at h
  simp only [mem_support_bind_iff] at h
  obtain ⟨_, -, h⟩ := h
  exact mem_support_sampleWithG h

/-- **`s`, the revealed values and the claims** cost the label's blocks and five calls. -/
theorem claimsE_cost (statement : Statement) (indexCom wCom tCom : Commitment) {chain : Chain}
    (h1 : chain.state.length = 40) (h2 : chain.pending = []) (cols : Columns) :
    Common.QueryCostAtMost (claimsE statement indexCom wCom tCom chain cols) envCost
      (blocks (label indexCom statement).length + 5) := by
  unfold claimsE
  refine cost_bind (a := 1) (b := blocks (label indexCom statement).length + 4)
    (sampleWithG_cost hashCost_envOps h1 h2 (by rw [sent_length]; omega)) (fun _ ↦ ?_) (by omega)
  exact cost_bind (verifyWithG_cost hashCost_envOps _ _ _ _) (fun _ ↦ cost_pure _ 0) (by omega)

/-! ## The honest commitments and openings -/

/-- The bound of an honest opening (`LeanPcs.Zk.Calls.proveStopH_cost`'s): at most `2^81`. -/
def openCalls : Nat := 32 + 8 +
    (1 + 7 * LeanPcs.Zk.Calls.levelCost (LeanPcs.Zk.Calls.proverCosts grindTries 192 54 192))

/-- The bound of the verifier's run of an opening (`LeanPcs.Zk.Calls.verifyFoldsH_cost`'s). -/
def foldsCalls : Nat := 32 + 8 + (1 + 7 * LeanPcs.Zk.Calls.levelCost (LeanPcs.Zk.Calls.verifierCosts 54 192))

/-- The index's shape: `2^24` words at rate `1/2`. -/
theorem indexShapeD_eq : indexShapeD = ⟨24, 1⟩ := by
  simp only [indexShapeD, Completeness.deployedIndex_vars]
  rfl

/-- The index's shape is valid. -/
theorem indexShapeD_valid : indexShapeD.Valid := by
  rw [show indexShapeD = ⟨24, 1⟩ by simp [indexShapeD, Completeness.deployedIndex_vars]; rfl]
  decide

/-- **The honest opening** (`Prover.proveH`) costs at most `openCalls`, over any oracles whose hash
costs its blocks and whose permutation one. -/
theorem proveHG_cost {ι : Type} {spec : OracleSpec.{0, 0} ι} {cost : ι → Nat}
    {H : List UInt8 → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
    (hc : HashCost cost H F) {shape : Spec.LeanPcs.Shape} (hv : shape.Valid)
    (committed : Prover.Committed shape) (point : Vector E shape.n) :
    Common.QueryCostAtMost (Prover.proveH H F committed point grindTries) cost openCalls := by
  obtain ⟨first, rest, hl, hcr⟩ := LeanPcs.Zk.Calls.ladder_crude hv
  simp only [Prover.proveH, hl]
  have hn := hv.2.1
  unfold Spec.LeanPcs.maxVariables at hn
  have hcb := hcr.2
  refine cost_bind (a := 32) (b := 8 +
      (1 + 7 * LeanPcs.Zk.Calls.levelCost (LeanPcs.Zk.Calls.proverCosts grindTries 192 54 192)))
    ((LeanPcs.Zk.Calls.oodPointWith_cost hc _ _).mono hn) (fun _ ↦ ?_) (by unfold openCalls; omega)
  refine cost_bind (a := 8) (b := 1 + 7 *
      LeanPcs.Zk.Calls.levelCost (LeanPcs.Zk.Calls.proverCosts grindTries 192 54 192))
    ((LeanPcs.Zk.Calls.claimSeedWith_cost hc _ _ _).mono ?_) (fun _ ↦ ?_) le_rfl
  · have : blocks (90 + 24 * shape.n) ≤ blocks (90 + 24 * 32) := LeanPcs.Zk.Calls.blocks_mono (by omega)
    have h7 : blocks (90 + 24 * 32) = 7 := by decide
    omega
  refine LeanPcs.Zk.Calls.runFromH_cost hc grindTries 192 54 192 (post := fun _ ↦ True) _ _ _ _ _ ?_
    (LeanPcs.Zk.Calls.wordsLe_proveWhir _ _ _ _ _ fun l hm ↦ ?_)
  · refine (LeanPcs.Zk.Calls.verifyWhir_cost (c := LeanPcs.Zk.Calls.proverCosts grindTries 192 54 192) ?_
      (fun _ _ _ ↦ le_rfl)
      (le_refl _) (first :: rest) _ _ _ _ _ hn (fun l hm ↦ ⟨(hcb l hm).1, (hcb l hm).2.1⟩)
      (fun l hm ↦ ?_)).mono (fun _ h ↦ h) ?_
    · intro a b hab
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hab)) 2
    · have := (hcb l (List.mem_of_mem_tail hm)).2.2
      show _ ≤ 54
      omega
    · have := hcr.1
      have :=
          Nat.mul_le_mul_right (LeanPcs.Zk.Calls.levelCost (LeanPcs.Zk.Calls.proverCosts grindTries 192 54 192)) this
      show 1 + _ ≤ _
      omega
  · have := (hcb l (List.mem_of_mem_tail hm)).1
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
    omega

/-- **The index's commitment** costs at most `indexCommitCalls`. -/
theorem indexCommit_cost :
    Common.QueryCostAtMost (Prover.commitH envOps.hash envOps.perm indexShapeD
      (toWords (deployedIndex ()).vars (deployedIndex ()).table)) envCost indexCommitCalls :=
  (LeanPcs.Zk.Masked.Calls.commitH_cost' hashCost_envOps indexShapeD _).mono (by
    unfold indexCommitCalls
    rw [indexShapeD_eq]
    exact LeanPcs.Zk.Masked.Calls.commitCost_24)

/-- **The index's opening** costs at most `indexOpenCalls`. -/
theorem indexOpenE_cost (index : Option (Prover.Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    Common.QueryCostAtMost (indexOpenE index r) envCost indexOpenCalls := by
  unfold indexOpenE
  split
  · refine (LeanPcs.Zk.Masked.Calls.proveH_cost' hashCost_envOps indexShapeD_valid _ _ _).mono ?_
    unfold indexOpenCalls
    rw [indexShapeD_eq]
    exact LeanPcs.Zk.Masked.Calls.openCost_24
  · exact cost_pure _ _

/-- **The first phase** costs at most the index's commitment, and leaves `index`, the columns. -/
theorem prefixE_bind_cost {β : Type} (witness : Witness)
    (f : Option (Prover.Committed indexShapeD) × Columns → OracleComp ESpec β) (E : Nat)
    (hf : ∀ x, Common.QueryCostAtMost (f x) envCost E) :
    Common.QueryCostAtMost (prefixE witness >>= f) envCost (indexCommitCalls + E) := by
  unfold prefixE
  simp only [bind_assoc, pure_bind]
  refine cost_bind (a := indexCommitCalls) (b := E) indexCommit_cost (fun index ↦ ?_) (Nat.le_refl _)
  rw [show Security.Membership.uniformDraw Spec.Chacha.streamPadding paddingCount =
    Rpm.liftCoins (Security.LeanPcs.draws paddingCount Security.LeanPcs.uniformWord) from rfl]
  apply liftE_liftCoins_bind_cost
  intro _ _
  apply hf

end Generic

section T

/-- `T`'s shape is valid for the zero-knowledge layout. -/
theorem tValid : ZkValid tDataVars Spec.Frame.logInvRate :=
  ZkLayout.Valid.zk (show tZkLayout.Valid tDataVars Spec.Frame.logInvRate from ⟨rfl, rfl⟩)

/-- **`T`'s honest commitment** on its masks drawn costs at most `tCommitCallsD`, then the continuation. -/
theorem tCommit_bind_cost {β : Type} (data : Vector K tDataLen)
    (f : Option (Prover.Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) → OracleComp ESpec β) (E : Nat)
    (hf : ∀ x, Common.QueryCostAtMost (f x) envCost E) :
    Common.QueryCostAtMost (liftE (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2)))) >>= fun masks ↦
      maskedCommitH tZkLayout envOps.hash envOps.perm (n := tDataVars) Spec.Frame.logInvRate data masks >>= f) envCost
      (tCommitCallsD + E) := by
  refine liftE_liftCoins_bind_cost _ _ _ fun masks hmasks ↦ ?_
  have hlen : masks.length = zkAttempts := length_of_mem_support_draws _ _ masks hmasks
  refine cost_bind ((LeanPcs.Zk.Masked.Calls.zkCommitH_cost' (L := tZkLayout) hashCost_envOps _ data
    masks).mono ?_) hf le_rfl
  rw [hlen]
  have h := LeanPcs.Zk.Masked.Calls.commitCost_28
  show zkAttempts * (LeanPcs.Zk.Masked.Calls.commitCost ⟨28, 1⟩ + 28) ≤ tCommitCallsD
  unfold zkAttempts tCommitCallsD
  omega

/-- **`T`'s honest opening** costs at most `tOpenCalls`. -/
theorem tProve_cost (committed : Prover.Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) (p : Vector E tDataVars) :
    Common.QueryCostAtMost (zkProveStopH tZkLayout envOps.hash envOps.perm committed p grindTries) envCost
      tOpenCalls := by
  refine (LeanPcs.Zk.Masked.Calls.zkProveStopH_cost'' (L := tZkLayout) hashCost_envOps tValid committed p
    grindTries).mono ?_
  have h1 := LeanPcs.Zk.Masked.Calls.openCost_28
  have h2 := LeanPcs.Zk.Masked.Calls.foldsCost_28
  show LeanPcs.Zk.Masked.Calls.openCost grindTries ⟨28, 1⟩ + LeanPcs.Zk.Masked.Calls.foldsCost ⟨28, 1⟩ ≤ tOpenCalls
  unfold tOpenCalls
  omega

end T

/-! ## `W`'s Merkle-lazy commitment and opening in an environment

`Step/HashedLe.lean`'s counts (`lazyCommit_cost`, `lazyProve_cost`) for the game's calls, redone for an environment's
(`envOps`, `envCost`): the same, but a reprogramming of `H` at an opened leaf costs two calls, charged to the opening's
query in the driver's budget (`lazyCostsE`). -/

section LazyW

open Spec.LeanPcs.Prover LeanPcs.Prover
theorem liftE_liftCoins_cost {α : Type} (c : Rpm.Coins α) :
    Common.QueryCostAtMost (envOps.lift (Rpm.liftCoins c)) envCost 0 := by
  induction c with
  | pure a => trivial
  | query n k ih =>
    have e : envOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
        liftM (ESpec.query (.inl (.inl n))) >>= fun i ↦ envOps.lift (Rpm.liftCoins (k i)) := by
      simp only [envOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askEnv, liftE]
      rfl
    rw [e, Common.isWeightBound_query_bind_iff]
    exact ⟨Nat.zero_le _, fun i ↦ ih i⟩

/-- **A Merkle tree of `2^height` leaves** costs at most `2 · 2^height` queries of `H`, whatever
the leaves' lengths: a call of the tree hash is one query. -/
theorem buildTreeE_cost (height : Nat) (word : Word) :
    Common.QueryCostAtMost (Prover.buildTreeH envOps.hash height word) envCost
      (2 ^ height * 2) := by
  refine cost_bind (a := 2 ^ height * 1) (b := 2 ^ height) ?_ (fun _ ↦ cost_bind
    (LeanPcs.Zk.Calls.levelsH_cost hashCost_envOps _ _) (fun _ ↦ cost_pure _ 0) le_rfl)
    (by rw [Nat.mul_one, Nat.mul_two])
  have h := LeanPcs.Zk.Calls.arrayMapM_cost (w := envCost) (fun i ↦ hashLeafH envOps.hash (word i)) 1
    (Array.range (2 ^ height)) fun i _ ↦
      Common.isWeightBound_query (spec := ESpec) envCost (.inl (.inr (.inl _)))
  rw [Array.size_range] at h
  exact h

/-! ## The commitment -/

/-! ## The opening -/

/-- **The costs the driver's budget is spent at**, in an environment's calls: a read, a sample, a grind of
`grindTries` nonces, and a commitment of `2^h` leaves, each hash a call; an opening of `p` positions `2 p`, the
reprogrammings of `H` at the opened leaves. -/
def lazyCostsE : Costs where
  read := 1
  sample := 1
  grind := 2 * grindTries + 2
  commit h := 2 ^ h * 2 + 2
  query p := 2 * p
  height := 54
  width := 192

section DriverE

variable {A : Type}

/-- **The driver is within its budget**: it is stopped, or its program is within `b`. -/
def DriverOkE (b : Nat) (d : LazyDriver A) : Prop :=
  d.stopped = true ∨ PCost lazyCostsE (fun _ ↦ True) d.program b

/-- More budget, still within. -/
theorem DriverOkE.mono {b b' : Nat} {d : LazyDriver A} (h : DriverOkE b d) (hb : b ≤ b') :
    DriverOkE b' d :=
  h.imp_right fun h ↦ h.mono (fun _ h ↦ h) hb

/-- **A move costs at most `s` of `b` and leaves a driver within `b - s`.** -/
def StepOkE {α : Type} (b s : Nat) (x : OracleComp ESpec (α × LazyDriver A)) : Prop :=
  s ≤ b ∧ Common.QueryCostAtMost x envCost s ∧ ∀ z ∈ support x, DriverOkE (b - s) z.2

/-- A move that costs nothing. -/
theorem StepOkE.pure {α : Type} {b : Nat} (a : α) {d : LazyDriver A} (h : DriverOkE b d) :
    StepOkE b 0 (Pure.pure (a, d) : OracleComp ESpec (α × LazyDriver A)) :=
  ⟨Nat.zero_le _, trivial, fun z hz ↦ by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simpa using h⟩

/-- A move that stops the driver. -/
theorem StepOkE.stop {α : Type} {b : Nat} (a : α) (d : LazyDriver A) (q : Move Word)
    (r : q.Answer) :
    StepOkE b 0 (Pure.pure (a, d.stop.hear q r) : OracleComp ESpec (α × LazyDriver A)) :=
  StepOkE.pure a (Or.inl rfl)

/-- A step, then a step. -/
theorem StepOkE.bind {α β : Type} {b s₁ s₂ : Nat} {x : OracleComp ESpec α}
    {f : α → OracleComp ESpec (β × LazyDriver A)} (hx : Common.QueryCostAtMost x envCost s₁)
    (hs : s₁ + s₂ ≤ b) (hf : ∀ v, StepOkE (b - s₁) s₂ (f v)) :
    StepOkE b (s₁ + s₂) (x >>= f) := by
  refine ⟨hs, cost_bind_of_support hx fun v _ ↦ (hf v).2.1, fun z hz ↦ ?_⟩
  rw [mem_support_bind_iff] at hz
  obtain ⟨v, -, hz⟩ := hz
  have := (hf v).2.2 z hz
  rwa [Nat.sub_sub] at this

/-- A step of a stopped driver, or one that spends within its budget. -/
theorem StepOkE.pure_stopped {α : Type} {b s : Nat} (hs : s ≤ b) (a : α) {d : LazyDriver A}
    (h : d.stopped = true) :
    StepOkE b s (Pure.pure (a, d) : OracleComp ESpec (α × LazyDriver A)) :=
  ⟨hs, trivial, fun z hz ↦ by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl h⟩

/-- A computation of at most `c` an element, from a list. -/
theorem forM_costE {α : Type} (f : α → OracleComp ESpec PUnit) (c : Nat)
    (hf : ∀ a, Common.QueryCostAtMost (f a) envCost c) :
    ∀ l : List α, Common.QueryCostAtMost (l.forM f) envCost (l.length * c)
  | [] => by simp [Common.isWeightBound_pure]
  | a :: l => cost_bind (hf a) (fun _ ↦ forM_costE f c hf l) (by rw [List.length_cons, Nat.succ_mul]; omega)

variable (fallback : History → Nat × List Nat)

/-- A send is a read of the program: one call. -/
theorem driveStepE_send (x : E) (d : LazyDriver A) (b : Nat) (hd : DriverOkE b d) :
    ∃ s, StepOkE b s ((driveLazy envOps grindTries fallback (.send x)).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨h1, h2⟩ := hd
      exact ⟨1 + 0, StepOkE.bind (LeanPcs.Zk.Calls.absorb_cost hashCost_envOps _ _ _) (by
        simp only [lazyCostsE] at h1; omega)
        fun sponge ↦ StepOkE.pure _ (Or.inr ((h2 x).mono (fun _ h ↦ h) (by
          simp only [lazyCostsE] at h1 ⊢; omega)))⟩
  · exact ⟨0, StepOkE.stop _ _ _ _⟩

/-- A sample is one squeeze. -/
theorem driveStepE_sample (d : LazyDriver A) (b : Nat) (hd : DriverOkE b d) :
    ∃ s, StepOkE b s ((driveLazy envOps grindTries fallback .sample).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨h1, h2⟩ := hd
      exact ⟨1 + 0, StepOkE.bind (LeanPcs.Zk.Calls.squeeze_cost hashCost_envOps _) (by
        simp only [lazyCostsE] at h1; omega)
        fun ⟨challenge, sponge⟩ ↦
          StepOkE.pure _ (Or.inr ((h2 challenge).mono (fun _ h ↦ h) (by
            simp only [lazyCostsE] at h1 ⊢; omega)))⟩
  · exact ⟨0, StepOkE.stop _ _ _ _⟩

/-- A grind is a search of `grindTries` nonces and the nonce's absorption. -/
theorem driveStepE_grind (d : LazyDriver A) (b : Nat) (hd : DriverOkE b d) :
    ∃ s, StepOkE b s ((driveLazy envOps grindTries fallback .grind).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next bits k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨h1, h2⟩ := hd
      simp only [lazyCostsE] at h1 h2
      refine ⟨2 * grindTries + 2, StepOkE.bind (s₂ := 2)
        (LeanPcs.Zk.Calls.findNonceBelow_cost hashCost_envOps _ _ _) (by omega) fun v ↦ ?_⟩
      rcases v with _ | n
      · exact StepOkE.pure_stopped (by omega) _ rfl
      · exact StepOkE.bind (s₂ := 0) (LeanPcs.Zk.Calls.absorbNonce_cost hashCost_envOps _ _)
          (by omega) fun ⟨_, sponge⟩ ↦
            StepOkE.pure _ (Or.inr (h2.mono (fun _ h ↦ h) (by omega)))
  · exact ⟨0, StepOkE.stop _ _ _ _⟩

/-- A commitment builds the tree and absorbs its root. -/
theorem driveStepE_commit (word : Word) (d : LazyDriver A) (b : Nat) (hd : DriverOkE b d) :
    ∃ s, StepOkE b s ((driveLazy envOps grindTries fallback (.commit word)).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next height width row k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨-, -, -, h1, h2⟩ := hd
      simp only [lazyCostsE] at h1 h2
      refine ⟨2 ^ height * 2 + (1 + (1 + 0)), StepOkE.bind (buildTreeE_cost height word)
        (by omega) fun tree ↦ ?_⟩
      refine StepOkE.bind (LeanPcs.Zk.Calls.absorb_cost hashCost_envOps _ _ _) (by omega) fun _ ↦ ?_
      refine StepOkE.bind (LeanPcs.Zk.Calls.absorb_cost hashCost_envOps _ _ _) (by omega) fun _ ↦ ?_
      exact StepOkE.pure _ (Or.inr (h2.mono (fun _ h ↦ h) (by omega)))
  · exact ⟨0, StepOkE.stop _ _ _ _⟩

/-- A query asks for an opening and costs nothing. -/
theorem driveStepE_query (d : LazyDriver A) (b : Nat) (hd : DriverOkE b d) :
    ∃ s, StepOkE b s ((driveLazy envOps grindTries fallback .query).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next i ps complete k heqs heqa heqp =>
    split
    · exact ⟨0, StepOkE.stop _ _ _ _⟩
    · refine ⟨0, StepOkE.pure _ ?_⟩
      rcases hd with hd | hd
      · rw [heqs] at hd; exact absurd hd (by simp)
      · exact Or.inr hd
  · exact ⟨0, StepOkE.stop _ _ _ _⟩

/-- The rows of an opening program their leaves, two calls each, within the opening's budget. -/
theorem driveStepE_rows (opened : List (List K)) (d : LazyDriver A) (b : Nat) (hd : DriverOkE b d) :
    ∃ s, StepOkE b s ((driveLazy envOps grindTries fallback (.rows opened)).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next i ps complete k heqs heqa heqp =>
    split
    · exact ⟨0, StepOkE.stop _ _ _ _⟩
    · rcases hd with hd | hd
      · rw [heqs] at hd; exact absurd hd (by simp)
      · rw [heqp] at hd
        obtain ⟨h1, h2⟩ := hd
        simp only [lazyCostsE] at h1 h2
        split
        · refine ⟨_, StepOkE.bind (s₂ := 0) (forM_costE _ 2 (fun ⟨x, leaf⟩ ↦
            Common.isWeightBound_query (spec := ESpec) envCost (.inr _)) _) ?_
            fun _ ↦ StepOkE.pure _ (Or.inr ((h2 opened).mono (fun _ h ↦ h) ?_))⟩
          all_goals simp only [List.length_zip, List.length_map]; omega
        · exact ⟨0, StepOkE.pure _ (Or.inr ((h2 opened).mono (fun _ h ↦ h) (Nat.sub_le _ _)))⟩
  · exact ⟨0, StepOkE.stop _ _ _ _⟩

/-- **A step of the driver within the budget** of its program. -/
theorem driveStepE (q : Move Word) (d : LazyDriver A) (b : Nat) (hd : DriverOkE b d) :
    ∃ s, StepOkE b s ((driveLazy envOps grindTries fallback q).run d) := by
  cases q with
  | send x => exact driveStepE_send fallback x d b hd
  | sample => exact driveStepE_sample fallback d b hd
  | grind => exact driveStepE_grind fallback d b hd
  | commit word => exact driveStepE_commit fallback word d b hd
  | query => exact driveStepE_query fallback d b hd
  | rows opened => exact driveStepE_rows fallback opened d b hd

/-- **The script's moves, run by the driver, cost at most the budget of the program.** -/
theorem interpE_cost {β : Type} :
    ∀ (X : Rpm.Free (Move Word) Move.Answer β) (d : LazyDriver A) (b : Nat), DriverOkE b d →
      Common.QueryCostAtMost ((X.interp (driveLazy envOps grindTries fallback)).run d) envCost b
  | .pure a, d, b, _ => by simp [Common.isWeightBound_pure]
  | .query q k, d, b, hd => by
    obtain ⟨s, hs, hx, hz⟩ := driveStepE fallback q d b hd
    rw [Rpm.Free.interp_query, StateT.run_bind]
    refine (cost_bind_of_support (b := b - s) hx fun z hz' ↦
      interpE_cost (k z.1) z.2 (b - s) (hz z hz')).mono ?_
    omega

end DriverE

/-- **The Merkle-lazy commitment's budget** an attempt: the planted tree's leaves and the two out-of-domain points. -/
def lazyCommitCost (shape : Shape) : Nat :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => 2 ^ levelHeight shape.n first.whir + 2 * shape.n
  | _ => 0

/-- **The Merkle-lazy opening's budget**: the out-of-domain point, the claim's seed, the prover's moves run by the
driver at its costs (`lazyCostsE`), the verifier's run. -/
def lazyOpenCost (shape : Shape) : Nat :=
  shape.n + 8 + LeanPcs.Zk.Masked.Calls.programCost lazyCostsE shape + LeanPcs.Zk.Masked.Calls.foldsCost shape

/-- **The Merkle-lazy commitment** on `k` masks within `k · lazyCommitCost`. -/
theorem lazyCommitE_cost' {n : Nat} (pick : Pick n) (logInvRate : Nat) (hv : wZkLayout.Valid n logInvRate) :
    ∀ masks : List (Vector K (2 ^ (n + 2))),
      Common.QueryCostAtMost (lazyCommit envOps pick logInvRate masks) envCost
        (masks.length * lazyCommitCost ⟨n + 2, logInvRate⟩)
  | [] => by
    unfold lazyCommit
    exact cost_pure _ _
  | masks :: rest => by
    unfold lazyCommit
    rw [List.length_cons, Nat.succ_mul]
    split
    · exact cost_pure _ _
    · obtain ⟨first, rest', hl, -⟩ := LeanPcs.Zk.Masked.Calls.ladder_fits hv.zk.1
      have hl' : ladder (n + 2) logInvRate = some (first :: rest') := hl
      have hc : lazyCommitCost ⟨n + 2, logInvRate⟩ = 2 ^ levelHeight (n + 2) first.whir + 2 * (n + 2) := by
        simp only [lazyCommitCost, hl']
      simp only [hl']
      rw [hc]
      set L := 2 ^ levelHeight (n + 2) first.whir
      set R := rest.length * (L + 2 * (n + 2))
      refine cost_bind (a := 0) (b := L + 2 * (n + 2) + R) (cost_pure _ _) (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := L) (b := 2 * (n + 2) + R)
        (plantLevels_cost_of envOps hashCost_envOps liftE_liftCoins_cost _) (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := n + 2) (b := (n + 2) + R) (LeanPcs.Zk.Calls.oodPointWith_cost hashCost_envOps _ _)
        (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := n + 2) (b := R) (LeanPcs.Zk.Calls.oodPointWith_cost hashCost_envOps _ _)
          (fun _ ↦ ?_) (by omega)
      split
      · exact cost_pure _ _
      · exact (lazyCommitE_cost' pick logInvRate hv rest).mono (by rw [hc])

/-- **The Merkle-lazy opening** within `lazyOpenCost`. -/
theorem lazyProveE_cost' {n : Nat} (pick : Pick n) (logInvRate : Nat) (hv : wZkLayout.Valid n logInvRate)
    (committed : LazyCommitted n) (p : Vector E n) (value : E) :
    Common.QueryCostAtMost (lazyProve wZkLayout envOps pick logInvRate committed p value) envCost
      (lazyOpenCost ⟨n + 2, logInvRate⟩) := by
  unfold lazyProve
  split
  · exact cost_pure _ _
  · obtain ⟨first, rest, hl, hf⟩ := LeanPcs.Zk.Masked.Calls.ladder_fits hv.zk.1
    have hl' : ladder (n + 2) logInvRate = some (first :: rest) := hl
    have hn : n + 2 ≤ 32 := by
      have := hv.zk.1.2.1
      unfold Spec.LeanPcs.maxVariables at this
      exact this
    have hc : lazyOpenCost ⟨n + 2, logInvRate⟩ = (n + 2) + (8 + ((lazyCostsE.sample +
        LeanPcs.Zk.Masked.Calls.levelsCost lazyCostsE (n + 2) 0 (first :: rest)) +
          LeanPcs.Zk.Masked.Calls.foldsCost ⟨n + 2, logInvRate⟩)) := by
      simp only [lazyOpenCost, LeanPcs.Zk.Masked.Calls.programCost, hl']
      omega
    simp only [hl']
    rw [hc]
    refine cost_bind (a := n + 2) (LeanPcs.Zk.Calls.oodPointWith_cost hashCost_envOps _ _) (fun _ ↦ ?_) le_rfl
    refine cost_bind (a := 8) ((LeanPcs.Zk.Calls.claimSeedWith_cost hashCost_envOps _ _ _).mono
      (LeanPcs.Zk.Masked.Calls.claimSeed_le hv.zk.1)) (fun _ ↦ ?_) le_rfl
    refine cost_bind (interpE_cost _ _ _ _ (Or.inr ?_)) (fun r ↦ ?_) le_rfl
    · exact LeanPcs.Zk.Calls.pCost_stopInK _ 1 Spec.Verifier.Whir.initialFold _
        (LeanPcs.Zk.Masked.Calls.verifyWhir_cost' (c := lazyCostsE)
        (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) (first :: rest) _ _ _ _ _
        (LeanPcs.Zk.Masked.Calls.fits_costs hf hn le_rfl le_rfl))
    · rcases hp : r.2.proof with _ | proof
      · exact cost_pure _ _
      · refine cost_bind (LeanPcs.Zk.Masked.Calls.verifyFoldsH_cost' hashCost_envOps hv.zk.1 _ _ _) (fun w ↦ ?_)
          (b := 0) (by omega)
        rcases w with _ | folds
        · exact cost_pure _ _
        · exact cost_pure _ _

/-- `W`'s Merkle-lazy commitment's budget an attempt, at its shape. -/
theorem lazyCommitCost_w : lazyCommitCost ⟨26, 1⟩ = 2 ^ 21 + 52 := by decide +kernel

/-- `W`'s Merkle-lazy opening's budget, at its shape. -/
theorem lazyOpenCost_w : lazyOpenCost ⟨26, 1⟩ ≤ 25 * 2 ^ 26 + 2 ^ 20 := by decide +kernel

end LazyW

/-! ## A first phase, the environment's work, a decision -/

/-- **A phase, then a continuation**: if the phase followed by any of the decisions `G i` costs at most `B`, and after
each possible result of the phase the continuation costs at most `E` more than the decisions do, then the phase and
the continuation cost at most `B + E`. -/
theorem phase_bind_cost {ι α β γ : Type} {ι' : Type} {spec : OracleSpec.{0, 0} ι'} {w : ι' → Nat}
    (x : OracleComp spec α)
    (G : ι → α → OracleComp spec γ) (f : α → OracleComp spec β) (B E : Nat) (i₀ : ι)
    (hx : ∀ i, Common.QueryCostAtMost (x >>= G i) w B)
    (hf : ∀ a ∈ support x, ∀ r, (∀ i, Common.QueryCostAtMost (G i a) w r) →
      Common.QueryCostAtMost (f a) w (r + E)) :
    Common.QueryCostAtMost (x >>= f) w (B + E) := by
  induction x using OracleComp.inductionOn generalizing B with
  | pure a =>
    rw [pure_bind]
    exact hf a (by simp) B fun i ↦ by simpa using hx i
  | query_bind t k ih =>
    have hx' : ∀ i, w t ≤ B ∧ ∀ u, Common.QueryCostAtMost (k u >>= G i) w (B - w t) := fun i ↦ by
      have := hx i
      rwa [bind_assoc, Common.isWeightBound_query_bind_iff] at this
    rw [bind_assoc, Common.isWeightBound_query_bind_iff]
    have hB := (hx' i₀).1
    refine ⟨by omega, fun u ↦ ?_⟩
    refine (ih u (B - w t) (fun i ↦ (hx' i).2 u) fun a ha ↦ hf a ?_).mono (by omega)
    simp only [mem_support_bind_iff]
    exact ⟨u, by simp, ha⟩

/-- `W`'s Merkle-lazy commitment on `zkAttempts` masks (`lazyCommitE_cost'`, `lazyCommitCost_w`). -/
def wLazyCalls : Nat := 2 * (2 ^ 21 + 52)

/-- `W`'s Merkle-lazy opening (`lazyProveE_cost'`, `lazyOpenCost_w`). -/
def lazyOpenCalls : Nat := 25 * 2 ^ 26 + 2 ^ 20

theorem ownT_le : indexCommitCalls + wLazyCalls + (labelBlocks + 1) + (labelBlocks + 5) + lazyOpenCalls +
    indexOpenCalls ≤ envCalls := by
  simp only [indexCommitCalls, wLazyCalls, lazyOpenCalls, envCalls, labelBlocks, indexOpenCalls]
  norm_num

theorem ownW_le : indexCommitCalls + (labelBlocks + 1) + tCommitCallsD + (labelBlocks + 5) + indexOpenCalls +
    tOpenCalls ≤ envCalls := by
  simp only [indexCommitCalls, tCommitCallsD, envCalls, labelBlocks, indexOpenCalls, tOpenCalls]
  norm_num

section W

/-- **`W`'s environment after a first phase makes at most `Q + 2^33` calls**, if the first phase followed by any of
its decisions makes at most `Q`, and its statements' resolved claims have at most `claimLen` bytes. -/
theorem envWWith_callsAtMost {start : OracleComp ESpec Start} {Q : Nat}
    (hQ : ∀ proof, Common.QueryCostAtMost (start >>= fun s ↦ s.2.2 proof) envCost Q)
    (hst : ∀ s ∈ support start, s.1.resolvedClaim.bytes.length ≤ claimLen) :
    (envWWith start).CallsAtMost (Q + envCalls) := by
  intro commitment proof
  unfold envWWith
  simp only [bind_assoc, pure_bind]
  refine phase_bind_cost start (fun (p : Option Spec.Membership.Proof) s ↦ s.2.2 p) _ Q envCalls none hQ
    fun s hs r hr ↦ ?_
  have hl : ∀ index, blocks (label index s.1).length ≤ labelBlocks := blocks_label_le_one (hst s hs)
  have hown := ownW_le
  refine (prefixE_bind_cost s.2.1 _ ((labelBlocks + 1) + (tCommitCallsD + ((labelBlocks + 5) + (indexOpenCalls +
    (tOpenCalls + r))))) fun x ↦ ?_).mono (by omega)
  refine (LeanPcs.Zk.Calls.cost_bind_of_support (b := tCommitCallsD + ((labelBlocks + 5) + (indexOpenCalls +
    (tOpenCalls + r)))) ((alphaE_cost _ _ _).mono (Nat.add_le_add_right (hl _) 1))
    fun ach hach ↦ ?_).mono le_rfl
  obtain ⟨hc1, hc2⟩ := mem_support_alphaE hach
  refine (tCommit_bind_cost _ _ ((labelBlocks + 5) + (indexOpenCalls + (tOpenCalls + r)))
    fun t ↦ ?_).mono (by omega)
  rcases t with _ | tCommitted
  · simp only [pure_bind]
    exact cost_pure _ _
  · simp only [bind_assoc, pure_bind]
    refine (LeanPcs.Zk.Calls.cost_bind_of_support (b := indexOpenCalls + (tOpenCalls + r))
      ((claimsE_cost _ _ _ _ hc1 hc2 _).mono (Nat.add_le_add_right (hl _) 5)) fun c _ ↦ ?_).mono le_rfl
    refine cost_bind (indexOpenE_cost _ _) (fun _ ↦ ?_) le_rfl
    exact cost_bind (tProve_cost _ _) (fun _ ↦ hr _) le_rfl

end W

section T

/-- **`T`'s environment after a first phase makes at most `Q + 2^33` calls**, as `W`'s (`envWWith_callsAtMost`). -/
theorem envTWith_callsAtMost {start : OracleComp ESpec Start} {Q : Nat}
    (hQ : ∀ proof, Common.QueryCostAtMost (start >>= fun s ↦ s.2.2 proof) envCost Q)
    (hst : ∀ s ∈ support start, s.1.resolvedClaim.bytes.length ≤ claimLen) :
    (envTWith start).CallsAtMost (Q + envCalls) := by
  intro commitment proof
  unfold envTWith
  simp only [bind_assoc, pure_bind]
  refine phase_bind_cost start (fun (p : Option Spec.Membership.Proof) s ↦ s.2.2 p) _ Q envCalls none hQ
    fun s hs r hr ↦ ?_
  have hl : ∀ index, blocks (label index s.1).length ≤ labelBlocks := blocks_label_le_one (hst s hs)
  have hown := ownT_le
  refine (prefixE_bind_cost s.2.1 _ (wLazyCalls + ((labelBlocks + 1) + ((labelBlocks + 5) + (lazyOpenCalls +
    (indexOpenCalls + r))))) fun x ↦ ?_).mono (by omega)
  refine liftE_liftCoins_bind_cost _ _ _ fun masks hmasks ↦ ?_
  have hlen : masks.length = zkAttempts := length_of_mem_support_draws _ _ masks hmasks
  refine cost_bind (a := wLazyCalls) ((lazyCommitE_cost' _ _ ⟨rfl, rfl⟩ masks).mono (by
    rw [hlen]
    have := lazyCommitCost_w
    show zkAttempts * lazyCommitCost ⟨26, 1⟩ ≤ wLazyCalls
    unfold zkAttempts wLazyCalls
    omega)) (fun made ↦ ?_) le_rfl
  refine (LeanPcs.Zk.Calls.cost_bind_of_support (b := (labelBlocks + 5) + (lazyOpenCalls + (indexOpenCalls + r)))
    ((alphaE_cost _ _ _).mono (Nat.add_le_add_right (hl _) 1)) fun ach hach ↦ ?_).mono le_rfl
  obtain ⟨hc1, hc2⟩ := mem_support_alphaE hach
  refine (LeanPcs.Zk.Calls.cost_bind_of_support (b := lazyOpenCalls + (indexOpenCalls + r))
    ((claimsE_cost _ _ _ _ hc1 hc2 _).mono (Nat.add_le_add_right (hl _) 5)) fun c _ ↦ ?_).mono le_rfl
  refine cost_bind (a := lazyOpenCalls) (b := indexOpenCalls + r) ((lazyProveE_cost' _ _ ⟨rfl, rfl⟩ _ _ _).mono (by
    have := lazyOpenCost_w
    show lazyOpenCost ⟨26, 1⟩ ≤ lazyOpenCalls
    unfold lazyOpenCalls
    omega)) (fun _ ↦ ?_) le_rfl
  refine cost_bind (indexOpenE_cost _ _) (fun _ ↦ ?_) le_rfl
  exact hr _

end T

end Membership.Zk.Compose

end
