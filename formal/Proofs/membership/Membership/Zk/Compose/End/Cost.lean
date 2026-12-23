-- New here: the calls of membership's zero-knowledge environments (`envW`, `envT`), worst case.
module

public import Membership.Zk.Compose.End.Games
public import Membership.Completeness.Tables
public import PcsUse.Zk.Step.HashedLe

/-!
# The calls of membership's zero-knowledge environments

leanPCS's steps apply to an environment of at most `Q` calls (`Environment.CallsAtMost`, the cost `envCost`: a coin
nothing, `H`, `π`, `π⁻¹` one, a reprogramming two). `envW` and `envT` (`Games.lean`) make the distinguisher's calls
and their own: the index's honest commitment and opening, `T`'s honest commitment and opening (`envW`) or `W`'s
Merkle-lazy ones (`envT`), the Keccak-256 chain of the transcript and the verifier's run. Their own are at most
`envCalls = 2^84`, for a statement whose resolved claim has at most `2^80` bytes (the label the chain hashes twice):
**`envW_callsAtMost`**, **`envT_callsAtMost`**.

The counts are crude, from `PcsUse/Zk/Calls.lean`'s (`commitH_cost`, `zkCommitH_cost`, `zkProveStopH_cost'`) and,
for `W`'s Merkle-lazy commitment and opening, from `Step/HashedLe.lean`'s driver count with a reprogramming of `H`
at each opened leaf charged two calls (`lazyProveE_cost`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk.Masked.Calls (HashCost Costs PCost blocks cost_bind cost_pure)
open LeanVM.Prover (Script findNonceBelow grindTries)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

-- The deployed index is a large computation: never unfold it.
attribute [local irreducible] deployedIndex

/-! ## The budgets -/

/-- The honest commitment's bound (`Calls.commitH_cost`). -/
def commitCalls : Nat := 2 ^ 54 * 5 + 32

/-- `T`'s honest commitment on `zkAttempts` masks (`Calls.zkCommitH_cost`). -/
def tCommitCalls : Nat := 2 * (2 ^ 54 * 5 + 64)

/-- **The environments' own calls**: at most `2^84`. -/
def envCalls : Nat := 2 ^ 84

section Generic

-- `PcsUse.Zk.Calls`' counts are stated under a layout; any serves.
attribute [local instance] wZkLayout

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

/-- A chain's state is `32` bytes and it holds at most `5` scalars. -/
def ChainOk (chain : Chain) : Prop := chain.state.length = 32 ∧ chain.pending.length ≤ 5

theorem absorbAll_state (xs : List E) : ∀ chain : Chain, (chain.absorbAll xs).state = chain.state := by
  induction xs with
  | nil => intro; rfl
  | cons x xs ih => intro chain; exact (ih (chain.absorb x)).trans rfl

theorem absorbAll_pending (xs : List E) :
    ∀ chain : Chain, (chain.absorbAll xs).pending = chain.pending ++ xs := by
  induction xs with
  | nil => intro; simp [Chain.absorbAll]
  | cons x xs ih =>
    intro chain
    show ((chain.absorb x).absorbAll xs).pending = _
    rw [ih]
    simp [Chain.absorb]

/-- A chain of no scalars with at most `5` more absorbed is within `ChainOk`. -/
theorem chainOk_absorbAll {chain : Chain} (h : chain.state.length = 32) (hp : chain.pending = []) {xs : List E}
    (hx : xs.length ≤ 5) : ChainOk (chain.absorbAll xs) := by
  refine ⟨by rw [absorbAll_state, h], ?_⟩
  rw [absorbAll_pending, hp]
  simpa using hx

/-- **The chain on a label** costs the blocks of the label. -/
theorem initWith_cost (label : Spec.Bytes) :
    Common.QueryCostAtMost (Chain.initWith envOps.perm label) envCost (blocks label.length) := by
  unfold Chain.initWith
  exact cost_bind (Calls.keccak256With_cost hashCost_envOps label) (fun _ ↦ cost_pure _ 0) (by omega)

theorem mem_support_initWith {label : Spec.Bytes} {chain : Chain}
    (h : chain ∈ support (Chain.initWith envOps.perm label)) : chain.state.length = 32 ∧ chain.pending = [] := by
  unfold Chain.initWith at h
  simp only [bind_pure_comp, support_map, Set.mem_image] at h
  obtain ⟨d, -, rfl⟩ := h
  exact ⟨KeccakHash.digestBytes_length _, rfl⟩

/-- **A challenge** costs at most two calls from a chain within `ChainOk`. -/
theorem sampleWith_cost {chain : Chain} (h : ChainOk chain) :
    Common.QueryCostAtMost (chain.sampleWith envOps.perm) envCost 2 := by
  unfold Chain.sampleWith
  refine cost_bind (b := 0) (Calls.keccak256With_cost hashCost_envOps _) (fun _ ↦ cost_pure _ 0) ?_
  have hl : ∀ l : List E, (l.flatMap fun x ↦ List.replicate 8 0 ++ Spec.elementBytes x).length = 32 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_append, List.length_replicate,
        show Spec.elementBytes x = LeanPcs.elementBytes x from rfl, Calls.elementBytes_length, List.length_cons]
      ring
  rw [List.length_append, hl, h.1]
  have := h.2
  show (32 + 32 * chain.pending.length) / 136 + 1 + 0 ≤ 2
  omega

theorem mem_support_sampleWith {chain : Chain} {r : E × Chain} (h : r ∈ support (chain.sampleWith envOps.perm)) :
    r.2.state.length = 32 ∧ r.2.pending = [] := by
  unfold Chain.sampleWith at h
  simp only [bind_pure_comp, support_map, Set.mem_image] at h
  obtain ⟨d, -, rfl⟩ := h
  exact ⟨KeccakHash.digestBytes_length _, rfl⟩

/-- **The label's length**: the name, the index's root and answer, the resolved claim. -/
theorem label_length (index : Commitment) (statement : Statement) :
    (label index statement).length = 78 + statement.resolvedClaim.bytes.length := by
  unfold label
  simp only [List.length_append]
  rw [Calls.digestBytes_length, show Spec.elementBytes index.oodValue = LeanPcs.elementBytes index.oodValue from rfl,
    Calls.elementBytes_length]
  have : name.length = 14 := by decide
  omega

/-- The label's blocks, for a resolved claim of at most `2^80` bytes. -/
def labelCalls : Nat := blocks (78 + 2 ^ 80)

theorem blocks_label_le {statement : Statement} (hst : statement.resolvedClaim.bytes.length ≤ 2 ^ 80)
    (index : Commitment) : blocks (label index statement).length ≤ labelCalls := by
  rw [label_length]
  exact Calls.blocks_mono (by omega)

/-- **`α`** costs the label's blocks and two calls. -/
theorem alphaE_cost (statement : Statement) (indexCom wCom : Commitment) :
    Common.QueryCostAtMost (alphaE statement indexCom wCom) envCost
      (blocks (label indexCom statement).length + 2) := by
  unfold alphaE
  refine Calls.cost_bind_of_support (initWith_cost _) fun chain hc ↦ ?_
  obtain ⟨h1, h2⟩ := mem_support_initWith hc
  exact sampleWith_cost (chainOk_absorbAll h1 h2 (by simp))

theorem mem_support_alphaE {statement : Statement} {indexCom wCom : Commitment} {r : E × Chain}
    (h : r ∈ support (alphaE statement indexCom wCom)) : r.2.state.length = 32 ∧ r.2.pending = [] := by
  unfold alphaE at h
  simp only [mem_support_bind_iff] at h
  obtain ⟨_, -, h⟩ := h
  exact mem_support_sampleWith h

/-- **The verifier's run** (`verifyWith`) costs at most the label's blocks and eight calls. -/
theorem verifyWith_cost (index : Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    Common.QueryCostAtMost (Spec.Membership.verifyWith envOps.perm index statement stream logRows) envCost
      (blocks (label index statement).length + 8) := by
  unfold Spec.Membership.verifyWith
  split
  · exact cost_pure _ _
  refine cost_bind (a := blocks (label index statement).length + 8) (b := 0) ?_ (fun r ↦ ?_) (by omega)
  · unfold reduceWith
    split
    · split
      · exact cost_pure _ _
      refine Calls.cost_bind_of_support (initWith_cost _) fun c0 hc0 ↦ ?_
      obtain ⟨h1, h2⟩ := mem_support_initWith hc0
      refine (Calls.cost_bind_of_support (b := 6) (sampleWith_cost (chainOk_absorbAll h1 h2 (by simp)))
        fun r1 hr1 ↦ ?_).mono (by omega)
      obtain ⟨h1, h2⟩ := mem_support_sampleWith hr1
      refine (Calls.cost_bind_of_support (b := 4) (sampleWith_cost (chainOk_absorbAll h1 h2 (by simp)))
        fun r2 hr2 ↦ ?_).mono (by omega)
      obtain ⟨h1, h2⟩ := mem_support_sampleWith hr2
      refine (Calls.cost_bind_of_support (b := 2) (sampleWith_cost (chainOk_absorbAll h1 h2 (by simp)))
        fun r3 hr3 ↦ ?_).mono (by omega)
      obtain ⟨h1, h2⟩ := mem_support_sampleWith hr3
      refine (Calls.cost_bind_of_support (b := 0) (sampleWith_cost ⟨h1, by simp [h2]⟩)
        fun r4 _ ↦ cost_pure _ _).mono (by omega)
    · exact cost_pure _ _
  · rcases r with _ | reduced
    · exact cost_pure _ _
    · dsimp only
      split
      · split <;> exact cost_pure _ _
      · exact cost_pure _ _

/-- **`s`, the revealed values and the claims** cost the label's blocks and ten calls. -/
theorem claimsE_cost (statement : Statement) (indexCom wCom tCom : Commitment) {chain : Chain}
    (h1 : chain.state.length = 32) (h2 : chain.pending = []) (cols : Columns) :
    Common.QueryCostAtMost (claimsE statement indexCom wCom tCom chain cols) envCost
      (blocks (label indexCom statement).length + 10) := by
  unfold claimsE
  refine cost_bind (a := 2) (b := blocks (label indexCom statement).length + 8)
    (sampleWith_cost (chainOk_absorbAll h1 h2 (by simp))) (fun _ ↦ ?_) (by omega)
  exact cost_bind (verifyWith_cost _ _ _ _) (fun _ ↦ cost_pure _ 0) (by omega)

/-! ## The honest commitments and openings -/

/-- The bound of an honest opening (`Calls.proveStopH_cost`'s): at most `2^81`. -/
def openCalls : Nat := 32 + 8 + (1 + 7 * Calls.levelCost (Calls.proverCosts grindTries 192 54 192))

/-- The bound of the verifier's run of an opening (`Calls.verifyFoldsH_cost`'s). -/
def foldsCalls : Nat := 32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192))

theorem openCalls_le : openCalls + foldsCalls ≤ 2 ^ 81 := by
  simp only [openCalls, foldsCalls, Calls.levelCost, Calls.proverCosts, Calls.verifierCosts, blocks, grindTries]
  norm_num

/-- The index's shape is valid. -/
theorem indexShapeD_valid : indexShapeD.Valid := by
  rw [show indexShapeD = ⟨24, 1⟩ by simp [indexShapeD, Completeness.deployedIndex_vars]; rfl]
  decide

/-- **The honest opening** (`Prover.proveH`) costs at most `openCalls`. -/
theorem proveH_cost {shape : LeanPcs.Shape} (hv : shape.Valid) (committed : Prover.Committed shape)
    (point : Vector E shape.n) :
    Common.QueryCostAtMost (Prover.proveH envOps.hash envOps.perm committed point grindTries) envCost openCalls := by
  obtain ⟨first, rest, hl, hcr⟩ := Calls.ladder_crude hv
  simp only [Prover.proveH, hl]
  have hn := hv.2.1
  unfold LeanPcs.maxVariables at hn
  have hcb := hcr.2
  refine cost_bind (a := 32) (b := 8 + (1 + 7 * Calls.levelCost (Calls.proverCosts grindTries 192 54 192)))
    ((Calls.oodPointWith_cost hashCost_envOps _ _).mono hn) (fun _ ↦ ?_) (by unfold openCalls; omega)
  refine cost_bind (a := 8) (b := 1 + 7 * Calls.levelCost (Calls.proverCosts grindTries 192 54 192))
    ((Calls.claimSeedWith_cost hashCost_envOps _ _ _).mono ?_) (fun _ ↦ ?_) le_rfl
  · have : blocks (90 + 24 * shape.n) ≤ blocks (90 + 24 * 32) := Calls.blocks_mono (by omega)
    have h7 : blocks (90 + 24 * 32) = 7 := by decide
    omega
  refine Calls.runFromH_cost hashCost_envOps grindTries 192 54 192 (post := fun _ ↦ True) _ _ _ _ _ ?_
    (Calls.wordsLe_proveWhir _ _ _ _ _ fun l hm ↦ ?_)
  · refine (Calls.verifyWhir_cost (c := Calls.proverCosts grindTries 192 54 192) ?_ (fun _ _ _ ↦ le_rfl)
      (le_refl _) (first :: rest) _ _ _ _ _ hn (fun l hm ↦ ⟨(hcb l hm).1, (hcb l hm).2.1⟩)
      (fun l hm ↦ ?_)).mono (fun _ h ↦ h) ?_
    · intro a b hab
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hab)) 2
    · have := (hcb l (List.mem_of_mem_tail hm)).2.2
      show _ ≤ 54
      omega
    · have := hcr.1
      have := Nat.mul_le_mul_right (Calls.levelCost (Calls.proverCosts grindTries 192 54 192)) this
      show 1 + _ ≤ _
      omega
  · have := (hcb l (List.mem_of_mem_tail hm)).1
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
    omega

/-- **The index's commitment** costs at most `5 · 2^54 + 32`. -/
theorem indexCommit_cost :
    Common.QueryCostAtMost (Prover.commitH envOps.hash envOps.perm indexShapeD
      (toWords deployedIndex.vars deployedIndex.table)) envCost (2 ^ 54 * 5 + 32) :=
  Calls.commitH_cost hashCost_envOps indexShapeD_valid _

/-- **The index's opening** costs at most `openCalls`. -/
theorem indexOpenE_cost (index : Option (Prover.Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    Common.QueryCostAtMost (indexOpenE index r) envCost openCalls := by
  unfold indexOpenE
  split
  · exact proveH_cost indexShapeD_valid _ _
  · exact cost_pure _ _

/-- **The first phase** costs at most the index's commitment, and leaves `index`, the columns. -/
theorem prefixE_bind_cost {β : Type} (witness : Witness)
    (f : Option (Prover.Committed indexShapeD) × Columns → OracleComp ESpec β) (E : Nat)
    (hf : ∀ x, Common.QueryCostAtMost (f x) envCost E) :
    Common.QueryCostAtMost (prefixE witness >>= f) envCost (commitCalls + E) := by
  unfold prefixE
  simp only [bind_assoc, pure_bind]
  refine cost_bind (a := 2 ^ 54 * 5 + 32) (b := E) indexCommit_cost (fun index ↦ ?_) (Nat.le_refl _)
  rw [show Security.Membership.uniformDraw Spec.Chacha.streamPadding paddingCount =
    Rpm.liftCoins (LeanPcs.draws paddingCount LeanPcs.uniformWord) from rfl]
  apply liftE_liftCoins_bind_cost
  intro _ _
  apply hf

end Generic

section T

attribute [local instance] tZkLayout

theorem tValid : ZkValid tDataVars Spec.Frame.logInvRate :=
  ZkLayout.Valid.zk (show ZkLayout.Valid tDataVars Spec.Frame.logInvRate from ⟨rfl, rfl⟩)

/-- **`T`'s honest commitment** on its masks drawn costs at most `tCommitCalls`, then the continuation. -/
theorem tCommit_bind_cost {β : Type} (data : Vector K tDataLen)
    (f : Option (Prover.Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) → OracleComp ESpec β) (E : Nat)
    (hf : ∀ x, Common.QueryCostAtMost (f x) envCost E) :
    Common.QueryCostAtMost (liftE (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2)))) >>= fun masks ↦
      maskedCommitH envOps.hash envOps.perm (n := tDataVars) Spec.Frame.logInvRate data masks >>= f) envCost
      (tCommitCalls + E) := by
  refine liftE_liftCoins_bind_cost _ _ _ fun masks hmasks ↦ ?_
  have hlen : masks.length = zkAttempts := length_of_mem_support_draws _ _ masks hmasks
  refine cost_bind ((Calls.zkCommitH_cost hashCost_envOps _ tValid data masks).mono ?_) hf le_rfl
  rw [hlen]
  exact Nat.le_refl _

/-- **`T`'s honest opening** costs at most `openCalls + foldsCalls`. -/
theorem tProve_cost (committed : Prover.Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) (p : Vector E tDataVars) :
    Common.QueryCostAtMost (zkProveStopH envOps.hash envOps.perm committed p grindTries) envCost
      (openCalls + foldsCalls) :=
  Calls.zkProveStopH_cost' hashCost_envOps tValid committed p grindTries

end T

/-! ## `W`'s Merkle-lazy commitment and opening in an environment

`Step/HashedLe.lean`'s counts (`lazyCommit_cost`, `lazyProve_cost`) for the game's calls, redone for an environment's
(`envOps`, `envCost`): the same, but a reprogramming of `H` at an opened leaf costs two calls, charged to the opening's
query in the driver's budget (`lazyCostsE`). -/

section LazyW

attribute [local instance] wZkLayout

open LeanPcs.Prover
open LeanVM.Prover (Tree)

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
    (Calls.levelsH_cost hashCost_envOps _ _) (fun _ ↦ cost_pure _ 0) le_rfl)
    (by rw [Nat.mul_one, Nat.mul_two])
  have h := Calls.arrayMapM_cost (w := envCost) (fun i ↦ hashLeafH envOps.hash (word i)) 1
    (Array.range (2 ^ height)) fun i _ ↦
      Common.isWeightBound_query (spec := ESpec) envCost (.inl (.inr (.inl _)))
  rw [Array.size_range] at h
  exact h

/-- A planted tree of `2^height` leaves costs at most `2^height` queries of `H`. -/
theorem plantLevelsE_cost (height : Nat) :
    Common.QueryCostAtMost (plantLevels envOps height) envCost (2 ^ height) := by
  unfold plantLevels
  refine cost_bind (a := 2 ^ height * 0) (b := 2 ^ height) ?_
    (fun leaves ↦ cost_bind (Calls.levelsH_cost hashCost_envOps _ _)
      (fun _ ↦ cost_pure _ 0) le_rfl) (by omega)
  have h := Calls.arrayMapM_cost (w := envCost) (fun _ ↦ envOps.lift
    (Rpm.liftCoins uniformDigest)) 0 (Array.range (2 ^ height)) fun _ _ ↦ liftE_liftCoins_cost _
  rw [Array.size_range] at h
  exact h

/-! ## The commitment -/

/-- **The Merkle-lazy commitment** on `k` masks costs at most `k (2^54 + 64)` queries of `H`. -/
theorem lazyCommitE_cost {n : Nat} (pick : Pick n) (logInvRate : Nat) (hv : ZkLayout.Valid n logInvRate) :
    ∀ masks : List (Vector K (2 ^ (n + 2))),
      Common.QueryCostAtMost (lazyCommit envOps pick logInvRate masks) envCost
        (masks.length * (2 ^ 54 + 64))
  | [] => by
    unfold lazyCommit
    exact cost_pure _ _
  | masks :: rest => by
    unfold lazyCommit
    rw [List.length_cons, Nat.succ_mul]
    split
    · exact cost_pure _ _
    · obtain ⟨first, rest', hl, hcr⟩ := Calls.ladder_crude hv.zk.1
      have hl' : ladder (n + 2) logInvRate = some (first :: rest') := hl
      have hh : levelHeight (n + 2) first.whir ≤ 54 := Calls.levelHeight_le hv.zk.1 hcr
      have hn : n + 2 ≤ 32 := by
        have := hv.zk.1.2.1
        unfold LeanPcs.maxVariables at this
        exact this
      have hp : 2 ^ levelHeight (n + 2) first.whir ≤ 2 ^ 54 :=
        Nat.pow_le_pow_right (by norm_num) hh
      simp only [hl']
      refine cost_bind (a := 0) (b := 2 ^ 54 + 32 + 32 + rest.length * (2 ^ 54 + 64))
        (cost_pure _ _)
        (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := 2 ^ 54) (b := 32 + 32 + rest.length * (2 ^ 54 + 64))
        ((plantLevelsE_cost _).mono hp) (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := 32) (b := 32 + rest.length * (2 ^ 54 + 64))
        ((Calls.oodPointWith_cost hashCost_envOps _ _).mono hn) (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := 32) (b := rest.length * (2 ^ 54 + 64))
        ((Calls.oodPointWith_cost hashCost_envOps _ _).mono hn) (fun _ ↦ ?_) (by omega)
      split
      · exact cost_pure _ _
      · exact (lazyCommitE_cost pick logInvRate hv rest).mono (by omega)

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
      exact ⟨1 + 0, StepOkE.bind (Calls.absorb_cost hashCost_envOps _ _ _) (by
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
      exact ⟨1 + 0, StepOkE.bind (Calls.squeeze_cost hashCost_envOps _) (by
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
        (Calls.findNonceBelow_cost hashCost_envOps _ _ _) (by omega) fun v ↦ ?_⟩
      rcases v with _ | n
      · exact StepOkE.pure_stopped (by omega) _ rfl
      · exact StepOkE.bind (s₂ := 0) (Calls.absorbNonce_cost hashCost_envOps _ _)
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
      refine StepOkE.bind (Calls.absorb_cost hashCost_envOps _ _ _) (by omega) fun _ ↦ ?_
      refine StepOkE.bind (Calls.absorb_cost hashCost_envOps _ _ _) (by omega) fun _ ↦ ?_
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

/-- The budgets of the opening are at most `2^81`. -/
theorem lazyProveE_budget :
    32 + 8 + (1 + 7 * Calls.levelCost lazyCostsE) +
      (32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192))) ≤ 2 ^ 81 := by
  simp only [Calls.levelCost, lazyCostsE, Calls.verifierCosts, blocks, grindTries]
  norm_num

/-- **The Merkle-lazy opening** costs at most `2^81` queries of `H`: the out-of-domain point and
the seed, the prover's moves run by the driver, and the verifier's run. -/
theorem lazyProveE_cost {n : Nat} (pick : Pick n) (logInvRate : Nat) (hv : ZkLayout.Valid n logInvRate)
    (committed : LazyCommitted n) (p : Vector E n) (value : E) :
    Common.QueryCostAtMost (lazyProve envOps pick logInvRate committed p value) envCost
      (2 ^ 81) := by
  refine Common.QueryCostAtMost.mono (Q := 32 + 8 + (1 + 7 * Calls.levelCost lazyCostsE) +
      (32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192)))) ?_ lazyProveE_budget
  unfold lazyProve
  split
  · exact cost_pure _ _
  · obtain ⟨first, rest, hl, hcr⟩ := Calls.ladder_crude hv.zk.1
    have hl' : ladder (n + 2) logInvRate = some (first :: rest) := hl
    have hn : n + 2 ≤ 32 := by
      have := hv.zk.1.2.1
      unfold LeanPcs.maxVariables at this
      exact this
    have hcb := hcr.2
    simp only [hl']
    refine cost_bind (a := 32) (b := 8 + (1 + 7 * Calls.levelCost lazyCostsE) +
        (32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192))))
      ((Calls.oodPointWith_cost hashCost_envOps _ _).mono hn) (fun _ ↦ ?_) (by omega)
    refine cost_bind (a := 8) (b := (1 + 7 * Calls.levelCost lazyCostsE) +
        (32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192))))
      ((Calls.claimSeedWith_cost hashCost_envOps _ _ _).mono ?_) (fun _ ↦ ?_) (by omega)
    · show blocks (90 + 24 * (n + 2)) + 1 ≤ 8
      have : blocks (90 + 24 * (n + 2)) ≤ blocks (90 + 24 * 32) :=
        Calls.blocks_mono (Nat.add_le_add_left (Nat.mul_le_mul_left 24 hn) 90)
      have h7 : blocks (90 + 24 * 32) = 7 := by decide
      omega
    refine cost_bind (a := 1 + 7 * Calls.levelCost lazyCostsE)
      (b := 32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192)))
      (interpE_cost _ _ _ _ (Or.inr ?_)) (fun r ↦ ?_) le_rfl
    · refine (Calls.pCost_stopInK _ 1 Whir.initialFold _ (Calls.verifyWhir_cost (c := lazyCostsE) ?_
        (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) le_rfl (first :: rest) _ _ _ _ _ hn
        (fun l hm ↦ ⟨(hcb l hm).1, (hcb l hm).2.1⟩) (fun l hm ↦ ?_))).mono (fun _ h ↦ h) ?_
      · intro a b hab
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) hab)) 2
      · have := (hcb l (List.mem_of_mem_tail hm)).2.2
        show _ ≤ 54
        omega
      · have := hcr.1
        have := Nat.mul_le_mul_right (Calls.levelCost lazyCostsE) this
        show 1 + _ ≤ _
        omega
    · rcases hp : r.2.proof with _ | proof
      · exact cost_pure _ _
      · refine cost_bind (a := 32 + 8 + (1 + 7 * Calls.levelCost
          (Calls.verifierCosts 54 192))) (b := 0)
          (Calls.verifyFoldsH_cost hashCost_envOps hv.zk.1 _ _ _) (fun w ↦ ?_) (by omega)
        rcases w with _ | folds
        · exact cost_pure _ _
        · exact cost_pure _ _

/-! ## The game -/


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

/-- `W`'s Merkle-lazy commitment on `zkAttempts` masks (`lazyCommitE_cost`). -/
def wLazyCalls : Nat := 2 * (2 ^ 54 + 64)

/-- `W`'s Merkle-lazy opening (`lazyProveE_cost`). -/
def lazyOpenCalls : Nat := 2 ^ 81

theorem ownT_le : commitCalls + wLazyCalls + (labelCalls + 2) + (labelCalls + 10) + lazyOpenCalls + openCalls ≤
    envCalls := by
  simp only [commitCalls, wLazyCalls, lazyOpenCalls, envCalls, labelCalls, openCalls, Calls.levelCost,
    Calls.proverCosts, blocks, grindTries]
  norm_num

theorem ownW_le : commitCalls + (labelCalls + 2) + tCommitCalls + (labelCalls + 10) + openCalls +
    (openCalls + foldsCalls) ≤ envCalls := by
  simp only [commitCalls, tCommitCalls, envCalls, labelCalls, openCalls, foldsCalls, Calls.levelCost,
    Calls.proverCosts, Calls.verifierCosts, blocks, grindTries]
  norm_num

section W

attribute [local instance] wZkLayout

/-- **`W`'s environment after a first phase makes at most `Q + 2^84` calls**, if the first phase followed by any of
its decisions makes at most `Q`, and its statements' resolved claims have at most `2^80` bytes. -/
theorem envWWith_callsAtMost {start : OracleComp ESpec Start} {Q : Nat}
    (hQ : ∀ proof, Common.QueryCostAtMost (start >>= fun s ↦ s.2.2 proof) envCost Q)
    (hst : ∀ s ∈ support start, s.1.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    (envWWith start).CallsAtMost (Q + envCalls) := by
  intro commitment proof
  unfold envWWith
  simp only [bind_assoc, pure_bind]
  refine phase_bind_cost start (fun (p : Option Spec.Membership.Proof) s ↦ s.2.2 p) _ Q envCalls none hQ
    fun s hs r hr ↦ ?_
  have hl : ∀ index, blocks (label index s.1).length ≤ labelCalls := blocks_label_le (hst s hs)
  have hown := ownW_le
  refine (prefixE_bind_cost s.2.1 _ ((labelCalls + 2) + (tCommitCalls + ((labelCalls + 10) + (openCalls +
    ((openCalls + foldsCalls) + r))))) fun x ↦ ?_).mono (by omega)
  refine (Calls.cost_bind_of_support (b := tCommitCalls + ((labelCalls + 10) + (openCalls +
    ((openCalls + foldsCalls) + r)))) ((alphaE_cost _ _ _).mono (Nat.add_le_add_right (hl _) 2))
    fun ach hach ↦ ?_).mono le_rfl
  obtain ⟨hc1, hc2⟩ := mem_support_alphaE hach
  refine (tCommit_bind_cost _ _ ((labelCalls + 10) + (openCalls + ((openCalls + foldsCalls) + r)))
    fun t ↦ ?_).mono (by omega)
  rcases t with _ | tCommitted
  · simp only [pure_bind]
    exact cost_pure _ _
  · simp only [bind_assoc, pure_bind]
    refine (Calls.cost_bind_of_support (b := openCalls + ((openCalls + foldsCalls) + r))
      ((claimsE_cost _ _ _ _ hc1 hc2 _).mono (Nat.add_le_add_right (hl _) 10)) fun c _ ↦ ?_).mono le_rfl
    refine cost_bind (indexOpenE_cost _ _) (fun _ ↦ ?_) le_rfl
    exact cost_bind (tProve_cost _ _) (fun _ ↦ hr _) le_rfl

/-- **`W`'s environment of a distinguisher of at most `Q` calls makes at most `Q + 2^84` calls**, for a statement
whose resolved claim has at most `2^80` bytes. -/
theorem envW_callsAtMost {distinguisher : Security.Membership.Distinguisher} {Q : Nat}
    (hD : ∀ proof, (distinguisher proof).QueryCostAtMost Rpm.permutationCallCost Q) (statement : Statement)
    (witness : Witness) (hst : statement.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    (envW statement witness distinguisher).CallsAtMost (Q + envCalls) :=
  envWWith_callsAtMost (fun proof ↦ by simpa using liftE_cost _ _ (hD proof))
    fun s hs ↦ by simp only [support_pure, Set.mem_singleton_iff] at hs; subst hs; exact hst

end W

section T

attribute [local instance] tZkLayout

/-- **`T`'s environment after a first phase makes at most `Q + 2^84` calls**, as `W`'s (`envWWith_callsAtMost`). -/
theorem envTWith_callsAtMost {start : OracleComp ESpec Start} {Q : Nat}
    (hQ : ∀ proof, Common.QueryCostAtMost (start >>= fun s ↦ s.2.2 proof) envCost Q)
    (hst : ∀ s ∈ support start, s.1.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    (envTWith start).CallsAtMost (Q + envCalls) := by
  intro commitment proof
  unfold envTWith
  simp only [bind_assoc, pure_bind]
  refine phase_bind_cost start (fun (p : Option Spec.Membership.Proof) s ↦ s.2.2 p) _ Q envCalls none hQ
    fun s hs r hr ↦ ?_
  have hl : ∀ index, blocks (label index s.1).length ≤ labelCalls := blocks_label_le (hst s hs)
  have hown := ownT_le
  refine (prefixE_bind_cost s.2.1 _ (wLazyCalls + ((labelCalls + 2) + ((labelCalls + 10) + (lazyOpenCalls +
    (openCalls + r))))) fun x ↦ ?_).mono (by omega)
  refine liftE_liftCoins_bind_cost _ _ _ fun masks hmasks ↦ ?_
  have hlen : masks.length = zkAttempts := length_of_mem_support_draws _ _ masks hmasks
  refine cost_bind (a := wLazyCalls) ((lazyCommitE_cost _ _ ⟨rfl, rfl⟩ masks).mono
    (by rw [hlen]; exact Nat.le_refl _)) (fun made ↦ ?_) le_rfl
  refine (Calls.cost_bind_of_support (b := (labelCalls + 10) + (lazyOpenCalls + (openCalls + r)))
    ((alphaE_cost _ _ _).mono (Nat.add_le_add_right (hl _) 2)) fun ach hach ↦ ?_).mono le_rfl
  obtain ⟨hc1, hc2⟩ := mem_support_alphaE hach
  refine (Calls.cost_bind_of_support (b := lazyOpenCalls + (openCalls + r))
    ((claimsE_cost _ _ _ _ hc1 hc2 _).mono (Nat.add_le_add_right (hl _) 10)) fun c _ ↦ ?_).mono le_rfl
  refine cost_bind (a := lazyOpenCalls) (b := openCalls + r) (lazyProveE_cost _ _ ⟨rfl, rfl⟩ _ _ _)
    (fun _ ↦ ?_) le_rfl
  refine cost_bind (indexOpenE_cost _ _) (fun _ ↦ ?_) le_rfl
  exact hr _

/-- **`T`'s environment of a distinguisher of at most `Q` calls makes at most `Q + 2^84` calls**, for a statement
whose resolved claim has at most `2^80` bytes. -/
theorem envT_callsAtMost {distinguisher : Security.Membership.Distinguisher} {Q : Nat}
    (hD : ∀ proof, (distinguisher proof).QueryCostAtMost Rpm.permutationCallCost Q) (statement : Statement)
    (witness : Witness) (hst : statement.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    (envT statement witness distinguisher).CallsAtMost (Q + envCalls) :=
  envTWith_callsAtMost (fun proof ↦ by simpa using liftE_cost _ _ (hD proof))
    fun s hs ↦ by simp only [support_pure, Set.mem_singleton_iff] at hs; subst hs; exact hst

end T

/-- info: 'Membership.Zk.Compose.envWWith_callsAtMost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms envWWith_callsAtMost

/-- info: 'Membership.Zk.Compose.envW_callsAtMost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms envW_callsAtMost

/-- info: 'Membership.Zk.Compose.envTWith_callsAtMost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms envTWith_callsAtMost

/-- info: 'Membership.Zk.Compose.envT_callsAtMost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms envT_callsAtMost

end Membership.Zk.Compose

end
