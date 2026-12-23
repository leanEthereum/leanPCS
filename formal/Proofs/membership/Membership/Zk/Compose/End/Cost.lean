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

/-! ## A first phase, the environment's work, a decision -/

/-- **A phase, then a continuation**: if the phase followed by any of the decisions `G i` costs at most `B`, and after
each possible result of the phase the continuation costs at most `E` more than the decisions do, then the phase and
the continuation cost at most `B + E`. -/
theorem phase_bind_cost {ι α β γ : Type} {ι' : Type} {spec : OracleSpec.{0, 0} ι'} {w : ι' → Nat} (x : OracleComp spec α)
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

end Membership.Zk.Compose

end
