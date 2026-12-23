-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `FlagW2`): `W`'s bad opening, `T` simulated, in the two-call model. As `StepWTFlagRom`, after
-- WP-Q's `Completeness5` (the stages' shape, the chain bound, the run at a log, `HonestClaims5`) and
-- `E2ECompleteness`'s random-permutation transfer; leanerVM `mumbai` (6175f1a0, MIT OR Apache-2.0).
import ZK5End.StepWTFlagT

/-!
# `W`'s bad opening, `T` simulated, in the two-call model

**`flagRunW good stmt w coins ys`**: stage A (`stageAT`), `α`, stage B (`stageBWG`: `T`'s data and its simulated
commitment over the chain answers `ys`: the levels over their digests, the root, the out-of-domain point, the table's
answer there), `s`, then the prover's reduction and the verdict on `W`'s claim (clamped to `26` coordinates).
**`prEvent_flagRunW_le`**: over the random permutation, at most `|A|/2^192 + (Bnd + 2^64)/2^192 + 2^-256 +
rpmError (2^48)`; at non-degenerate challenges the verdict is `false` (`flagW_false_of_look`).
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Prover (Tree levelsWithHash)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript PcsQuotient5
open E2ECompleteness (runAt ro HashOK Regular challengeOf_regular)
open E2ECompleteness.Pcs (look_bind look_pure look_callKeccak256 commitmentWithH oodPointWithH in3)
open scoped ENNReal

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder

namespace V5z.StepWT

noncomputable section

/-! ### The run -/

/-- The level-0 digests of `T`'s simulated commitment: each leaf chain's last answer's digest. -/
def tDigests (ys : Array (Array KeccakState)) : Array Digest :=
  ys.map fun y ↦ MerkleHide.KeccakLeaf.keccakChain.out (y.getD 3 default)

section Generic

variable (good : List E → Prop) (c : HalfCircuit) (stmt : Statement) (Wt : Array K) (tdF : E → Option MaskKer.TData)
  (Tt : MaskKer.TData → Array K) (vF : E → (Fin 3 → E) × E × E) (ys : Array (Array KeccakState))

/-- `T`'s data and its simulated commitment from `s₁`, or nothing. -/
def stageBW0 (s₁ : Digest) : OracleComp KeccakCalls (Option (MaskKer.TData × Commitment)) :=
  match tdF (challengeOf s₁) with
  | none => pure none
  | some dt => do
    let levels ← levelsWithHash callKeccak256 (height V5zCore.tLayout.n) (tDigests ys)
    let root : Digest := (levels.toArray.getD (height V5zCore.tLayout.n) #[]).getD 0 default
    let z ← oodPointWithH callKeccak256 V5zCore.tLayout.n root
    pure (some (dt, ⟨root, tableEval (Tt dt) z⟩))

/-- **Stage B, `T` simulated**: `T`'s data and simulated commitment, with its scalars. -/
def stageBWG (_a : AuxA5) (s₁ : Digest) :
    OracleComp KeccakCalls (Option ((MaskKer.TData × Commitment) × CommitmentScalars)) :=
  (Option.map fun b : MaskKer.TData × Commitment ↦ (b, CommitmentScalars.of b.2)) <$> stageBW0 tdF Tt ys s₁

/-- The reduction proof, `T`'s commitment the simulated one. -/
def proofOfW (a : AuxA5) (b : MaskKer.TData × Commitment) (s₂ : Digest) : V5zCore.ReductionProof5 :=
  ⟨.of a.2.2.2.2, .of b.2, (vF (challengeOf s₂)).1, (vF (challengeOf s₂)).2.1, (vF (challengeOf s₂)).2.2⟩

/-- **`W`'s bad claim**: the claim clamped to `26` coordinates is bad. -/
def badW (table : Array K) (com c' : Commitment) (cl : Claim) : Bool := BadOpen good table com c' (clampN 26 cl)

/-- The flag's tail: the prover's reduction, the verdict on `W`'s claim. -/
def flagCWG (a : AuxA5) (b : MaskKer.TData × Commitment) (_s₁ s₂ : Digest) : OracleComp KeccakCalls Bool := do
  match ← reduceWith5H callKeccak256 c.logRows a.2.2.1 stmt (proofOfW vF a b s₂) with
  | none => return false
  | some r => return badW good Wt a.2.2.2.2 r.commitments.witness r.claims.witness

/-- **`W`'s flag run, `T` simulated, in the stages' shape.** -/
def flagRunWG : OracleComp KeccakCalls (Bool × (E × Option E)) :=
  stagedV challengeOf (stageAG' c stmt Wt) (stageBWG tdF Tt ys) (flagCWG good c stmt Wt vF)

theorem hOnly_stageBW0 (s₁ : Digest) : HOnly (stageBW0 tdF Tt ys s₁) := by
  unfold stageBW0
  split
  · exact hOnly_pure _
  · exact (hOnly_levelsM _ _).bind fun _ ↦ (E2ECompleteness.Pcs.hOnly_oodPointWithH _ _).bind fun _ ↦ hOnly_pure _

theorem hOnly_stageBWG (a : AuxA5) (s₁ : Digest) : HOnly (stageBWG tdF Tt ys a s₁) :=
  E2ECompleteness.Pcs.hOnly_map _ (hOnly_stageBW0 tdF Tt ys s₁)

theorem hashOK_levels (P : Bytes → Prop) (hP : ∀ m, E2ECompleteness.Pcs.CommitLen m → P m) :
    ∀ (k : ℕ) (level : Array Digest), HashOK P (levelsWithHash callKeccak256 k level) := by
  intro k
  induction k with
  | zero => intro level; exact E2ECompleteness.HashOK.pure _ _
  | succ k ih =>
    intro level
    unfold LeanVM.Prover.levelsWithHash
    refine E2ECompleteness.HashOK.bind ?_ fun up ↦ E2ECompleteness.HashOK.bind (ih up) fun _ ↦
      E2ECompleteness.HashOK.pure _ _
    unfold LeanVM.Prover.parentsWithHash
    refine E2ECompleteness.Pcs.HashOK.arrayMapM _
      (fun j ↦ E2ECompleteness.hashOK_callKeccak256 (hP _ (Or.inr (Or.inl ?_)))) _
    rw [List.length_append, E2ECompleteness.length_digestBytes, E2ECompleteness.length_digestBytes]

theorem hashOK_stageBWG (a : AuxA5) (s₁ : Digest) : HashOK PcsQuotient5.Good5 (stageBWG tdF Tt ys a s₁) := by
  have hP : ∀ m, E2ECompleteness.Pcs.CommitLen m → PcsQuotient5.Good5 m := fun _ h ↦ good5_of_commitLen h
  refine E2ECompleteness.HashOK.map _ ?_
  unfold stageBW0
  split
  · exact E2ECompleteness.HashOK.pure _ _
  · exact E2ECompleteness.HashOK.bind (hashOK_levels _ hP _ _) fun _ ↦
      E2ECompleteness.HashOK.bind (E2ECompleteness.Pcs.hashOK_oodPointWithH hP _ _) fun _ ↦
        E2ECompleteness.HashOK.pure _ _

theorem disc_flagCWG (a : AuxA5) (b : MaskKer.TData × Commitment) (s₁ s₂ : Digest) :
    E2ECompleteness.Pcs.Disc (flagCWG good c stmt Wt vF a b s₁ s₂) := by
  unfold flagCWG
  refine (E2ECompleteness.Pcs.disc_of_hOnly (hOnly_reduceWith5H _ _ _ _)).bind fun o ↦ ?_
  split <;> exact E2ECompleteness.Pcs.disc_pure _

theorem cost_stageBWG (a : AuxA5) (s₁ : Digest) :
    E2ECompleteness.Pcs.Cost.QC (stageBWG tdF Tt ys a s₁) (2 ^ height V5zCore.tLayout.n + (V5zCore.tLayout.n + 0)) := by
  refine E2ECompleteness.Pcs.Cost.QC.map _ ?_
  unfold stageBW0
  split
  · exact E2ECompleteness.Pcs.Cost.qc_pure _ _
  · exact (E2ECompleteness.Pcs.Cost.qc_levels _ _).bind fun _ ↦
      (E2ECompleteness.Pcs.Cost.qc_oodPointWithH _ _).bind fun _ ↦ E2ECompleteness.Pcs.Cost.qc_pure _ 0

theorem cost_flagCWG (a : AuxA5) (b : MaskKer.TData × Commitment) (s₁ s₂ : Digest) :
    E2ECompleteness.Pcs.Cost.QC (flagCWG good c stmt Wt vF a b s₁ s₂) (7 + 0) := by
  unfold flagCWG
  refine E2ECompleteness.Pcs.Cost.QC.mono (a := 6 + 0) (qc_reduceWith5H_bind _ _ _ _ _ _ fun o _ ↦ ?_) (by norm_num)
  split <;> exact E2ECompleteness.Pcs.Cost.qc_pure _ _

end Generic

/-- **`W`'s flag run, `T` simulated, deployed.** -/
def flagRunW (good : List E → Prop) (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5)
    (ys : Array (Array KeccakState)) : OracleComp KeccakCalls (Bool × (E × Option E)) :=
  flagRunWG good hc5 stmt (honestW w coins) (honestTData stmt w coins) (honestT coins) (honestVals w coins) ys

section Props

variable (good : List E → Prop) (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5)
  (ys : Array (Array KeccakState))

theorem stageAG'_eq : stageAG' hc5 stmt (honestW w coins) = stageAT stmt w coins := rfl

theorem duplexVm_flagRunW : DuplexVm (flagRunW good stmt w coins ys) [] :=
  (duplexVm_iff_duplexP _ _).mpr
    (disc_stagedV _ _ _ _ (E2ECompleteness.Pcs.disc_of_hOnly (by rw [stageAG'_eq]; exact hOnly_stageAT stmt w coins))
      (fun a s₁ ↦ E2ECompleteness.Pcs.disc_of_hOnly (hOnly_stageBWG _ _ _ a s₁))
      (fun a b s₁ s₂ ↦ disc_flagCWG good hc5 stmt _ _ a b s₁ s₂) [])

theorem cost_flagRunW : Common.QueryCostAtMost (flagRunW good stmt w coins ys) hashBlocks (2 ^ 48) := by
  unfold flagRunW flagRunWG
  rw [stageAG'_eq]
  refine (cost_stagedV _ _ _ _ _ _ _ (cost_stageAT stmt w coins) (fun a s₁ ↦ cost_stageBWG _ _ ys a s₁)
    (fun a b s₁ s₂ ↦ cost_flagCWG good hc5 stmt _ _ a b s₁ s₂)).mono ?_
  rw [PcsQuotient5.hc5_cellVars]
  norm_num [E2ECompleteness.Pcs.Cost.comCost, height, V5zCore.tLayout_n, PcsQuotient.laneFold, logInvRate]

end Props

/-! ### The verdict at non-degenerate challenges -/

/-- **`good` holds at `W`'s claim point off `s ∈ K`.** -/
def GoodW (good : List E → Prop) : Prop :=
  ∀ (stmt : Statement) (α s t r : E) (vals : Fin 3 → E) (nU nV : E) (cl : Claims),
    claimsAt5 hc5.logRows stmt α s t r vals nU nV = some cl → ¬ MaskBad.InK K s → good cl.witness.point

set_option maxHeartbeats 2000000 in
/-- **At non-degenerate challenges `W`'s flag is `false`**, on every run at a log. -/
theorem flagW_false_of_look {A : Finset E} {S : E → Finset E} (hH : HonestClaims5 A S) {good : List E → Prop}
    (hG : GoodW good) {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (coins : V5zCore.Coins5)
    (ys : Array (Array KeccakState)) {ℓ : Log} {zz : Bool × (E × Option E)}
    (hz : simulateQ (lookImpl ℓ) (flagRunW good stmt w coins ys) = some zz)
    (hgood : ¬ BadV A (badSK S) zz.2) : zz.1 = false := by
  let Ht : Bytes → Digest := fun x ↦ (lookH ℓ x).getD default
  let Ft : KeccakState → KeccakState := fun s ↦ (lookF ℓ s).getD default
  have hHt : ∀ x u, lookH ℓ x = some u → Ht x = u := fun x u hx ↦ by simp [Ht, hx]
  have hFt : ∀ s u, lookF ℓ s = some u → Ft s = u := fun s u hs ↦ by simp [Ft, hs]
  have hid : ∀ {β : Type} (oa : OracleComp KeccakCalls β) (r : β),
      simulateQ (lookImpl ℓ) oa = some r → runAt Ht Ft oa = r :=
    fun oa r h ↦ simulateQ_id_of_look ℓ Ht Ft hHt hFt oa r h
  unfold flagRunW flagRunWG stagedV at hz
  rw [stageAG'_eq] at hz
  obtain ⟨x, hx, hz⟩ := look_bind hz
  obtain ⟨s₁, hs₁, hz⟩ := look_bind hz
  obtain ⟨o, ho, hz⟩ := look_bind hz
  have hB := hid _ _ ho
  rcases o with _ | y
  · obtain rfl := look_pure hz
    rfl
  obtain ⟨s₂, hs₂, hz⟩ := look_bind hz
  obtain ⟨v, hv, hz⟩ := look_bind hz
  obtain rfl := look_pure hz
  have hα : challengeOf s₁ ∉ A := fun h ↦ hgood (Or.inl h)
  have hs : challengeOf s₂ ∉ badSK S (challengeOf s₁) := fun h ↦ hgood (Or.inr ⟨_, rfl, h⟩)
  have hsS : challengeOf s₂ ∉ S (challengeOf s₁) := fun h ↦ hs (Finset.mem_union_left _ h)
  have hsK : ¬ MaskBad.InK K (challengeOf s₂) := by
    intro h
    have hk : challengeOf s₂ ∈ kSet := mem_kSet h
    exact hs (by unfold badSK; exact Finset.mem_union_right _ hk)
  -- Stage B's output carries its commitment's scalars.
  have hy : y.2 = CommitmentScalars.of y.1.2 := by
    simp only [stageBWG, runAt, simulateQ_map] at hB
    obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.mp hB
    rw [← hb]
  have hA := hid _ _ hx
  rw [stageAT_id] at hA
  subst hA
  have h₁ := hHt _ _ (look_callKeccak256 hs₁)
  have h₂ := hHt _ _ (look_callKeccak256 hs₂)
  rw [hy] at h₂
  obtain ⟨dt, -, hcl⟩ := hH stmt w hrel coins _ hα
  dsimp only at h₁ h₂ hv
  have hv' := hid _ _ hv
  simp only [flagCWG, runAt, simulateQ_bind, simulateQ_reduceWith5H, implH_totalImpl] at hv'
  obtain ⟨t, r, hred⟩ := reduce5_core' Ht stmt _ _ y.1.2 _ s₁ s₂
    (honestVals w coins (challengeOf s₂)).1 (honestVals w coins (challengeOf s₂)).2.1
    (honestVals w coins (challengeOf s₂)).2.2 rfl h₁ h₂
  by_cases h1 : 1 + t + challengeOf s₂ = 0
  · rw [claimsAt5_eq_none_of h1, Option.map_none] at hred
    simp only [proofOfW] at hv'
    rw [hred] at hv'
    rw [← hv']
    rfl
  obtain ⟨cl, hcl', hW, -, -⟩ := hcl _ hsS t r h1
  have hlen := (Accept5.claimsAt5_lengths hcl').1
  rw [hcl', Option.map_some] at hred
  simp only [proofOfW] at hv'
  rw [hred] at hv'
  rw [← hv']
  show badW good (honestW w coins) _ _ cl.witness = false
  have hcp : clampN 26 cl.witness = cl.witness := clampN_of_le (by rw [hlen, Accept5.hc5_cellVars])
  have hgd : good cl.witness.point := hG stmt _ _ _ _ _ _ _ _ hcl' hsK
  unfold badW BadOpen
  rw [hcp]
  simp only [decide_eq_false_iff_not]
  exact fun h ↦ h.elim (fun h ↦ h rfl) (fun h ↦ h.elim (fun h ↦ h hW.symm) (fun h ↦ h hgd))

/-- **In the random-oracle model `W`'s flag is raised only at degenerate challenges.** -/
theorem prEvent_flagW_rom_zero {A : Finset E} {S : E → Finset E} (hH : HonestClaims5 A S) {good : List E → Prop}
    (hG : GoodW good) {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (coins : V5zCore.Coins5)
    (ys : Array (Array KeccakState)) :
    Pr{let z ← (simulateQ ro (flagRunW good stmt w coins ys)).run' ∅}[z.1 = true ∧ ¬ BadV A (badSK S) z.2] = 0 := by
  have e : Pr{let z ← (simulateQ ro (flagRunW good stmt w coins ys)).run' ∅}[z.1 = true ∧ ¬ BadV A (badSK S) z.2] =
      Pr{let z ← (simulateQ loggedRO (flagRunW good stmt w coins ys)).run []}[
        z.1.1 = true ∧ ¬ BadV A (badSK S) z.1.2] := by
    rw [StateT.run'_eq, prEvent_map]
    exact prEvent_run_randomOracle_eq_loggedRO _
      (fun (z : Bool × (E × Option E)) _ ↦ z.1 = true ∧ ¬ BadV A (badSK S) z.2)
  rw [e]
  generalize hX : flagRunW good stmt w coins ys = X at *
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hev ↦ ?_
  have hlook := E2ECompleteness.Pcs.look_of_mem_loggedRO X z hz
  rw [← hX] at hlook
  have := flagW_false_of_look hH hG hrel coins ys hlook hev.2
  rw [hev.1] at this
  cases this

/-- **`W`'s bad opening, `T` simulated, over the random permutation** (the two-call run). -/
theorem prEvent_flagRunW_le {A : Finset E} {S : E → Finset E} {Bnd : ℕ} (hH : HonestClaims5 A S)
    (hS : ∀ a, (S a).card ≤ Bnd) {good : List E → Prop} (hG : GoodW good) {stmt : Statement} {w : Secret}
    (hrel : Relation stmt w) (coins : V5zCore.Coins5) (ys : Array (Array KeccakState)) :
    Pr{let z ← (simulateQ keccakCallsOverRandomPermutation (flagRunW good stmt w coins ys)).run' []}[z.1 = true] ≤
      ((A.card : ℝ≥0∞) / 2 ^ 192 + ((Bnd + 2 ^ 64 : ℕ) : ℝ≥0∞) / 2 ^ 192 + 1 / 2 ^ 256) + rpmError (2 ^ 48) := by
  refine E2ECompleteness.rpm_le_rom _ (duplexVm_flagRunW good stmt w coins ys) (cost_flagRunW good stmt w coins ys)
    (fun z ↦ z.1 = true) ?_
  refine (prEvent_le_prEvent_add_prEvent_and_not _ _
    (fun z : Bool × (E × Option E) ↦ BadV A (badSK S) z.2)).trans ?_
  rw [prEvent_flagW_rom_zero hH hG hrel coins ys, add_zero]
  have hc : Pr{let z ← (simulateQ ro (flagRunW good stmt w coins ys)).run' ∅}[BadV A (badSK S) z.2] =
      Pr{let z ← (simulateQ ro (flagRunW good stmt w coins ys)).run ∅}[BadV A (badSK S) z.1.2] := by
    rw [StateT.run'_eq, prEvent_map]
  rw [hc]
  unfold flagRunW flagRunWG
  rw [stageAG'_eq]
  exact prEvent_stagedV_le _ challengeOf_regular A (badSK S) (Bnd + 2 ^ 64) (card_badSK_le hS) _ _ _
    (hashOK_stageAT stmt w coins) (hashOK_stageBWG _ _ ys) ∅ fun m hm ↦ absurd rfl hm

end

end V5z.StepWT
