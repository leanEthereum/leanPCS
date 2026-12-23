-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `FlagT`): `T`'s bad opening in the two-call model. The stages (`stageB5`, `proofOf5`), the
-- duplex discipline, the hash lengths, the chain bound (`prEvent_stagedV_le`), the run at a log
-- (`simulateQ_look_of_mem_support`, `look_bind`) and the honest algebra (`HonestClaims5`) are WP-Q's
-- (`formal/Completeness5`); the random-permutation transfer (`rpm_le_rom`) is `E2ECompleteness`'s, after leanerVM
-- `mumbai` (6175f1a0, MIT OR Apache-2.0).
import ZK5End.StepWTCost
import Completeness5.Grinding5
import Completeness5.End5
import Completeness5.Chain5
import Completeness5.Cost5
import Completeness5.BadS
import N2Claims

/-!
# `T`'s bad opening in the two-call model

**`flagRunT good stmt w coins`**: the honest run to `T`'s claim with Keccak-256 and Keccak-f[1600] the calls, in
the stages' shape (`stagedV`): stage A (`stageAT`: the index's and `W`'s commitments, the label's hash: no setup),
`α`, stage B (`stageB5`: `T`'s data and commitment), `s`, then `flagC`: the prover's own reduction and the verdict
`BadOpen … || long` on `T`'s claim (clamped to `28` coordinates, as the environment hands it on).

* **`flag_false_of_look`**: at non-degenerate challenges (`α ∉ A`, `s ∉ S α`, `s ∉ K`) the verdict is `false`,
  from `HonestClaims5 A S` (the claim is the table's, `reduce5_core`: the prover's reduction is the chain) and
  `GoodT good` (the claim point is good off `s ∈ K`, `N2Claims`).
* **`prEvent_flagRunT_le`**: over the random permutation, `Pr[verdict] ≤ |A|/2^192 + (Bnd + 2^64)/2^192 +
  2^-256 + rpmError (2^48)`: the transfer (`rpm_le_rom`), the chain bound (`prEvent_stagedV_le`, the degenerate
  `s` widened by `K`), and nothing at non-degenerate challenges.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Prover (Tree)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript PcsQuotient5
open E2ECompleteness (runAt ro HashOK Regular challengeOf_regular)
open E2ECompleteness.Pcs (look_bind look_pure look_callKeccak256 commitmentWithH simulateQ_commitmentWithH in3)
open scoped ENNReal

set_option autoImplicit false

-- The membership circuit is a closed term of `2^22` rows: never evaluate it.
attribute [local irreducible] PcsQuotient.membershipBuilder

namespace V5z.StepWT

attribute [local irreducible] tableData honestTData

noncomputable section

/-! ### The run -/

section Run

variable (good : List E → Prop) (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5)

/-- **Stage A of the flag's run**: the prover's index and `W`'s commitments, the label's hash (the setup's slot is
the prover's index). -/
def stageAT : OracleComp KeccakCalls (AuxA5 × Digest × CommitmentScalars) := do
  let (indexTree, index) ← commitmentWithH callKeccak256 hc5.cellVars hc5.wiringTable5
  let (wTree, wCom) ← commitmentWithH callKeccak256 (hc5.cellVars + 2) (honestW w coins)
  let s₀ ← callKeccak256 (label5 index stmt)
  return ((index, indexTree, index, wTree, wCom), s₀, .of wCom)

/-- **`T`'s bad claim**: the claim clamped to `28` coordinates is bad (`BadOpen`) or long. -/
def badT (table : Array K) (com c : Commitment) (cl : Claim) : Bool :=
  BadOpen good table com c (clampN 28 cl) || decide (V5zCore.tLayout.n < (clampN 28 cl).point.length)

/-- **The flag's tail**: the prover's own reduction, then the verdict on `T`'s claim. -/
def flagC (a : AuxA5) (b : AuxB5) (_s₁ s₂ : Digest) : OracleComp KeccakCalls Bool := do
  match ← reduceWith5H callKeccak256 hc5.logRows a.2.2.1 stmt (proofOf5 w coins a b s₂) with
  | none => return false
  | some r => return badT good (honestT coins b.1) b.2.2 r.commitments.table r.claims.copy

/-- **The flag's run** in the stages' shape. -/
def flagRunT : OracleComp KeccakCalls (Bool × (E × Option E)) :=
  stagedV challengeOf (stageAT stmt w coins) (stageB5 stmt w coins) (flagC good stmt w coins)

end Run

/-! ### Its discipline, hash lengths and cost -/

section Props

variable (good : List E → Prop) (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5)

theorem hOnly_stageAT : HOnly (stageAT stmt w coins) := by
  unfold stageAT
  refine (E2ECompleteness.Pcs.hOnly_commitmentWithH _ _).bind fun x ↦ ?_
  rcases x with ⟨_, _⟩
  refine (E2ECompleteness.Pcs.hOnly_commitmentWithH _ _).bind fun y ↦ ?_
  rcases y with ⟨_, _⟩
  exact (hOnly_queryH _).bind fun _ ↦ hOnly_pure _

theorem hashOK_stageAT : HashOK Good5 (stageAT stmt w coins) := by
  have hP : ∀ m, E2ECompleteness.Pcs.CommitLen m → Good5 m := fun _ h ↦ good5_of_commitLen h
  unfold stageAT
  refine E2ECompleteness.HashOK.bind (E2ECompleteness.Pcs.hashOK_commitmentWithH hP _ _) fun x ↦ ?_
  rcases x with ⟨_, _⟩
  refine E2ECompleteness.HashOK.bind (E2ECompleteness.Pcs.hashOK_commitmentWithH hP _ _) fun y ↦ ?_
  rcases y with ⟨_, _⟩
  exact E2ECompleteness.HashOK.bind (E2ECompleteness.hashOK_callKeccak256 (good5_label5 _ stmt))
    fun _ ↦ E2ECompleteness.HashOK.pure _ _

theorem disc_flagC (a : AuxA5) (b : AuxB5) (s₁ s₂ : Digest) : E2ECompleteness.Pcs.Disc (flagC good stmt w coins a b s₁ s₂) := by
  unfold flagC
  refine (E2ECompleteness.Pcs.disc_of_hOnly (hOnly_reduceWith5H _ _ _ _)).bind fun o ↦ ?_
  split <;> exact E2ECompleteness.Pcs.disc_pure _

theorem duplexVm_flagRunT : DuplexVm (flagRunT good stmt w coins) [] :=
  (duplexVm_iff_duplexP _ _).mpr
    (disc_stagedV _ _ _ _ (E2ECompleteness.Pcs.disc_of_hOnly (hOnly_stageAT stmt w coins))
      (fun a s₁ ↦ E2ECompleteness.Pcs.disc_of_hOnly (hOnly_stageB5 stmt w coins a s₁))
      (fun a b s₁ s₂ ↦ disc_flagC good stmt w coins a b s₁ s₂) [])

theorem cost_stageAT :
    E2ECompleteness.Pcs.Cost.QC (stageAT stmt w coins)
      (E2ECompleteness.Pcs.Cost.comCost hc5.cellVars +
        (E2ECompleteness.Pcs.Cost.comCost (hc5.cellVars + 2) + (1 + 0))) := by
  unfold stageAT
  exact (E2ECompleteness.Pcs.Cost.qc_commitmentWithH _ _).bind fun _ ↦
    (E2ECompleteness.Pcs.Cost.qc_commitmentWithH _ _).bind fun _ ↦
      (E2ECompleteness.Pcs.Cost.qc_H_le (k := 1) (by rw [PcsQuotient5.length_label5]; omega)).bind fun _ ↦
        E2ECompleteness.Pcs.Cost.qc_pure _ 0

theorem cost_flagC (a : AuxA5) (b : AuxB5) (s₁ s₂ : Digest) :
    E2ECompleteness.Pcs.Cost.QC (flagC good stmt w coins a b s₁ s₂) (7 + 0) := by
  unfold flagC
  refine E2ECompleteness.Pcs.Cost.QC.mono (a := 6 + 0) (qc_reduceWith5H_bind _ _ _ _ _ _ fun o _ ↦ ?_) (by norm_num)
  split <;> exact E2ECompleteness.Pcs.Cost.qc_pure _ _

theorem cost_flagRunT : Common.QueryCostAtMost (flagRunT good stmt w coins) hashBlocks (2 ^ 48) := by
  unfold flagRunT
  refine (cost_stagedV _ _ _ _ _ _ _ (cost_stageAT stmt w coins) (fun a s₁ ↦ cost_stageB5 stmt w coins a s₁)
    (fun a b s₁ s₂ ↦ cost_flagC good stmt w coins a b s₁ s₂)).mono ?_
  rw [PcsQuotient5.hc5_cellVars]
  norm_num [E2ECompleteness.Pcs.Cost.comCost]

end Props

/-! ### The verdict at non-degenerate challenges -/

/-- **`good` holds at `T`'s claim point off `s ∈ K`**: what the flag needs of `good`. -/
def GoodT (good : List E → Prop) : Prop :=
  ∀ (stmt : Statement) (α s t r : E) (vals : Fin 3 → E) (nU nV : E) (cl : Claims),
    claimsAt5 hc5.logRows stmt α s t r vals nU nV = some cl → ¬ MaskBad.InK K s → good cl.copy.point

/-- `K` in `E`: the image of `K` (no enumeration of `E`). -/
def kSet : Finset E := Finset.univ.image (algebraMap K E)

theorem card_kSet_le : kSet.card ≤ 2 ^ 64 :=
  Finset.card_image_le.trans (by
    rw [Finset.card_univ]
    convert MaskBad.card_K.le)

theorem mem_kSet {s : E} (h : MaskBad.InK K s) : s ∈ kSet := by
  obtain ⟨a, rfl⟩ := h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

/-- The degenerate `s` widened by `K`. -/
def badSK (S : E → Finset E) (α : E) : Finset E := S α ∪ kSet

theorem stageAT_id (H : Bytes → Digest) (F : KeccakState → KeccakState) (stmt : Statement) (w : Secret)
    (coins : V5zCore.Coins5) :
    runAt H F (stageAT stmt w coins) =
      (((commitmentWithH (m := Id) H hc5.cellVars hc5.wiringTable5).2,
        (commitmentWithH (m := Id) H hc5.cellVars hc5.wiringTable5).1,
        (commitmentWithH (m := Id) H hc5.cellVars hc5.wiringTable5).2,
        (commitmentWithH (m := Id) H (hc5.cellVars + 2) (honestW w coins)).1,
        (commitmentWithH (m := Id) H (hc5.cellVars + 2) (honestW w coins)).2),
      H (label5 (commitmentWithH (m := Id) H hc5.cellVars hc5.wiringTable5).2 stmt),
      .of (commitmentWithH (m := Id) H (hc5.cellVars + 2) (honestW w coins)).2) := by
  simp only [stageAT, runAt, simulateQ_bind, simulateQ_pure, simulateQ_commitmentWithH, simulateQ_queryH,
    implH_totalImpl]
  rfl

/-- **At `1 + t + s = 0` the reduction has no claims** (`degenerate5`). -/
theorem claimsAt5_eq_none_of {lr : ℕ} {stmt : Statement} {α s t r : E} {vals : Fin 3 → E} {nU nV : E}
    (h : 1 + t + s = 0) : claimsAt5 lr stmt α s t r vals nU nV = none := by
  unfold claimsAt5
  dsimp only
  rw [if_pos]
  unfold degenerate5
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  left; left
  exact ⟨1 + t + s, by simp, h⟩

/-- **`Accept5.reduce5_core` with the conic parameter `t` named** (v5c: `t` is the third challenge). -/
theorem reduce5_core' (H : Bytes → Digest) (stmt : Statement) (index cw ct : Commitment) (s₀ s₁ s₂ : Digest)
    (vals : Fin 3 → E) (nU nV : E)
    (h₀ : H (label5 index stmt) = s₀) (h₁ : H (in3 s₀ (.of cw)) = s₁) (h₂ : H (in3 s₁ (.of ct)) = s₂) :
    ∃ t r : E, reduceWith5H (m := Id) H hc5.logRows index stmt ⟨.of cw, .of ct, vals, nU, nV⟩ =
      (claimsAt5 hc5.logRows stmt (challengeOf s₁) (challengeOf s₂) t r vals nU nV).map
        fun claims ↦ ⟨⟨cw, ct⟩, claims⟩ :=
  let ⟨r, h⟩ := Accept5.reduce5_core H stmt index cw ct s₀ s₁ s₂ vals nU nV h₀ h₁ h₂
  ⟨_, r, h⟩

set_option maxHeartbeats 2000000 in
/-- **At non-degenerate challenges the flag's verdict is `false`**, on every run at a log. -/
theorem flag_false_of_look {A : Finset E} {S : E → Finset E} (hH : HonestClaims5 A S) {good : List E → Prop}
    (hG : GoodT good) {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (coins : V5zCore.Coins5)
    {ℓ : Log} {zz : Bool × (E × Option E)}
    (hz : simulateQ (lookImpl ℓ) (flagRunT good stmt w coins) = some zz)
    (hgood : ¬ BadV A (badSK S) zz.2) : zz.1 = false := by
  let Ht : Bytes → Digest := fun x ↦ (lookH ℓ x).getD default
  let Ft : KeccakState → KeccakState := fun s ↦ (lookF ℓ s).getD default
  have hHt : ∀ x u, lookH ℓ x = some u → Ht x = u := fun x u hx ↦ by simp [Ht, hx]
  have hFt : ∀ s u, lookF ℓ s = some u → Ft s = u := fun s u hs ↦ by simp [Ft, hs]
  have hid : ∀ {β : Type} (oa : OracleComp KeccakCalls β) (r : β),
      simulateQ (lookImpl ℓ) oa = some r → runAt Ht Ft oa = r :=
    fun oa r h ↦ simulateQ_id_of_look ℓ Ht Ft hHt hFt oa r h
  unfold flagRunT stagedV at hz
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
  have hA := hid _ _ hx
  rw [stageAT_id] at hA
  subst hA
  have h₁ := hHt _ _ (look_callKeccak256 hs₁)
  have h₂ := hHt _ _ (look_callKeccak256 hs₂)
  obtain ⟨dt, hdt, hcl⟩ := hH stmt w hrel coins _ hα
  rw [Accept5.stageB5_id Ht Ft stmt w coins _ s₁ hdt, Option.some.injEq] at hB
  generalize hcT : commitmentWithH (m := Id) Ht (hc5.cellVars + 4) (honestT coins dt) = cT at hB
  subst hB
  dsimp only at h₁ h₂ hv
  have hv' := hid _ _ hv
  simp only [flagC, runAt, simulateQ_bind, simulateQ_reduceWith5H, implH_totalImpl] at hv'
  obtain ⟨t, r, hred⟩ := reduce5_core' Ht stmt _ _ cT.2 _ s₁ s₂
    (honestVals w coins (challengeOf s₂)).1 (honestVals w coins (challengeOf s₂)).2.1
    (honestVals w coins (challengeOf s₂)).2.2 rfl h₁ h₂
  by_cases h1 : 1 + t + challengeOf s₂ = 0
  · rw [claimsAt5_eq_none_of h1, Option.map_none] at hred
    simp only [proofOf5] at hv'
    rw [hred] at hv'
    rw [← hv']
    rfl
  obtain ⟨cl, hcl', -, -, hT⟩ := hcl _ hsS t r h1
  have hlen := (Accept5.claimsAt5_lengths hcl').2.2
  rw [hcl', Option.map_some] at hred
  simp only [proofOf5] at hv'
  rw [hred] at hv'
  rw [← hv']
  show badT good (honestT coins dt) cT.2 cT.2 cl.copy = false
  have hcp : clampN 28 cl.copy = cl.copy := clampN_of_le (by rw [hlen, Accept5.hc5_cellVars])
  have hgd : good cl.copy.point := hG stmt _ _ _ _ _ _ _ _ hcl' hsK
  have hl : ¬ V5zCore.tLayout.n < cl.copy.point.length := by
    rw [hlen, Accept5.hc5_cellVars, V5zCore.tLayout_n]; omega
  unfold badT BadOpen
  rw [hcp]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨fun h ↦ h.elim (fun h ↦ h rfl) (fun h ↦ h.elim (fun h ↦ h hT.symm) (fun h ↦ h hgd)), hl⟩

theorem card_badSK_le {S : E → Finset E} {Bnd : ℕ} (hS : ∀ a, (S a).card ≤ Bnd) (a : E) :
    (badSK S a).card ≤ Bnd + 2 ^ 64 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (hS a) card_kSet_le)

/-- **In the two-call random-oracle model the flag is raised only at degenerate challenges.** -/
theorem prEvent_flag_rom_zero {A : Finset E} {S : E → Finset E} (hH : HonestClaims5 A S) {good : List E → Prop}
    (hG : GoodT good) {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (coins : V5zCore.Coins5) :
    Pr{let z ← (simulateQ ro (flagRunT good stmt w coins)).run' ∅}[z.1 = true ∧ ¬ BadV A (badSK S) z.2] = 0 := by
  have e : Pr{let z ← (simulateQ ro (flagRunT good stmt w coins)).run' ∅}[z.1 = true ∧ ¬ BadV A (badSK S) z.2] =
      Pr{let z ← (simulateQ loggedRO (flagRunT good stmt w coins)).run []}[
        z.1.1 = true ∧ ¬ BadV A (badSK S) z.1.2] := by
    rw [StateT.run'_eq, prEvent_map]
    exact prEvent_run_randomOracle_eq_loggedRO _
      (fun (z : Bool × (E × Option E)) _ ↦ z.1 = true ∧ ¬ BadV A (badSK S) z.2)
  rw [e]
  generalize hX : flagRunT good stmt w coins = X at *
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hev ↦ ?_
  have hlook := E2ECompleteness.Pcs.look_of_mem_loggedRO X z hz
  rw [← hX] at hlook
  have := flag_false_of_look hH hG hrel coins hlook hev.2
  rw [hev.1] at this
  cases this

/-- **`T`'s bad opening over the random permutation** (the two-call run): at most
`|A| / 2^192 + (Bnd + 2^64) / 2^192 + 2^-256 + rpmError (2^48)`. -/
theorem prEvent_flagRunT_le {A : Finset E} {S : E → Finset E} {Bnd : ℕ} (hH : HonestClaims5 A S)
    (hS : ∀ a, (S a).card ≤ Bnd) {good : List E → Prop} (hG : GoodT good) {stmt : Statement} {w : Secret}
    (hrel : Relation stmt w) (coins : V5zCore.Coins5) :
    Pr{let z ← (simulateQ keccakCallsOverRandomPermutation (flagRunT good stmt w coins)).run' []}[z.1 = true] ≤
      ((A.card : ℝ≥0∞) / 2 ^ 192 + ((Bnd + 2 ^ 64 : ℕ) : ℝ≥0∞) / 2 ^ 192 + 1 / 2 ^ 256) + rpmError (2 ^ 48) := by
  refine E2ECompleteness.rpm_le_rom _ (duplexVm_flagRunT good stmt w coins) (cost_flagRunT good stmt w coins)
    (fun z ↦ z.1 = true) ?_
  refine (prEvent_le_prEvent_add_prEvent_and_not _ _
    (fun z : Bool × (E × Option E) ↦ BadV A (badSK S) z.2)).trans ?_
  rw [prEvent_flag_rom_zero hH hG hrel coins, add_zero]
  have hc : Pr{let z ← (simulateQ ro (flagRunT good stmt w coins)).run' ∅}[BadV A (badSK S) z.2] =
      Pr{let z ← (simulateQ ro (flagRunT good stmt w coins)).run ∅}[BadV A (badSK S) z.1.2] := by
    rw [StateT.run'_eq, prEvent_map]
  rw [hc]
  exact prEvent_stagedV_le _ challengeOf_regular A (badSK S) (Bnd + 2 ^ 64) (card_badSK_le hS) _ _ _
    (hashOK_stageAT stmt w coins) (hashOK_stageB5 stmt w coins) ∅ fun m hm ↦ absurd rfl hm

end

end V5z.StepWT
