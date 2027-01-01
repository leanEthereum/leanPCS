-- New here: the calls of membership's honest prover and of its frame's check.
module

public import Membership.Completeness.Staged
public import PcsUse.Opening
public import Membership.Soundness.Chals
public import PcsUse.Cost
public import PcsUse.Honest

/-!
# The honest run's calls

Coins cost nothing (`liftCoins_cost`), so neither do the prover's draws (`drawsW_cost`, `drawsT_cost`); a commitment
makes at most `commitCost` calls and an opening `openCost` (`PcsUse.commit_cost'`, `PcsUse.prove_cost'`: leanPCS's
counts level by level, about `5 · 2^23` and `2^31` at `2^28` words); the chain's draws and the verifier's reduction
a few calls each (`Membership.Soundness.chainState_cost_le`, `chainRate_cost_le`: a call a block of `136` bytes), the
label `128` bytes for a well-formed statement (`stageA_cost`, `stageS_cost`, `reduceWith_cost`: `5`); the frame of an
honest proof, whose three claims have at most `834` bytes (`alwaysOk_proveAll`), at most `2^8 + 2^20`
(`frameS_cost`).
-/

@[expose] public section

open Security

namespace Membership.Completeness

open PcsUse.Honest

open LeanPcs.Protocol LeanVM.Protocol.KeccakHash Security.LeanPcs LeanVM.Protocol
open _root_.LeanPcs hiding Claim Statement elementBytes elementOfBytes
open LeanVM.Semantics (KeccakState)
open LeanVM.Parameters Spec Spec.Membership
open PcsUse (Always)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono cost_bind0)
open LeanPcs.Zk.Masked.Calls (commitCost openCost)
/-! ## Coins -/

/-- **Coins make no call.** -/
theorem liftCoins_cost {α : Type} : ∀ (c : Rpm.Coins α) (a : ℕ),
    (Rpm.liftCoins c).QueryCostAtMost Rpm.permutationCallCost a
  | .pure _, _ => trivial
  | .query _ k, _ => ⟨Nat.zero_le _, fun r ↦ liftCoins_cost (k r) _⟩

/-- `uniformDraw` makes no permutation calls. -/
theorem uniformDraw_cost (s : UInt64) (n a : ℕ) :
    (Security.Membership.uniformDraw s n).QueryCostAtMost Rpm.permutationCallCost a :=
  liftCoins_cost _ a

/-- A loop whose every step makes no call makes no call. -/
theorem forIn_cost_zero {α σ : Type} (f : α → σ → Rpm.Comp (ForInStep σ))
    (hf : ∀ a s, (f a s).QueryCostAtMost Rpm.permutationCallCost 0) :
    ∀ (l : List α) (init : σ), (forIn l init f).QueryCostAtMost Rpm.permutationCallCost 0
  | [], _ => trivial
  | a :: l, init => by
    rw [List.forIn_cons]
    refine cost_bind0 (hf a init) fun r ↦ ?_
    rcases r with b | b
    · exact trivial
    · exact forIn_cost_zero f hf l b

/-- The draws for `W` make no permutation calls. -/
theorem drawsW_cost (index : Index) :
    (drawsW Security.Membership.uniformDraw index).QueryCostAtMost Rpm.permutationCallCost 0 := by
  unfold drawsW
  simp only []
  generalize (wDraws (index.vars + 2)).1 = lo
  generalize (wDraws (index.vars + 2)).2 = hi
  refine cost_bind0 (uniformDraw_cost _ _ _) fun _ ↦ ?_
  refine cost_bind0 (forIn_cost_zero _ ?_ _ _) fun _ ↦ cost_bind0 (forIn_cost_zero _ ?_ _ _) fun _ ↦ cost_pure _ 0
  · exact fun _ _ ↦ cost_bind0 (uniformDraw_cost _ _ _) fun _ ↦ cost_pure _ 0
  · exact fun _ _ ↦ cost_bind0 (uniformDraw_cost _ _ _) fun _ ↦ cost_pure _ 0

theorem drawsT_cost (index : Index) :
    (drawsT Security.Membership.uniformDraw index).QueryCostAtMost Rpm.permutationCallCost 0 := by
  unfold drawsT
  simp only []
  generalize tDraws index.vars = l
  generalize 2 ^ kernelBits index.vars / maskChunk index.vars = c
  refine cost_bind0 (forIn_cost_zero _ ?_ _ _) fun _ ↦ cost_pure _ 0
  exact fun _ _ ↦ cost_bind0 (uniformDraw_cost _ _ _) fun _ ↦ cost_pure _ 0

/-! ## The chain -/

section Chain

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- `Chain.initWith` starts the chain at the label's state. -/
theorem initWith_eq (lab : Bytes) :
    Chain.initWith π lab = (fun h ↦ (⟨h, []⟩ : Chain)) <$> Spec.Chain.chainStateWith π lab := by
  unfold Chain.initWith
  rw [map_eq_bind_pure_comp]
  rfl

/-- `sampleWith` hashes the state and the pending bytes; the new state gives the challenge. -/
theorem sampleWith_eq (chain : Chain) :
    chain.sampleWith π = (fun h ↦ (elementOfBytes (h.drop 16), (⟨h, []⟩ : Chain))) <$>
      Spec.Chain.chainStateWith π (chain.state ++ chain.pending) := by
  unfold Chain.sampleWith
  rw [map_eq_bind_pure_comp]
  rfl

/-- `sampleTwoWith` hashes the state and the pending bytes; the rate gives two challenges and the new state. -/
theorem sampleTwoWith_eq (chain : Chain) :
    chain.sampleTwoWith π = (fun out ↦ ((elementOfBytes ((out.take Spec.Chain.stateBytes).drop 16),
        elementOfBytes ((out.drop 40).take 24)), (⟨out.take Spec.Chain.stateBytes, []⟩ : Chain))) <$>
      Spec.Chain.chainRateWith π (chain.state ++ chain.pending) := by
  unfold Chain.sampleTwoWith
  rw [map_eq_bind_pure_comp]
  rfl

end Chain

/-- A chain fresh from a draw: a 40-byte state, nothing pending. -/
def freshChain (chain : Chain) : Prop := chain.state.length = 40 ∧ chain.pending = []

/-- `Chain.initWith` always returns a fresh chain. -/
theorem always_initWith (lab : Bytes) :
    Always (Chain.initWith Rpm.queryPermutation lab) freshChain := by
  rw [initWith_eq]
  exact PcsUse.always_map ((Membership.Soundness.always_chainState _).mono fun _ h ↦ ⟨h, rfl⟩)

/-- `sampleWith` always leaves a fresh chain. -/
theorem always_sampleWith (chain : Chain) :
    Always (chain.sampleWith Rpm.queryPermutation) fun p ↦ freshChain p.2 := by
  rw [sampleWith_eq]
  exact PcsUse.always_map ((Membership.Soundness.always_chainState _).mono fun _ h ↦ ⟨h, rfl⟩)

/-- Initialising a chain on at most `n` label bytes costs at most `blocks n` permutation calls. -/
theorem initWith_cost (lab : Bytes) {n : ℕ} (h : lab.length ≤ n) :
    (Chain.initWith Rpm.queryPermutation lab).QueryCostAtMost Rpm.permutationCallCost (LeanPcs.Sound.Calls.blocks n) :=
      by
  rw [initWith_eq]
  exact cost_map _ (Membership.Soundness.chainState_cost_le _ h)

/-- Absorbing `bytes` into a fresh chain and sampling costs at most `blocks n` permutation calls when
`40 + bytes.length ≤ n`. -/
theorem sampleWith_cost {chain : Chain} (hc : freshChain chain) (bytes : Bytes) {n : ℕ}
    (h : 40 + bytes.length ≤ n) :
    ((chain.absorb bytes).sampleWith Rpm.queryPermutation).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks n) := by
  obtain ⟨st, p⟩ := chain
  obtain ⟨hs, hp⟩ := hc
  dsimp only at hs hp
  subst hp
  rw [sampleWith_eq]
  refine cost_map _ (Membership.Soundness.chainState_cost_le _ ?_)
  simp only [Chain.absorb, List.nil_append, List.length_append, hs]
  exact h

/-- Absorbing `bytes` into a fresh chain and drawing two challenges costs at most `blocks n` permutation calls when
`40 + bytes.length ≤ n`. -/
theorem sampleTwoWith_cost {chain : Chain} (hc : freshChain chain) (bytes : Bytes) {n : ℕ}
    (h : 40 + bytes.length ≤ n) :
    ((chain.absorb bytes).sampleTwoWith Rpm.queryPermutation).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks n) := by
  obtain ⟨st, p⟩ := chain
  obtain ⟨hs, hp⟩ := hc
  dsimp only at hs hp
  subst hp
  rw [sampleTwoWith_eq]
  refine cost_map _ (Membership.Soundness.chainRate_cost_le _ ?_)
  simp only [Chain.absorb, List.nil_append, List.length_append, hs]
  exact h

/-- **The reduction of a well-formed statement makes at most `5` calls**: one block for the label (`128` bytes), for
`α`'s and `s`'s messages (`80`), two for `t` and `r`'s (`160`). -/
theorem reduceWith_cost (index : Spec.LeanPcs.Commitment) {st : Statement} (hwf : st.wellFormed = true) (stream : List
    E) :
    (reduceWith Rpm.queryPermutation index st stream logRows).QueryCostAtMost Rpm.permutationCallCost 5 := by
  unfold reduceWith reduceBy
  rcases stream with _ | ⟨w0, _ | ⟨w1, _ | ⟨t0, _ | ⟨t1, _ | ⟨x, _ | ⟨c, _ | ⟨sum, _ |
    ⟨nU, _ | ⟨nV, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try exact trivial
  dsimp only
  split
  · exact trivial
  rcases hw : halvesRoot (w0, w1) with _ | wR
  · exact trivial
  rcases ht : halvesRoot (t0, t1) with _ | tR
  · exact trivial
  have hwl := Membership.Soundness.length_halvesRoot hw
  have htl := Membership.Soundness.length_halvesRoot ht
  dsimp only
  have h0 := initWith_cost (label index st) (n := 128) (Membership.Soundness.length_label index hwf).le
  refine PcsUse.Chain.cost_bind_always (a := 1) (b := 4) h0 (always_initWith _) fun ch hch ↦ ?_
  have h1 := sampleWith_cost hch wR (n := 80) (by simp [hwl])
  refine PcsUse.Chain.cost_bind_always (a := 1) (b := 3) h1 (always_sampleWith _) fun p hp ↦ ?_
  have h2 := sampleWith_cost hp tR (n := 80) (by simp [htl])
  refine PcsUse.Chain.cost_bind_always (a := 1) (b := 2) h2 (always_sampleWith _) fun q hq ↦ ?_
  have h3 := sampleTwoWith_cost hq ([x, c, sum, nU, nV].flatMap elementBytes) (n := 160) (by simp)
  exact cost_bind (a := 2) (b := 0) h3 fun _ ↦ cost_pure _ 0

/-- **The verifier's reduction makes at most `5` calls.** -/
theorem verifyWith_cost (index : Spec.LeanPcs.Commitment) (st : Statement) (stream : List E) :
    (verifyWith Rpm.queryPermutation index st stream logRows).QueryCostAtMost Rpm.permutationCallCost 5 := by
  unfold verifyWith verifyBy
  by_cases hwf : st.wellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine cost_bind (a := 5) (b := 0) (reduceWith_cost index hwf stream) fun o ↦ ?_
    split
    · split
      · split
        · exact cost_pure _ 0
        · exact cost_pure _ 0
      · exact cost_pure _ 0
    · exact cost_pure _ 0
  · simp only [hwf, Bool.not_false, ↓reduceIte]
    exact trivial

/-! ## The frame's check -/

/-- **The frame check of a frame of at most sixteen claims of at most `834` bytes makes at most `2^20` calls.** -/
theorem checkTWith_cost (index : Spec.LeanPcs.Commitment) (att : Security.Frame.Attempt)
    (hk : (att.openings.map Prod.fst).length ≤ 16) (hl : ∀ c ∈ att.openings.map Prod.fst, c.length ≤ 834) :
    (checkTWith Rpm.queryPermutation index att).QueryCostAtMost Rpm.permutationCallCost (2 ^ 20) := by
  unfold checkTWith
  split
  · refine cost_mono (cost_bind (b := 2 ^ 8 + (2 ^ 19 + 2 ^ 8)) (Membership.Soundness.chalsWith_cost _ _)
      fun o ↦ ?_) (by norm_num)
    rcases o with _ | chals
    · exact trivial
    · dsimp only
      split
      · exact trivial
      · rename_i claims h
        obtain ⟨h3, hl3⟩ := Membership.Soundness.claimBytesOf_facts h
        refine cost_bind (Membership.Soundness.pcsStatement_cost claims (by omega) hl3) fun returned ↦ ?_
        split
        · rw [← Nat.add_zero (2 ^ 19 + 2 ^ 8)]
          refine cost_bind ?_ fun _ ↦ cost_pure _ 0
          unfold Spec.Frame.blockProvesWith
          simp only []
          refine cost_bind ?_ fun _ ↦ ?_
          · refine cost_mono (PcsUse.Chain.cost_mapM _ _ fun o _ ↦ PcsUse.verifyBytesWith_cost _ _ _) ?_
            have h16 : att.openings.length ≤ 16 := by simpa using hk
            calc att.openings.length * LeanPcs.verifierCallBound
                ≤ 16 * LeanPcs.verifierCallBound := Nat.mul_le_mul_right _ h16
              _ ≤ 2 ^ 19 := by unfold LeanPcs.verifierCallBound; norm_num
          · rw [← Nat.add_zero (2 ^ 8)]
            exact cost_bind (Membership.Soundness.pcsStatement_cost _ hk hl) fun _ ↦ cost_pure _ 0
        · exact trivial
  · exact trivial

/-- **A proof of three claims of at most `834` bytes.** -/
def ProofShape (proof : Proof) : Prop :=
  (proof.openings.map Prod.fst).length = 3 ∧ ∀ c ∈ proof.openings.map Prod.fst, c.length ≤ 834

/-- **The frame of such a proof, checked, makes at most `2^8 + 2^20` calls.** -/
theorem frameS_cost (index : Spec.LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) {proof : Proof}
    (h : ProofShape proof) : CostE (frameS index choice proof) (2 ^ 8 + 2 ^ 20) := by
  unfold frameS
  refine costE_bind_always (P := fun att ↦ att.openings = proof.openings) (costE_lift ?_) (alwaysOk_lift _ ?_)
    fun att hatt ↦ ?_
  · unfold Security.Membership.honestFrame
    rw [← Nat.add_zero (2 ^ 8)]
    exact cost_bind (Membership.Soundness.pcsStatement_cost _ (by rw [h.1]; omega) h.2) fun _ ↦ cost_pure _ 0
  · unfold Security.Membership.honestFrame
    exact PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ rfl
  · rw [← Nat.add_zero (2 ^ 20)]
    refine costE_bind (costE_lift (checkTWith_cost _ _ ?_ ?_)) fun _ ↦ costE_pure _ 0
    · rw [hatt, h.1]; omega
    · rw [hatt]; exact h.2

/-! ## The stages' calls -/

variable {ε : Type} (err : Fail → ε)

/-- A commitment costs at most `commitCost shape`. -/
theorem commitS_cost (shape : Spec.LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) (f : Fail) :
    CostE (commitS Rpm.queryPermutation err shape w f) (commitCost shape) :=
  costE_someOr (PcsUse.commit_cost' shape w) _

/-- An opening at a valid shape costs at most `openCost`. -/
theorem proveS_cost {shape : Spec.LeanPcs.Shape} (hv : shape.Valid) (c : Spec.LeanPcs.Prover.Committed shape)
    (z : Vector E shape.n) (f : Fail) :
    CostE (proveS Rpm.queryPermutation err c z f) (openCost LeanVM.Prover.grindTries shape) :=
  costE_someOr (PcsUse.prove_cost' hv c z) _

/-- `stageA` costs at most `2` on a well-formed statement. -/
theorem stageA_cost (index : Index) {st : Statement} (hwf : st.wellFormed = true) (cells : Array K)
    (icom : Spec.LeanPcs.Commitment) (padding : List K) (wcom : Spec.LeanPcs.Commitment) :
    CostE (stageA Rpm.queryPermutation Security.Membership.uniformDraw err index st cells icom padding wcom) 2 := by
  unfold stageA
  refine costE_bind_always (a := 1) (b := 1) (costE_lift (initWith_cost (label icom st) (n := 128)
    (Membership.Soundness.length_label icom hwf).le)) (alwaysOk_lift _ (always_initWith _)) fun ch hch ↦ ?_
  rw [← Nat.add_zero 1]
  refine costE_bind (costE_lift (sampleWith_cost hch _ (n := 80) (by simp [sentBytes, LeanPcs.digestBytes_length])))
    fun p ↦ ?_
  rcases tdAt index st cells padding p.1 with _ | data
  · exact costE_throw _ _
  · rw [← Nat.add_zero 0]
    exact costE_bind (costE_lift (drawsT_cost _)) fun _ ↦ costE_pure _ 0

/-- `stageA` never fails and returns a fresh chain. -/
theorem alwaysOk_stageA (index : Index) (st : Statement) (cells : Array K) (icom : Spec.LeanPcs.Commitment)
    (padding : List K) (wcom : Spec.LeanPcs.Commitment) :
    AlwaysOk (stageA Rpm.queryPermutation Security.Membership.uniformDraw err index st cells icom padding wcom)
      fun a ↦ freshChain a.1 := by
  unfold stageA
  refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_lift _ (always_sampleWith _))
    fun p hp ↦ ?_
  split
  · exact alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_pure hp
  · exact alwaysOk_throw _ _

/-- `stageS` from a fresh chain costs at most `6`. -/
theorem stageS_cost (index : Index) (hl : index.circuit.logRows = logRows) (st : Statement) (cells : Array K)
    (padding : List K) (icom wcom : Spec.LeanPcs.Commitment) {chain : Chain} (hc : freshChain chain)
    (tcom : Spec.LeanPcs.Commitment) :
    CostE (stageS Rpm.queryPermutation err index st cells padding icom wcom chain tcom) 6 := by
  unfold stageS
  refine costE_bind (a := 1) (b := 5) (costE_lift (sampleWith_cost hc _ (n := 80)
    (by simp [sentBytes, LeanPcs.digestBytes_length]))) fun q ↦ ?_
  rw [← Nat.add_zero 5]
  refine costE_bind (costE_lift ?_) fun o ↦ ?_
  · rw [hl]
    exact verifyWith_cost _ _ _
  · rcases o with _ | r
    · exact costE_throw _ _
    · exact costE_pure _ _

/-! ## The honest proof's shape -/

/-- **The verifier's claims have `26`, `24` and `28` coordinates.** -/
def ClaimLengths (cl : Claims) : Prop :=
  cl.witness.point.length = 26 ∧ cl.wiring.point.length = 24 ∧ cl.copy.point.length = 28

theorem always_verifyWith (index : Spec.LeanPcs.Commitment) (st : Statement) (stream : List E) :
    Always (verifyWith Rpm.queryPermutation index st stream logRows) fun o ↦ ∀ r, o = some r → ClaimLengths r.2 := by
  unfold verifyWith verifyBy
  split
  · exact fun r hr ↦ by cases hr
  · refine PcsUse.always_bind (P := fun o ↦ ∀ red, o = some red → ClaimLengths red.claims) ?_ fun o ho ↦ ?_
    · unfold reduceWith reduceBy
      rcases stream with _ | ⟨w0, _ | ⟨w1, _ | ⟨t0, _ | ⟨t1, _ | ⟨x, _ | ⟨c, _ | ⟨sum, _ |
        ⟨nU, _ | ⟨nV, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try exact fun r hr ↦ by cases hr
      dsimp only
      split
      · exact fun r hr ↦ by cases hr
      rcases halvesRoot (w0, w1) with _ | wR
      · exact fun r hr ↦ by cases hr
      rcases halvesRoot (t0, t1) with _ | tR
      · exact fun r hr ↦ by cases hr
      · dsimp only
        refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ ?_
        refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ ?_
        refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ ?_
        refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ ?_
        intro r hr
        obtain ⟨cl, hcl, rfl⟩ := Option.map_eq_some_iff.mp hr
        exact Membership.Claims.claimsAt_lengths hcl
    · rcases o with _ | red
      · exact fun r hr ↦ by cases hr
      · dsimp only
        split
        · split
          · intro r hr
            cases hr
            exact ho red rfl
          · exact fun r hr ↦ by cases hr
        · exact fun r hr ↦ by cases hr

theorem alwaysOk_stageS (index : Index) (hl : index.circuit.logRows = logRows) (st : Statement) (cells : Array K)
    (padding : List K) (icom wcom : Spec.LeanPcs.Commitment) (chain : Chain) (tcom : Spec.LeanPcs.Commitment) :
    AlwaysOk (stageS Rpm.queryPermutation err index st cells padding icom wcom chain tcom)
      fun v ↦ ClaimLengths v.2.2 := by
  unfold stageS
  rw [hl]
  refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦
    alwaysOk_bind (alwaysOk_lift _ (always_verifyWith _ _ _)) fun o ho ↦ ?_
  split
  · exact alwaysOk_pure (ho _ rfl)
  · exact alwaysOk_throw _ _

theorem claimBytes_length (cl : Claim) (on : Spec.LeanPcs.Commitment) :
    (cl.bytes on).length = 66 + 24 * cl.point.length := by
  unfold Claim.bytes
  rw [LeanPcs.length_claimBytes]

/-- **The honest proof's three claims.** -/
theorem proofShape_proofAt (icom wcom tcom : Spec.LeanPcs.Commitment) (rev : List E) (cm : Commitments) {cl : Claims}
    (h : ClaimLengths cl) (ow oi ot : Bytes) : ProofShape (proofAt icom wcom tcom rev cm cl ow oi ot) := by
  have hmap : ((cl.pcsClaims icom cm).zip [ow, oi, ot]).map Prod.fst = cl.pcsClaims icom cm := by
    simp [Claims.pcsClaims]
  refine ⟨by rw [hmap]; rfl, fun c hc ↦ ?_⟩
  rw [hmap] at hc
  simp only [Claims.pcsClaims, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨h1, h2, h3⟩ := h
  rcases hc with rfl | rfl | rfl <;> rw [claimBytes_length] <;> omega

/-- `proveAll` never fails on the deployed rows, and its proof has the expected shape. -/
theorem alwaysOk_proveAll (draw : UInt64 → ℕ → Rpm.Comp (List K)) (index : Index)
    (hl : index.circuit.logRows = logRows) (st : Statement) (cells : Array K) :
    AlwaysOk (proveAll Rpm.queryPermutation draw err index st cells) ProofShape := by
  unfold proveAll
  refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ ?_
  refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ ?_
  refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_stageS err index hl _ _ _ _ _ _ _)
    fun v hv ↦ ?_
  refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ ?_
  exact alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_pure (proofShape_proofAt _ _ _ _ _ hv _ _ _)

end Membership.Completeness

end
