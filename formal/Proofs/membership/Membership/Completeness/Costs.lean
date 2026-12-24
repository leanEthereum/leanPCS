-- New here: the calls of membership's honest prover and of its frame's check.
module

public import Membership.Completeness.Opening
public import Membership.Soundness.Chals
public import PcsUse.Cost

/-!
# The honest run's calls

Coins cost nothing (`liftCoins_cost`), so neither do the prover's draws (`drawsW_cost`, `drawsT_cost`); a commitment
makes at most `commitCost` calls and an opening `openCost` (`PcsUse.commit_cost'`, `PcsUse.prove_cost'`: leanPCS's
counts level by level, about `5 · 2^23` and `2^31` at `2^28` words); the chain's draws and
the verifier's reduction a few Keccak-256 calls each, the label `176` bytes for a well-formed statement
(`stageA_cost`, `stageS_cost`); the frame of an honest proof, whose three claims have at most `858` bytes
(`alwaysOk_proveAll`), at most `2^8 + 2^20` (`frameS_cost`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Completeness

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Spec Spec.Membership
open PcsUse (Always)
open Membership.Soundness (cost_bind cost_pure cost_map cost_mono keccak_cost_le)
open LeanPcs.Zk.Masked.Calls (commitCost openCost)

/-! ## Staged costs and values -/

section CostE

variable {ε α β : Type}

/-- **A staged computation's calls.** -/
abbrev CostE (x : ExceptT ε Rpm.Comp α) (a : ℕ) : Prop := x.run.QueryCostAtMost Rpm.permutationCallCost a

theorem costE_bind {x : ExceptT ε Rpm.Comp α} {f : α → ExceptT ε Rpm.Comp β} {a b : ℕ} (hx : CostE x a)
    (hf : ∀ v, CostE (f v) b) : CostE (x >>= f) (a + b) := by
  unfold CostE
  rw [ExceptT.run_bind]
  refine cost_bind hx fun r ↦ ?_
  rcases r with e | v
  · exact trivial
  · exact hf v

theorem costE_lift {c : Rpm.Comp α} {a : ℕ} (h : c.QueryCostAtMost Rpm.permutationCallCost a) :
    CostE (monadLift c : ExceptT ε Rpm.Comp α) a := by
  unfold CostE
  rw [run_lift]
  exact cost_map _ h

theorem costE_pure (v : α) (a : ℕ) : CostE (pure v : ExceptT ε Rpm.Comp α) a := by
  unfold CostE
  rw [ExceptT.run_pure]
  exact trivial

theorem costE_throw (e : ε) (a : ℕ) : CostE (throw e : ExceptT ε Rpm.Comp α) a := by
  unfold CostE
  rw [ExceptT.run_throw]
  exact trivial

theorem costE_mono {x : ExceptT ε Rpm.Comp α} {a b : ℕ} (h : CostE x a) (hab : a ≤ b) : CostE x b :=
  cost_mono h hab

theorem costE_someOr {x : Rpm.Comp (Option α)} {a : ℕ} (h : x.QueryCostAtMost Rpm.permutationCallCost a) (e : ε) :
    CostE (someOr x e) a := by
  unfold someOr
  rw [← Nat.add_zero a]
  refine costE_bind (costE_lift h) fun o ↦ ?_
  rcases o with _ | v
  · exact costE_throw _ _
  · exact costE_pure _ _

/-- **Every value of a staged computation has `P`.** -/
def AlwaysOk (x : ExceptT ε Rpm.Comp α) (P : α → Prop) : Prop :=
  Always x.run fun r ↦ ∀ v, r = .ok v → P v

theorem alwaysOk_bind {x : ExceptT ε Rpm.Comp α} {f : α → ExceptT ε Rpm.Comp β} {P : α → Prop} {Q : β → Prop}
    (hx : AlwaysOk x P) (hf : ∀ a, P a → AlwaysOk (f a) Q) : AlwaysOk (x >>= f) Q := by
  unfold AlwaysOk at *
  rw [ExceptT.run_bind]
  refine PcsUse.always_bind hx fun r hr ↦ ?_
  rcases r with e | a
  · exact fun v hv ↦ by cases hv
  · exact hf a (hr a rfl)

theorem alwaysOk_lift (c : Rpm.Comp α) {P : α → Prop} (h : Always c P) :
    AlwaysOk (monadLift c : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysOk
  rw [run_lift]
  exact PcsUse.always_map (h.mono fun a ha v hv ↦ by cases hv; exact ha)

theorem alwaysOk_true (x : ExceptT ε Rpm.Comp α) : AlwaysOk x fun _ ↦ True :=
  (Membership.Soundness.always_true _).mono fun _ _ _ _ ↦ trivial

theorem alwaysOk_pure {v : α} {P : α → Prop} (h : P v) : AlwaysOk (pure v : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysOk
  rw [ExceptT.run_pure]
  exact fun v' hv ↦ by cases hv; exact h

theorem alwaysOk_throw (e : ε) (P : α → Prop) : AlwaysOk (throw e : ExceptT ε Rpm.Comp α) P := by
  unfold AlwaysOk
  rw [ExceptT.run_throw]
  exact fun v hv ↦ by cases hv

/-- **A sequence's calls**, the second part's counted on the values the first can return. -/
theorem costE_bind_always {x : ExceptT ε Rpm.Comp α} {f : α → ExceptT ε Rpm.Comp β} {P : α → Prop} {a b : ℕ}
    (hx : CostE x a) (hP : AlwaysOk x P) (hf : ∀ v, P v → CostE (f v) b) : CostE (x >>= f) (a + b) := by
  unfold CostE
  rw [ExceptT.run_bind]
  refine Membership.Soundness.cost_bind_always hx hP fun r hr ↦ ?_
  rcases r with e | v
  · exact trivial
  · exact hf v (hr v rfl)

end CostE

/-! ## Coins -/

/-- **Coins make no call.** -/
theorem liftCoins_cost {α : Type} : ∀ (c : Rpm.Coins α) (a : ℕ),
    (Rpm.liftCoins c).QueryCostAtMost Rpm.permutationCallCost a
  | .pure _, _ => trivial
  | .query _ k, _ => ⟨Nat.zero_le _, fun r ↦ liftCoins_cost (k r) _⟩

theorem uniformDraw_cost (s : UInt64) (n a : ℕ) :
    (Security.Membership.uniformDraw s n).QueryCostAtMost Rpm.permutationCallCost a :=
  liftCoins_cost _ a

theorem cost_bind0 {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost 0) (hf : ∀ x, (f x).QueryCostAtMost Rpm.permutationCallCost 0) :
    (c >>= f).QueryCostAtMost Rpm.permutationCallCost 0 :=
  cost_bind (a := 0) (b := 0) hc hf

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

theorem absorbAll_eq (st : Bytes) (p xs : List E) : (⟨st, p⟩ : Chain).absorbAll xs = ⟨st, p ++ xs⟩ := by
  unfold Chain.absorbAll
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    show (xs.foldl Chain.absorb ⟨st, p ++ [x]⟩) = _
    rw [ih]
    simp

section Chain

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

theorem initWith_eq (lab : Bytes) :
    Chain.initWith π lab = (fun h ↦ (⟨KeccakHash.digestBytes h, []⟩ : Chain)) <$> KeccakHash.keccak256With π lab := by
  unfold Chain.initWith
  rw [map_eq_bind_pure_comp]
  rfl

theorem sampleWith_eq (chain : Chain) :
    chain.sampleWith π = (fun h ↦ (Membership.Soundness.chalOfDigest h, (⟨KeccakHash.digestBytes h, []⟩ : Chain))) <$>
      KeccakHash.keccak256With π (chain.state ++ Membership.Soundness.pend chain.pending) := by
  unfold Chain.sampleWith
  rw [map_eq_bind_pure_comp]
  rfl

end Chain

/-- A chain fresh from a draw: a 32-byte state, nothing pending. -/
def freshChain (chain : Chain) : Prop := chain.state.length = 32 ∧ chain.pending = []

theorem always_initWith (lab : Bytes) :
    Always (Chain.initWith Rpm.queryPermutation lab) freshChain := by
  rw [initWith_eq]
  exact PcsUse.always_map ((Membership.Soundness.always_true _).mono fun h _ ↦
    ⟨KeccakHash.digestBytes_length h, rfl⟩)

theorem always_sampleWith (chain : Chain) :
    Always (chain.sampleWith Rpm.queryPermutation) fun p ↦ freshChain p.2 := by
  rw [sampleWith_eq]
  exact PcsUse.always_map ((Membership.Soundness.always_true _).mono fun h _ ↦
    ⟨KeccakHash.digestBytes_length h, rfl⟩)

theorem initWith_cost (lab : Bytes) {n : ℕ} (h : lab.length ≤ n) :
    (Chain.initWith Rpm.queryPermutation lab).QueryCostAtMost Rpm.permutationCallCost (LeanPcs.VCalls.blocks n) := by
  rw [initWith_eq]
  exact cost_map _ (keccak_cost_le _ h)

theorem sampleWith_cost {chain : Chain} (hc : freshChain chain) (xs : List E) {n : ℕ} (h : 32 + 32 * xs.length ≤ n) :
    ((chain.absorbAll xs).sampleWith Rpm.queryPermutation).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.VCalls.blocks n) := by
  obtain ⟨st, p⟩ := chain
  obtain ⟨hs, hp⟩ := hc
  dsimp only at hs hp
  subst hp
  rw [absorbAll_eq, sampleWith_eq]
  refine cost_map _ (keccak_cost_le _ ?_)
  simp only [List.nil_append, List.length_append, hs, Membership.Soundness.length_pend]
  exact h

/-- **The reduction of a well-formed statement makes at most `7` calls.** -/
theorem reduceWith_cost (index : LeanPcs.Commitment) {st : Statement} (hwf : st.wellFormed = true) (stream : List E) :
    (reduceWith Rpm.queryPermutation index st stream logRows).QueryCostAtMost Rpm.permutationCallCost 7 := by
  unfold reduceWith
  rcases stream with _ | ⟨w0, _ | ⟨w1, _ | ⟨wOod, _ | ⟨t0, _ | ⟨t1, _ | ⟨tOod, _ | ⟨x, _ | ⟨c, _ | ⟨sum, _ |
    ⟨nU, _ | ⟨nV, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try exact trivial
  dsimp only
  split
  · exact trivial
  · have h0 := cost_mono (initWith_cost (label index st) (n := 176) (Membership.Soundness.length_label index hwf).le)
      (b := 2) (by decide)
    refine Membership.Soundness.cost_bind_always (a := 2) (b := 5) h0 (always_initWith _) fun ch hch ↦ ?_
    have h1 := cost_mono (sampleWith_cost hch [w0, w1, wOod] (n := 128) (by simp)) (b := 1) (by decide)
    refine Membership.Soundness.cost_bind_always (a := 1) (b := 4) h1 (always_sampleWith _) fun p hp ↦ ?_
    have h2 := cost_mono (sampleWith_cost hp [t0, t1, tOod] (n := 128) (by simp)) (b := 1) (by decide)
    refine Membership.Soundness.cost_bind_always (a := 1) (b := 3) h2 (always_sampleWith _) fun q hq ↦ ?_
    have h3 := cost_mono (sampleWith_cost hq [x, c, sum, nU, nV] (n := 192) (by simp)) (b := 2) (by decide)
    refine Membership.Soundness.cost_bind_always (a := 2) (b := 1) h3 (always_sampleWith _) fun r hr ↦ ?_
    have h4 : (r.2.sampleWith Rpm.queryPermutation).QueryCostAtMost Rpm.permutationCallCost 1 :=
      cost_mono (sampleWith_cost hr [] (n := 32) (by simp)) (by decide)
    exact cost_bind (a := 1) (b := 0) h4 fun _ ↦ cost_pure _ 0

/-- **The verifier's reduction makes at most `7` calls.** -/
theorem verifyWith_cost (index : LeanPcs.Commitment) (st : Statement) (stream : List E) :
    (verifyWith Rpm.queryPermutation index st stream logRows).QueryCostAtMost Rpm.permutationCallCost 7 := by
  unfold verifyWith
  by_cases hwf : st.wellFormed = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine cost_bind (a := 7) (b := 0) (reduceWith_cost index hwf stream) fun o ↦ ?_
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

/-- **The frame check of a frame of at most sixteen claims of at most `858` bytes makes at most `2^20` calls.** -/
theorem checkTWith_cost (index : LeanPcs.Commitment) (att : Security.Frame.Attempt)
    (hk : (att.openings.map Prod.fst).length ≤ 16) (hl : ∀ c ∈ att.openings.map Prod.fst, c.length ≤ 858) :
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
          · refine cost_mono (Membership.Soundness.cost_mapM _ _ fun o _ ↦ PcsUse.verifyBytesWith_cost _ _ _) ?_
            have h16 : att.openings.length ≤ 16 := by simpa using hk
            calc att.openings.length * LeanPcs.verifierCallBound
                ≤ 16 * LeanPcs.verifierCallBound := Nat.mul_le_mul_right _ h16
              _ ≤ 2 ^ 19 := by unfold LeanPcs.verifierCallBound; norm_num
          · rw [← Nat.add_zero (2 ^ 8)]
            exact cost_bind (Membership.Soundness.pcsStatement_cost _ hk hl) fun _ ↦ cost_pure _ 0
        · exact trivial
  · exact trivial

/-- **A proof of three claims of at most `858` bytes.** -/
def ProofShape (proof : Proof) : Prop :=
  (proof.openings.map Prod.fst).length = 3 ∧ ∀ c ∈ proof.openings.map Prod.fst, c.length ≤ 858

/-- **The frame of such a proof, checked, makes at most `2^8 + 2^20` calls.** -/
theorem frameS_cost (index : LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) {proof : Proof}
    (h : ProofShape proof) : CostE (frameS index choice proof) (2 ^ 8 + 2 ^ 20) := by
  unfold frameS
  refine costE_bind_always (P := fun att ↦ att.openings = proof.openings) (costE_lift ?_) (alwaysOk_lift _ ?_)
    fun att hatt ↦ ?_
  · unfold Security.Membership.honestFrame
    rw [← Nat.add_zero (2 ^ 8)]
    exact cost_bind (Membership.Soundness.pcsStatement_cost _ (by rw [h.1]; omega) h.2) fun _ ↦ cost_pure _ 0
  · unfold Security.Membership.honestFrame
    exact PcsUse.always_bind (Membership.Soundness.always_true _) fun _ _ ↦ rfl
  · rw [← Nat.add_zero (2 ^ 20)]
    refine costE_bind (costE_lift (checkTWith_cost _ _ ?_ ?_)) fun _ ↦ costE_pure _ 0
    · rw [hatt, h.1]; omega
    · rw [hatt]; exact h.2

/-! ## The stages' calls -/

variable {ε : Type} (err : Fail → ε)

theorem commitS_cost (shape : LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) (f : Fail) :
    CostE (commitS Rpm.queryPermutation err shape w f) (commitCost shape) :=
  costE_someOr (PcsUse.commit_cost' shape w) _

theorem proveS_cost {shape : LeanPcs.Shape} (hv : shape.Valid) (c : LeanPcs.Prover.Committed shape)
    (z : Vector E shape.n) (f : Fail) :
    CostE (proveS Rpm.queryPermutation err c z f) (openCost LeanVM.Prover.grindTries shape) :=
  costE_someOr (PcsUse.prove_cost' hv c z) _

theorem stageA_cost (index : Index) {st : Statement} (hwf : st.wellFormed = true) (cells : Array K)
    (icom : LeanPcs.Commitment) (padding : List K) (wcom : LeanPcs.Commitment) :
    CostE (stageA Rpm.queryPermutation Security.Membership.uniformDraw err index st cells icom padding wcom) 3 := by
  unfold stageA
  refine costE_bind_always (a := 2) (b := 1) (costE_lift (cost_mono (initWith_cost (label icom st) (n := 176)
    (Membership.Soundness.length_label icom hwf).le) (by decide))) (alwaysOk_lift _ (always_initWith _))
    fun ch hch ↦ ?_
  rw [← Nat.add_zero 1]
  refine costE_bind (costE_lift (cost_mono (sampleWith_cost hch _ (n := 128) (by simp [sentOf])) (by decide)))
    fun p ↦ ?_
  rcases tdAt index st cells padding p.1 with _ | data
  · exact costE_throw _ _
  · rw [← Nat.add_zero 0]
    exact costE_bind (costE_lift (drawsT_cost _)) fun _ ↦ costE_pure _ 0

theorem alwaysOk_stageA (index : Index) (st : Statement) (cells : Array K) (icom : LeanPcs.Commitment)
    (padding : List K) (wcom : LeanPcs.Commitment) :
    AlwaysOk (stageA Rpm.queryPermutation Security.Membership.uniformDraw err index st cells icom padding wcom)
      fun a ↦ freshChain a.1 := by
  unfold stageA
  refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_lift _ (always_sampleWith _))
    fun p hp ↦ ?_
  split
  · exact alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_pure hp
  · exact alwaysOk_throw _ _

theorem stageS_cost (index : Index) (hl : index.circuit.logRows = logRows) (st : Statement) (cells : Array K)
    (padding : List K) (icom wcom : LeanPcs.Commitment) {chain : Chain} (hc : freshChain chain)
    (tcom : LeanPcs.Commitment) :
    CostE (stageS Rpm.queryPermutation err index st cells padding icom wcom chain tcom) 8 := by
  unfold stageS
  refine costE_bind (a := 1) (b := 7) (costE_lift (cost_mono (sampleWith_cost hc _ (n := 128) (by simp [sentOf]))
    (by decide))) fun q ↦ ?_
  rw [← Nat.add_zero 7]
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

theorem always_verifyWith (index : LeanPcs.Commitment) (st : Statement) (stream : List E) :
    Always (verifyWith Rpm.queryPermutation index st stream logRows) fun o ↦ ∀ r, o = some r → ClaimLengths r.2 := by
  unfold verifyWith
  split
  · exact fun r hr ↦ by cases hr
  · refine PcsUse.always_bind (P := fun o ↦ ∀ red, o = some red → ClaimLengths red.claims) ?_ fun o ho ↦ ?_
    · unfold reduceWith
      rcases stream with _ | ⟨w0, _ | ⟨w1, _ | ⟨wOod, _ | ⟨t0, _ | ⟨t1, _ | ⟨tOod, _ | ⟨x, _ | ⟨c, _ | ⟨sum, _ |
        ⟨nU, _ | ⟨nV, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try exact fun r hr ↦ by cases hr
      dsimp only
      split
      · exact fun r hr ↦ by cases hr
      · refine PcsUse.always_bind (Membership.Soundness.always_true _) fun _ _ ↦ ?_
        refine PcsUse.always_bind (Membership.Soundness.always_true _) fun _ _ ↦ ?_
        refine PcsUse.always_bind (Membership.Soundness.always_true _) fun _ _ ↦ ?_
        refine PcsUse.always_bind (Membership.Soundness.always_true _) fun _ _ ↦ ?_
        refine PcsUse.always_bind (Membership.Soundness.always_true _) fun _ _ ↦ ?_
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
    (padding : List K) (icom wcom : LeanPcs.Commitment) (chain : Chain) (tcom : LeanPcs.Commitment) :
    AlwaysOk (stageS Rpm.queryPermutation err index st cells padding icom wcom chain tcom)
      fun v ↦ ClaimLengths v.2.2 := by
  unfold stageS
  rw [hl]
  refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦
    alwaysOk_bind (alwaysOk_lift _ (always_verifyWith _ _ _)) fun o ho ↦ ?_
  split
  · exact alwaysOk_pure (ho _ rfl)
  · exact alwaysOk_throw _ _

theorem claimBytes_length (cl : Claim) (on : LeanPcs.Commitment) :
    (cl.bytes on).length = 90 + 24 * cl.point.length := by
  unfold Claim.bytes
  rw [Membership.Soundness.length_claimBytes]

/-- **The honest proof's three claims.** -/
theorem proofShape_proofAt (icom wcom tcom : LeanPcs.Commitment) (rev : List E) (cm : Commitments) {cl : Claims}
    (h : ClaimLengths cl) (ow oi ot : Bytes) : ProofShape (proofAt icom wcom tcom rev cm cl ow oi ot) := by
  have hmap : ((cl.pcsClaims icom cm).zip [ow, oi, ot]).map Prod.fst = cl.pcsClaims icom cm := by
    simp [Claims.pcsClaims]
  refine ⟨by rw [hmap]; rfl, fun c hc ↦ ?_⟩
  rw [hmap] at hc
  simp only [Claims.pcsClaims, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨h1, h2, h3⟩ := h
  rcases hc with rfl | rfl | rfl <;> rw [claimBytes_length] <;> omega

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
