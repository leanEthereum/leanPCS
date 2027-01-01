-- New here: the masked prover's flag `sn` is rare, in the random-oracle model.
module

public import Membership.Zk.Compose.Real.Flags
public import Membership.Zk.Compose.Real.ChalAfter
public import Membership.Zk.Compose.Real.FlagGame

/-!
# The flag `sn` in the random-oracle model

`maskedFl` raises `sn` at `s ∈ sNear`; the flag is decided by the run up to `s`, the openings leaving it down
(`maskedFl_eq`, `flOpen_proj`). In the game (`flL`, the transfer's flagged game `embedZ_flGameZ`), it is at most an
event of a leanPCS environment's run: **`flag_sn_le`**, `s ∈ sNear` drawn after `T`'s commitment, `romChal_le` after
the `T`-cut first phase (`preSn`).
-/

open LeanPCS

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.LeanPcs.Prover LeanPcs.Prover Spec.Membership
open LeanPCS.Spec.Prover (grindTries)
open Membership.Zk.W (wZkLayout wHides)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

/-! ## `maskedFl` in parts -/

section Parts

variable {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
  (lift : ∀ {α : Type}, Rpm.Comp α → m α) (index : Index)

/-- `maskedFl` after the verifier's claims: the openings' flags. -/
noncomputable def flOpen (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩))
    (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (tC : Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) :
    Option (Commitments × Claims) → m KFlags
  | none => pure KFlags.none
  | some (cm, claims) => do
    let wO ← zkProveStopH wZkLayout H π wC (wPointOf claims.witness.point) grindTries
    let _ ← indexOpenG H π index idx (some (cm, claims))
    let tO ← zkProveStopH tZkLayout H π tC (tPointOf claims.copy.point) grindTries
    pure ⟨false, wHides (wPointOf claims.witness.point) && wO.isNone,
      wHides (tPointOf claims.copy.point) && tO.isNone⟩

/-- `maskedFl` after `T`'s commitment. -/
noncomputable def flAfterT (statement : Statement) (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩))
    (cols : Columns) (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) :
    Option (Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) → m KFlags
  | none => pure KFlags.none
  | some tC => do
    let (s, _) ← (ch.absorb (Spec.LeanPcs.digestBytes tC.commitment.root)).sampleWith π
    let revealed := revealedAt index cols.uC cols.vC s
    let r ← verifyWith π (indexComOfG index idx) statement (streamOf wC.commitment tC.commitment revealed)
      index.circuit.logRows
    (fun f ↦ { f with sn := decide (s ∈ sNear) || f.sn }) <$> flOpen H π index idx wC tC r

/-- `maskedFl` after `W`'s commitment. -/
noncomputable def flAfterW (statement : Statement) (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩))
    (cols : Columns) : Option (Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) → m KFlags
  | none => pure KFlags.none
  | some wC => do
    let (alpha, ch) ← alphaWith π statement (indexComOfG index idx) wC.commitment
    let data := tDataAtG index statement cols alpha
    let tMasks ← lift (Rpm.liftCoins (uniformTable (tDataVars + 2)))
    let tres ← maskedCommitH tZkLayout H (n := tDataVars) Spec.Frame.logInvRate (tWordsOf data) tMasks
    flAfterT H π index statement idx cols wC ch tres

/-- **`maskedFl` in parts.** -/
theorem maskedFl_eq (statement : Statement) (cells : Array K) :
    maskedFl H π lift index statement cells = (do
      let (idx, cols) ← prefixG H lift index cells
      let wMasks ← lift (Rpm.liftCoins (uniformTable (wDataVars + 2)))
      let wres ← maskedCommitH wZkLayout H (n := wDataVars) Spec.Frame.logInvRate (wDataOf cols) wMasks
      flAfterW H π lift index statement idx cols wres) := by
  unfold maskedFl tailFl
  refine bind_congr fun p ↦ ?_
  obtain ⟨idx, cols⟩ := p
  refine bind_congr fun wm ↦ bind_congr fun wres ↦ ?_
  rcases wres with _ | wC
  · rfl
  simp only [flAfterW]
  refine bind_congr fun ac ↦ bind_congr fun tm ↦ bind_congr fun tres ↦ ?_
  rcases tres with _ | tC
  · rfl
  rfl

variable [LawfulMonad m]

/-- The openings raise no flag but `ws`, `ts`. -/
theorem flOpen_proj (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩))
    (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (tC : Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩)
    (r : Option (Commitments × Claims)) :
    (fun f : KFlags ↦ f.sn) <$> flOpen H π index idx wC tC r =
      (fun _ ↦ false) <$> flOpen H π index idx wC tC r := by
  rcases r with _ | ⟨cm, claims⟩
  · simp [flOpen, KFlags.none]
  · simp only [flOpen, map_bind, map_pure]

end Parts

/-! ## In the game -/

open LeanPcs.Zk (LSpec RomCache RomSim lazyImpl plainBase runRom runS runS_bind runS_pure runS_map)

/-- **The flagged game in the game's oracles**: the first phase, then on its pair the flagged run and the flag `i`
(`embedZ` of the transfer's form). -/
noncomputable def flL {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) (i : KFlags → Bool) :
    OracleComp LSpec Bool :=
  lazyOps.lift pre >>= fun c ↦ match sel c with
    | none => pure false
    | some (st, w) => i <$> maskedFl lazyOps.hash lazyOps.perm lazyOps.lift (deployedIndex ()) st
        (cells (deployedIndex ()).circuit w)

/-- **A bit decided by the first step**: an event of the bit after a step and a continuation that keeps it. -/
theorem pr_runS_const {α : Type} (A : OracleComp LSpec α) (X : α → OracleComp LSpec KFlags) (g : α → Bool)
    (σ : RomSim) (c : RomCache) :
    Pr{let z ← runS (A >>= fun r ↦ (fun _ ↦ g r) <$> X r) σ c}[z.1.1 = true] =
      Pr{let z ← runS A σ c}[g z.1.1 = true] := by
  rw [runS_bind]
  refine pr_bind_eq_of_support _ _ _ _ fun z b hb ↦ ?_
  rw [runS_map, support_map] at hb
  obtain ⟨y, -, rfl⟩ := hb
  exact Iff.rfl

/-- A layout's honest commitment as an environment's, in the game. -/
theorem embedE_maskedCommitH_any {L : ZkLayout} {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n))
    (masks : Vector K (2 ^ (n + 2))) :
    embedE (maskedCommitH L envOps.hash (n := n) logInvRate data masks) =
      maskedCommitH L lazyOps.hash (n := n) logInvRate data masks := by
  rw [maskedCommitH_natural (L := L) (fun {_} x ↦ embedE x) (fun a ↦ embedE_pure' a)
    (fun x f ↦ embedE_bind' x f), embedE_envOps_hash]

/-- `W`'s honest commitment at its shape (`commitCost_26`). -/
def wCommitCallsD : Nat := 5 * 2 ^ 21

/-- The calls of the `T`-cut environment's first phase: the phase's, the prefix, `W`'s commitment and `α`. -/
def tCutCalls (N : Nat) : Nat := N + indexCommitCalls + wCommitCallsD + (labelBlocks + 1)

/-! ## `sn` -/

/-- **The `T`-cut first phase for `s`**: the first phase; on its pair, the prefix, `W`'s masks and honest commitment,
`α`, and `T`'s data with the chain's state after `α`; zero data and a zero state where there is no pair or `W`'s
commitment is not made. -/
noncomputable def preSn {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    OracleComp ESpec (Vector K (tZkLayout.dataLen tDataVars) × Spec.Bytes) := do
  let c ← liftE pre
  match sel c with
  | none => pure (tWordsOf none, List.replicate 40 0)
  | some (st, w) => do
    let (idx, cols) ← prefixE w
    let wMasks ← liftE (Rpm.liftCoins (uniformTable (wDataVars + 2)))
    match ← maskedCommitH wZkLayout envOps.hash (n := wDataVars) Spec.Frame.logInvRate (wDataOf cols)
        wMasks with
    | none => pure (tWordsOf none, List.replicate 40 0)
    | some wC => do
      let (alpha, ch) ← alphaE st (indexComOf idx) wC.commitment
      pure (tWordsOf (tDataAt st cols alpha), ch.state)

/-- After the claims, the flag `sn` is `s`'s. -/
theorem sn_open (d : Bool) (idx : Option (Prover.Committed ⟨(deployedIndex ()).vars, Spec.Frame.logInvRate⟩))
    (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (tC : Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩)
    (r : Option (Commitments × Claims)) :
    (fun f : KFlags ↦ d || f.sn) <$> flOpen lazyOps.hash lazyOps.perm (deployedIndex ()) idx wC tC r =
      (fun _ ↦ d) <$> flOpen lazyOps.hash lazyOps.perm (deployedIndex ()) idx wC tC r := by
  have h := congrArg (fun x ↦ (fun p : Bool ↦ d || p) <$> x)
    (flOpen_proj lazyOps.hash lazyOps.perm (deployedIndex ()) idx wC tC r)
  simp only [Functor.map_map, Bool.or_false] at h ⊢
  exact h

/-- **The flag `sn` is at most `s ∈ sNear` after the `T`-cut first phase's commitment.** -/
theorem flL_sn_le_chal {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (flL pre sel KFlags.sn))}[b = true] ≤
      Pr{let b ← romWorldE (chalEnv Spec.Frame.logInvRate (preSn pre sel) fun s ↦ decide (s ∈ sNear))}[
        b = true] := by
  unfold romWorldE
  rw [pr_runRom, pr_runRom]
  unfold flL realGameE chalEnv preSn
  simp only [lazyOps_env, embedE_bind', embedE_liftE', bind_assoc]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun z _ ↦ ?_
  rcases sel z.1.1 with _ | ⟨st, w⟩
  · simp [runS_pure]
  dsimp only
  simp only [embedE_bind', bind_assoc, embedE_prefixE, prefixWith_eq_G, embedE_liftE',
    embedE_maskedCommitH_any, maskedFl_eq, map_bind]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun y _ ↦ ?_
  obtain ⟨⟨⟨idx, cols⟩, σ'⟩, c'⟩ := y
  dsimp only
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ym _ ↦ ?_
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun v _ ↦ ?_
  obtain ⟨⟨wres, σ''⟩, c''⟩ := v
  dsimp only
  rcases wres with _ | wC
  · simp [flAfterW, runS_pure, KFlags.none]
  have hv : tZkLayout.Valid tDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩
  simp only [flAfterW, map_bind, embedE_bind', embedE_pure', bind_assoc, pure_bind, hv, ite_true]
  rw [← indexComOf_eq_G, ← embedE_alphaE, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ya hya ↦ ?_
  have hch := (alphaRun_chain hya).1
  obtain ⟨⟨⟨alpha, ⟨st0, pend⟩⟩, σ3⟩, c3⟩ := ya
  simp only [Chain.mk.injEq, true_and] at hch
  subst hch
  dsimp only
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yt _ ↦ ?_
  rw [tDataAt_eq_G, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun v _ ↦ ?_
  obtain ⟨⟨tres, σ4⟩, c4⟩ := v
  dsimp only
  rcases tres with _ | tC
  · simp [flAfterT, runS_pure, KFlags.none]
  simp only [flAfterT, map_bind, Functor.map_map, embedE_sampleWith_lazy]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun sc _ ↦ ?_
  simp only [sn_open]
  by_cases hd : sc.1.1.1 ∈ sNear
  · refine (prEvent_le_one _).trans (le_of_eq (prEvent_eq_one_of_forall_mem_support _ _ fun b hb ↦ ?_).symm)
    have hb' := mem_support_runS_fst hb
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb'
    obtain ⟨_, -, hb'⟩ := hb'
    rw [hb']
    simp [hd]
  · refine le_of_eq_of_le (b := 0) (prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hq ↦ ?_) (by positivity)
    have hb' := mem_support_runS_fst hb
    simp only [mem_support_bind_iff, support_map, Set.mem_image] at hb'
    obtain ⟨_, -, _, -, hb'⟩ := hb'
    rw [← hb'] at hq
    simp [hd] at hq

/-- **The `T`-cut first phase's calls**, for statements of at most `claimLen` bytes. -/
theorem preSn_cost {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ claimLen) :
    Common.QueryCostAtMost (preSn pre sel) envCost (tCutCalls N) := by
  unfold preSn tCutCalls
  refine LeanPcs.Zk.Calls.cost_bind (a := N) (b := indexCommitCalls + wCommitCallsD + (labelBlocks + 1))
    (liftE_cost _ _ hN) (fun c ↦ ?_) (by omega)
  rcases h : sel c with _ | ⟨st, w⟩
  · exact Common.isWeightBound_pure _ _ _
  refine (prefixE_bind_cost w _ (wCommitCallsD + (labelBlocks + 1)) fun x ↦ ?_).mono (by omega)
  obtain ⟨idx, cols⟩ := x
  refine liftE_liftCoins_bind_cost _ _ _ fun masks _ ↦ ?_
  refine LeanPcs.Zk.Calls.cost_bind (a := wCommitCallsD) (b := labelBlocks + 1)
    ((LeanPcs.Zk.Masked.Calls.zkCommitH_cost' (L := wZkLayout) hashCost_envOps _ _ masks).mono
      LeanPcs.Zk.Masked.Calls.commitCost_26) (fun r ↦ ?_) le_rfl
  rcases r with _ | wC
  · exact Common.isWeightBound_pure _ _ _
  refine LeanPcs.Zk.Calls.cost_bind (a := labelBlocks + 1) (b := 0)
    ((alphaE_cost _ _ _).mono (Nat.add_le_add_right (blocks_label_le_one (hsel c st w h) _) 1))
    (fun _ ↦ Common.isWeightBound_pure _ _ _) (by omega)

/-- The `T`-cut first phase's chain state is `40` bytes. -/
theorem preSn_state {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    ∀ o ∈ support (preSn pre sel), o.2.length = 40 := by
  intro o ho
  unfold preSn at ho
  simp only [mem_support_bind_iff] at ho
  obtain ⟨c, -, ho⟩ := ho
  rcases h : sel c with _ | ⟨st, w⟩
  · simp only [h, support_pure, Set.mem_singleton_iff] at ho
    rw [ho]
    simp
  simp only [h, mem_support_bind_iff] at ho
  obtain ⟨⟨idx, cols⟩, -, wm, -, r, -, ho⟩ := ho
  rcases r with _ | wC
  · simp only [support_pure, Set.mem_singleton_iff] at ho
    rw [ho]
    simp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
  obtain ⟨ac, hac, rfl⟩ := ho
  exact (mem_support_alphaE hac).1

/-- **The environment of `s` after the `T`-cut first phase** makes its first phase's calls and the challenge's. -/
theorem chalEnvSn_calls {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ claimLen) (Bad : E → Bool) :
    (chalEnv Spec.Frame.logInvRate (preSn pre sel) Bad).CallsAtMost (tCutCalls N + 2) := by
  intro commitment proof
  unfold chalEnv
  simp only [bind_assoc, pure_bind]
  refine LeanPcs.Zk.Calls.cost_bind_of_support (preSn_cost hN hsel) fun o ho ↦ ?_
  obtain ⟨data, st⟩ := o
  have h40 : st.length = 40 := preSn_state pre sel _ ho
  dsimp only
  refine (LeanPcs.Zk.Calls.cost_bind_of_support (b := 0)
    (sampleWithG_cost hashCost_envOps h40 rfl (by rw [sent_length]; omega)) fun _ _ ↦ ?_).mono (by omega)
  exact Common.isWeightBound_pure _ _ _

/-- A uniform answer's challenge is in `sNear` with probability at most `2^67 / 2^192`. -/
theorem prEvent_shakeCoord_sNear_le :
    Pr{let y ← $ᵗ Common.KState320}[decide (shakeCoord (state320Equiv.symm y) ∈ sNear) = true] ≤
      ((2 ^ 67 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) := by
  refine (prEvent_mono _ _ _ fun y hy ↦ of_decide_eq_true hy).trans ((prEvent_shakeCoord_mem_le sNear).trans ?_)
  gcongr
  exact_mod_cast card_sNear_le

/-- **The flag `sn` is rare**: `s ∈ sNear` after `T`'s commitment, within `commitBoundF` at the `T`-cut first
phase's calls, a capacity collision, `2^67 / 2^192`, and the Merkle-lazy step's error. -/
theorem flL_sn_le {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ claimLen) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (flL pre sel KFlags.sn))}[b = true] ≤
      commitBoundF (tDataVars - 4 + Spec.Frame.logInvRate) (tCutCalls N) +
        (((tCutCalls N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((2 ^ 67 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192)) +
          ENNReal.ofReal (lazyError tZkLayout (tCutCalls N + 2)) :=
  (flL_sn_le_chal pre sel).trans (romChal_le (L := tZkLayout) ⟨rfl, rfl⟩ (preSn_cost hN hsel) (preSn_state pre sel)
    _ prEvent_shakeCoord_sNear_le (chalEnvSn_calls hN hsel _))

/-! ## The transfer's flagged game -/

/-- **The transfer's flagged game, in the game, is `flL`.** -/
theorem embedZ_flGameZ {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) (i : KFlags → Bool) :
    LeanPcs.Zk.embedZ (flGameZ pre sel i) = flL pre sel i := by
  unfold flGameZ flL maskedFlZ
  rw [LeanPcs.Zk.embedZ_bind, ← lazyOps_lift]
  refine bind_congr fun c ↦ ?_
  rcases sel c with _ | ⟨st, w⟩
  · exact LeanPcs.Zk.embedZ_pure _
  · dsimp only
    rw [natural_map (fun x ↦ LeanPcs.Zk.embedZ x) LeanPcs.Zk.embedZ_pure LeanPcs.Zk.embedZ_bind,
      maskedFl_natural (fun x ↦ LeanPcs.Zk.embedZ x) LeanPcs.Zk.embedZ_pure LeanPcs.Zk.embedZ_bind, lazyOps_hash,
      lazyOps_perm]
    congr 2
    funext α c
    exact (lazyOps_lift c).symm

/-- **`sn` in the transfer's flagged game**, for statements of at most `claimLen` bytes. -/
theorem flag_sn_le {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ claimLen) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (LeanPcs.Zk.embedZ (flGameZ pre sel KFlags.sn)))}[b = true] ≤
      commitBoundF (tDataVars - 4 + Spec.Frame.logInvRate) (tCutCalls N) +
        (((tCutCalls N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((2 ^ 67 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192)) +
          ENNReal.ofReal (lazyError tZkLayout (tCutCalls N + 2)) := by
  rw [embedZ_flGameZ]
  exact flL_sn_le hN hsel

end Membership.Zk.Compose

end
