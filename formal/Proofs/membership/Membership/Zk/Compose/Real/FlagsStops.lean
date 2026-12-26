-- New here: the flags `ws`, `ts` (a stopped opening at a point that hides the data) are rare, in the random-oracle
-- model: environments that count the refusals of `W`'s and `T`'s openings.
module

public import Membership.Zk.Compose.Real.Stops
public import Membership.Zk.Compose.Real.Flags
public import Membership.Zk.Compose.Real.Cost
public import Membership.Zk.Compose.End.Cost
public import Membership.Zk.Compose.EndClose.FreshSRun
public import Membership.Zk.Compose.Real.FlagsW1T1Sn

/-!
# The flags `ws` and `ts` in the random-oracle model

The masked prover raises `ws` (`ts`) when `W`'s (`T`'s) stopped opening gives none at a point that hides the data.
Cut around that opening, the masked prover is an environment of leanPCS's one-opening game whose choices count the
refusals (`CountsRefusals`): its point is the opening's, and it decides `false` exactly at a refusal at a point that
hides the data (`countPoint`). `romFalse_le` (`romFalse_le_t`) bounds such a `false`.

* `envWs pre sel`: the first phase and the statement (`sel`), the index committed and the padding drawn, `W`'s data;
  from `W`'s commitment, `α`, `T`'s honest commitment, `s` and the claims (`cpW`), `W`'s point.
* `envTs pre sel`: as `envWs`, then `W`'s masks, its honest commitment, `α`, `T`'s data; from `T`'s commitment, `s`
  and the claims, `W`'s stopped opening and the index's opening (`cpT`), `T`'s point.
* Each counts the refusals (`envWs_counts`, `envTs_counts`), makes at most `N + 2^33` calls for a first phase of `N`
  (`envWs_callsAtMost`, `envTs_callsAtMost`), and says `false` rarely (`envWs_false_le`, `envTs_false_le`).
* The flag is at most that `false`: the flagged run and the environment's game agree up to the opening, where `ws`
  (`ts`) is the counting decision's `false` (`flL_ws_le`, `flL_ts_le`); in the transfer's flagged game,
  **`flag_ws_le`**, **`flag_ts_le`**.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (LSpec ZSpec RomCache RomSim plainBase runS runS_bind runS_pure runS_map runRom lazyImpl callH callPi
  liftZ embedZ embedZ_pure embedZ_bind
  length_of_mem_support_draws)
open LeanPcs.Zk.Calls (blocks cost_bind cost_pure)
open Spec.Prover (grindTries)
open Spec.Keccak (KeccakState)
open Membership.Zk.W (wZkLayout wHides)
open Membership.Zk.T (tZkLayout)

-- The deployed index is a large computation: never unfold it.
attribute [local irreducible] deployedIndex

/-! ## A choice that counts the refusals -/

/-- **A point and the decision that counts the refusals**: none decides `true` whatever the opening; a point `p`
decides `false` exactly at no opening, `p` hiding the data. -/
def countPoint (L : ZkLayout) {n : Nat} :
    Option (Vector E n) → Vector E n × (Option Spec.Verifier.Compile.Proof → OracleComp ESpec Bool)
  | none => (default, fun _ ↦ pure true)
  | some p => (p, fun proof ↦ pure (!(L.hides p && proof.isNone)))

theorem countPoint_decides (L : ZkLayout) {n : Nat} (o : Option (Vector E n)) :
    RefusalDecides L (countPoint L o).1 (countPoint L o).2 := by
  rcases o with _ | p
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **A choice of no statement**: admitted, deciding `true` whatever the opening. -/
def constChoice (L : ZkLayout) (n logInvRate : Nat) : EnvChoice L :=
  ⟨n, logInvRate, default, fun _ ↦ pure (default, fun _ ↦ pure true)⟩

/-! ## The points, in any monad -/

section With

variable {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
  (lift : ∀ {α : Type}, Rpm.Comp α → m α)

/-- **`W`'s point from `W`'s commitment**: `α`, `T`'s data, its masks and its honest commitment, `s` and the claims;
none if `T` is refused at every attempt or the verifier gives no claims. -/
noncomputable def cpW (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wCom : Commitment) :
    m (Option (Vector E wDataVars)) := do
  let (alpha, ch) ← alphaWith π statement (indexComOf index) wCom
  let data := tDataAt statement cols alpha
  let tMasks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2))))
  match ← maskedCommitH tZkLayout H π (n := tDataVars) Spec.Frame.logInvRate (tWordsOf data) tMasks with
  | none => pure none
  | some tC => do
    let (_, r) ← claimsWith π statement (indexComOf index) wCom tC.commitment ch cols
    pure (r.map fun rc ↦ wPointOf rc.2.witness.point)

/-- **`T`'s point from `T`'s commitment**: `s` and the claims, `W`'s stopped opening and the index's opening; none if
the verifier gives no claims. -/
noncomputable def cpT (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) (tCom : Commitment) :
    m (Option (Vector E tDataVars)) := do
  let (_, r) ← claimsWith π statement (indexComOf index) wC.commitment tCom ch cols
  match r with
  | none => pure none
  | some (cm, claims) => do
    let _ ← zkProveStopH wZkLayout H π wC (wPointOf claims.witness.point) grindTries
    let _ ← indexOpenWith H π index (some (cm, claims))
    pure (some (tPointOf claims.copy.point))

end With

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState) (lift : ∀ {α : Type}, Rpm.Comp α → m α)

include hpure hbind

/-- A monad morphism commutes with `cpW`. -/
theorem cpW_natural (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wCom : Commitment) :
    φ (cpW H π lift statement index cols wCom) =
      cpW (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) (fun c ↦ φ (lift c)) statement index cols wCom := by
  unfold cpW
  simp only [hbind, alphaWith_natural φ hpure hbind]
  refine bind_congr fun a ↦ bind_congr fun tm ↦ ?_
  rw [maskedCommitH_natural (L := tZkLayout) φ hpure hbind H π]
  refine bind_congr fun c ↦ ?_
  rcases c with _ | tC
  · exact hpure _
  · simp only [hbind, hpure, claimsWith_natural φ hpure hbind]

/-- A monad morphism commutes with `cpT`. -/
theorem cpT_natural (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) (tCom : Commitment) :
    φ (cpT H π statement index cols wC ch tCom) =
      cpT (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) statement index cols wC ch tCom := by
  unfold cpT
  simp only [hbind, claimsWith_natural φ hpure hbind]
  refine bind_congr fun y ↦ ?_
  rcases y with ⟨_, _ | ⟨cm, cl⟩⟩
  · exact hpure _
  · simp only [hbind, hpure, zkProveStopH_natural (L := wZkLayout) φ hpure hbind H π,
      indexOpenWith_natural φ hpure hbind]

end Natural

/-- **An environment's `cpW` is a computation of the transfer's oracles** in the game. -/
theorem embedE_cpW (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wCom : Commitment) :
    embedE (cpW envOps.hash envOps.perm (fun c ↦ liftE c) statement index cols wCom) =
      embedZ (cpW callH callPi (fun c ↦ liftZ c) statement index cols wCom) := by
  rw [cpW_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_hash, embedE_envOps_perm,
    cpW_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind, lazyOps_hash, lazyOps_perm]
  congr 1
  funext α c
  rw [embedE_liftE', lazyOps_lift]

/-- **An environment's `cpT` is a computation of the transfer's oracles** in the game. -/
theorem embedE_cpT (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) (tCom : Commitment) :
    embedE (cpT envOps.hash envOps.perm statement index cols wC ch tCom) =
      embedZ (cpT callH callPi statement index cols wC ch tCom) := by
  rw [cpT_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_hash, embedE_envOps_perm,
    cpT_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind, lazyOps_hash, lazyOps_perm]

/-- **A choice whose point is `countPoint` of a computation of the transfer's oracles counts the refusals.** -/
theorem counts_of_isZ {L : ZkLayout} {n logInvRate : Nat} (hv : L.Valid n logInvRate) (data : Vector K (L.dataLen n))
    (X : Commitment → OracleComp ESpec (Option (Vector E n)))
    (hX : ∀ com, ∃ Z : OracleComp ZSpec (Option (Vector E n)), embedE (X com) = embedZ Z) :
    CountsRefusals (⟨n, logInvRate, data, fun com ↦ countPoint L <$> X com⟩ : EnvChoice L) := by
  refine ⟨hv, fun com σ c y hy ↦ ?_⟩
  simp only [lazyOps_env, embedE_map] at hy
  obtain ⟨z, hz, rfl⟩ := mem_support_runS_map hy
  obtain ⟨Z, hZ⟩ := hX com
  rw [hZ] at hz
  exact ⟨countPoint_decides L _, runS_cache_le ⟨Z, rfl⟩ σ c z hz⟩

/-- **The choice of no statement counts the refusals.** -/
theorem constChoice_counts {L : ZkLayout} {n logInvRate : Nat} (hv : L.Valid n logInvRate) :
    CountsRefusals (constChoice L n logInvRate) := by
  refine ⟨hv, fun com σ c y hy ↦ ?_⟩
  simp only [constChoice, lazyOps_env, embedE_pure'] at hy
  rw [LeanPcs.Zk.runS_pure, support_pure] at hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact ⟨Or.inr rfl, le_rfl⟩

/-! ## The environments -/

section Envs

variable {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness))

/-- **`W`'s environment that counts its refusals**: the first phase and the statement; the index committed and the
padding drawn, `W`'s data; from `W`'s commitment, `W`'s point (`cpW`). No statement: `constChoice`. -/
noncomputable def envWs : Environment wZkLayout := do
  let c ← liftE pre
  match sel c with
  | none => pure (constChoice wZkLayout wDataVars Spec.Frame.logInvRate)
  | some (statement, witness) => do
    let (index, cols) ← prefixE witness
    pure ⟨wDataVars, Spec.Frame.logInvRate, wDataOf cols, fun wCom ↦
      countPoint wZkLayout <$> cpW envOps.hash envOps.perm (fun c ↦ liftE c) statement index cols wCom⟩

/-- **`T`'s environment that counts its refusals**: as `envWs`, then `W`'s masks, its honest commitment (refused at
every attempt: `constChoice`), `α`, `T`'s data; from `T`'s commitment, `T`'s point (`cpT`). -/
noncomputable def envTs : Environment tZkLayout := do
  let c ← liftE pre
  match sel c with
  | none => pure (constChoice tZkLayout tDataVars Spec.Frame.logInvRate)
  | some (statement, witness) => do
    let (index, cols) ← prefixE witness
    let wMasks ← liftE (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
    match ← maskedCommitH wZkLayout envOps.hash envOps.perm (n := wDataVars) Spec.Frame.logInvRate (wDataOf cols)
        wMasks with
    | none => pure (constChoice tZkLayout tDataVars Spec.Frame.logInvRate)
    | some wC => do
      let (alpha, ch) ← alphaE statement (indexComOf index) wC.commitment
      pure ⟨tDataVars, Spec.Frame.logInvRate, tWordsOf (tDataAt statement cols alpha), fun tCom ↦
        countPoint tZkLayout <$> cpT envOps.hash envOps.perm statement index cols wC ch tCom⟩

end Envs

/-! ## They count the refusals -/

/-- **An environment whose every choice counts the refusals counts them in the game.** -/
theorem hcount_of {L : ZkLayout} {env : Environment L} (h : ∀ ch ∈ support env, CountsRefusals ch) :
    ∀ c ∈ support (choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅)),
      CountsRefusals c.1 := by
  intro c hc
  have h1 := mem_support_runS_fst (LeanPcs.Zk.Masked.mem_support_inRom_run hc)
  exact h _ (support_simulateQ_subset askE env h1)

/-- **`envWs`'s choices count the refusals.** -/
theorem envWs_counts {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    ∀ ch ∈ support (envWs pre sel), CountsRefusals ch := by
  intro ch hch
  simp only [envWs, mem_support_bind_iff] at hch
  obtain ⟨c, -, hc⟩ := hch
  split at hc
  · obtain rfl := Set.mem_singleton_iff.mp (by simpa using hc)
    exact constChoice_counts wValidL
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hc
    obtain ⟨x, -, rfl⟩ := hc
    exact counts_of_isZ wValidL _ _ fun com ↦ ⟨_, embedE_cpW _ _ _ com⟩

/-- **`envTs`'s choices count the refusals.** -/
theorem envTs_counts {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    ∀ ch ∈ support (envTs pre sel), CountsRefusals ch := by
  intro ch hch
  simp only [envTs, mem_support_bind_iff] at hch
  obtain ⟨c, -, hc⟩ := hch
  split at hc
  · obtain rfl := Set.mem_singleton_iff.mp (by simpa using hc)
    exact constChoice_counts tValidL
  · simp only [mem_support_bind_iff] at hc
    obtain ⟨x, -, wm, -, wc, -, hc⟩ := hc
    split at hc
    · obtain rfl := Set.mem_singleton_iff.mp (by simpa using hc)
      exact constChoice_counts tValidL
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hc
      obtain ⟨a, -, rfl⟩ := hc
      exact counts_of_isZ tValidL _ _ fun com ↦ ⟨_, embedE_cpT _ _ _ _ _ com⟩

/-! ## Their calls -/

/-- `cpW`'s calls: `α`, `T`'s honest commitment, `s` and the claims. -/
def cpWCalls : Nat := (labelBlocks + 2) + (tCommitCallsD + (labelBlocks + 10))

/-- `W`'s stopped opening and the verifier's run at its shape (`openCost_26`, `foldsCost_26`). -/
def wOpenCallsD : Nat := 25 * 2 ^ 26 + 2 ^ 23 + 2 ^ 15

/-- `cpT`'s calls: `s` and the claims, `W`'s stopped opening, the index's opening. -/
def cpTCalls : Nat := (labelBlocks + 10) + (wOpenCallsD + indexOpenCalls)

/-- The counting decision makes no call. -/
theorem countPoint_cost (L : ZkLayout) {n : Nat} (o : Option (Vector E n))
    (proof : Option Spec.Verifier.Compile.Proof) :
    Common.QueryCostAtMost ((countPoint L o).2 proof) envCost 0 := by
  rcases o with _ | p <;> exact cost_pure _ _

theorem cpW_cost {statement : Statement} (hst : statement.resolvedClaim.bytes.length ≤ claimLen)
    (index : Option (Prover.Committed indexShapeD)) (cols : Columns) (wCom : Commitment) :
    Common.QueryCostAtMost (cpW envOps.hash envOps.perm (fun c ↦ liftE c) statement index cols wCom) envCost
      cpWCalls := by
  unfold cpW cpWCalls
  refine LeanPcs.Zk.Calls.cost_bind_of_support ((alphaE_cost statement _ _).mono
    (Nat.add_le_add_right (blocks_label_le_two hst _) 2)) fun ach hach ↦ ?_
  obtain ⟨hc1, hc2⟩ := mem_support_alphaE hach
  obtain ⟨a, ch⟩ := ach
  dsimp only at hc1 hc2 ⊢
  refine tCommit_bind_cost _ _ _ fun t ↦ ?_
  rcases t with _ | tC
  · exact cost_pure _ _
  · dsimp only
    refine cost_bind ((claimsE_cost statement _ _ _ hc1 hc2 cols).mono
      (Nat.add_le_add_right (blocks_label_le_two hst _) 10)) (b := 0) (fun y ↦ ?_) (by omega)
    rcases y with ⟨_, _⟩
    exact cost_pure _ _

/-- **`W`'s honest stopped opening** costs at most `wOpenCallsD`. -/
theorem wProve_cost (committed : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (p : Vector E wDataVars) :
    Common.QueryCostAtMost (zkProveStopH wZkLayout envOps.hash envOps.perm committed p grindTries) envCost
      wOpenCallsD := by
  refine (LeanPcs.Zk.Masked.Calls.zkProveStopH_cost'' (L := wZkLayout) hashCost_envOps wValid committed p
    grindTries).mono ?_
  have h1 := LeanPcs.Zk.Masked.Calls.openCost_26
  have h2 := LeanPcs.Zk.Masked.Calls.foldsCost_26
  show LeanPcs.Zk.Masked.Calls.openCost grindTries ⟨26, 1⟩ + LeanPcs.Zk.Masked.Calls.foldsCost ⟨26, 1⟩ ≤
    wOpenCallsD
  unfold wOpenCallsD
  omega

/-- **The index's opening over an environment's oracles** costs at most `indexOpenCalls`. -/
theorem indexOpenWith_cost (index : Option (Prover.Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    Common.QueryCostAtMost (indexOpenWith envOps.hash envOps.perm index r) envCost indexOpenCalls := by
  have e : indexOpenWith envOps.hash envOps.perm index r = indexOpenE index r := by
    rcases index with _ | _ <;> rcases r with _ | ⟨_, _⟩ <;> rfl
  rw [e]
  exact indexOpenE_cost index r

theorem cpT_cost {statement : Statement} (hst : statement.resolvedClaim.bytes.length ≤ claimLen)
    (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) {ch : Chain} (hc1 : ch.state.length = 40)
    (hc2 : ch.pending = []) (tCom : Commitment) :
    Common.QueryCostAtMost (cpT envOps.hash envOps.perm statement index cols wC ch tCom) envCost cpTCalls := by
  unfold cpT cpTCalls
  refine LeanPcs.Zk.Calls.cost_bind_of_support (a := labelBlocks + 10) (b := wOpenCallsD + indexOpenCalls)
    ((claimsE_cost statement _ _ _ hc1 hc2 cols).mono
    (Nat.add_le_add_right (blocks_label_le_two hst _) 10)) fun y _ ↦ ?_
  rcases y with ⟨_, _ | ⟨cm, claims⟩⟩
  · exact cost_pure _ _
  · show Common.QueryCostAtMost (zkProveStopH wZkLayout envOps.hash envOps.perm wC (wPointOf claims.witness.point)
        grindTries >>= fun _ ↦ indexOpenWith envOps.hash envOps.perm index (some (cm, claims)) >>= fun _ ↦
          pure (some (tPointOf claims.copy.point))) envCost (wOpenCallsD + indexOpenCalls)
    generalize wPointOf claims.witness.point = p
    generalize tPointOf claims.copy.point = q
    exact cost_bind (wProve_cost wC p) (fun _ ↦ cost_bind (indexOpenWith_cost index _) (fun _ ↦ cost_pure _ 0)
      (Nat.add_zero _).le) (Nat.le_refl _)

section Calls

variable {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
  (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
  (hb : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ claimLen)
include hN hb

/-- **`envWs` makes at most `N + 2^33` calls**, for a first phase of at most `N` and statements of at most `claimLen`
bytes. -/
theorem envWs_callsAtMost : (envWs pre sel).CallsAtMost (N + envCalls) := by
  intro com proof
  unfold envWs
  simp only [bind_assoc]
  refine cost_bind (liftE_cost pre N hN) (fun c ↦ ?_) le_rfl
  rcases hs : sel c with _ | ⟨st, w⟩
  · simp only [constChoice, pure_bind]
    exact cost_pure _ _
  · dsimp only
    simp only [bind_assoc]
    refine (prefixE_bind_cost w _ cpWCalls fun x ↦ ?_).mono ?_
    · rcases x with ⟨index, cols⟩
      simp only [pure_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]
      exact cost_bind (cpW_cost (hb c st w hs) _ _ _) (fun o ↦ countPoint_cost _ _ _) (by omega)
    · simp only [cpWCalls, envCalls, indexCommitCalls, labelBlocks, tCommitCallsD]
      norm_num

/-- **`envTs` makes at most `N + 2^33` calls**, as `envWs`. -/
theorem envTs_callsAtMost : (envTs pre sel).CallsAtMost (N + envCalls) := by
  intro com proof
  unfold envTs
  simp only [bind_assoc]
  refine cost_bind (liftE_cost pre N hN) (fun c ↦ ?_) le_rfl
  rcases hs : sel c with _ | ⟨st, w⟩
  · simp only [constChoice, pure_bind]
    exact cost_pure _ _
  · dsimp only
    simp only [bind_assoc]
    refine (prefixE_bind_cost w _ (wCommitCallsD + ((labelBlocks + 2) + cpTCalls)) fun x ↦ ?_).mono ?_
    · rcases x with ⟨index, cols⟩
      dsimp only
      refine liftE_liftCoins_bind_cost _ _ _ fun wm hwm ↦ ?_
      have hlen : wm.length = zkAttempts := length_of_mem_support_draws _ _ wm hwm
      refine cost_bind (a := wCommitCallsD) (b := (labelBlocks + 2) + cpTCalls)
        ((LeanPcs.Zk.Masked.Calls.zkCommitH_cost' (L := wZkLayout) hashCost_envOps _ _ wm).mono ?_)
        (fun r ↦ ?_) le_rfl
      · rw [hlen]
        have h := LeanPcs.Zk.Masked.Calls.commitCost_26
        show zkAttempts * (LeanPcs.Zk.Masked.Calls.commitCost ⟨26, 1⟩ + 26) ≤ wCommitCallsD
        unfold zkAttempts wCommitCallsD
        omega
      rcases r with _ | wC
      · simp only [constChoice, pure_bind]
        exact cost_pure _ _
      · dsimp only
        simp only [bind_assoc]
        refine LeanPcs.Zk.Calls.cost_bind_of_support ((alphaE_cost st _ _).mono
          (Nat.add_le_add_right (blocks_label_le_two (hb c st w hs) _) 2)) fun ach hach ↦ ?_
        obtain ⟨hc1, hc2⟩ := mem_support_alphaE hach
        obtain ⟨a, ch⟩ := ach
        dsimp only at hc1 hc2 ⊢
        simp only [pure_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]
        exact cost_bind (cpT_cost (hb c st w hs) _ _ _ hc1 hc2 _) (fun o ↦ countPoint_cost _ _ _) (by omega)
    · simp only [cpTCalls, wCommitCallsD, wOpenCallsD, envCalls, indexCommitCalls, indexOpenCalls, labelBlocks]
      norm_num

end Calls

/-! ## Their refusals -/

/-- **`envWs` says `false` rarely**: `romFalse_le` at `W`'s layout, which admits every out-of-domain point. -/
theorem envWs_false_le {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hb : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ claimLen) :
    Pr{let b ← romWorldE (envWs pre sel)}[b = false] ≤
      ENNReal.ofReal ((refusalErrorZk (N + envCalls) : ℝ) + (lazyError wZkLayout (N + envCalls) : ℝ)) :=
  romFalse_le (fun _ ↦ trivial) (envWs_callsAtMost hN hb) (hcount_of (envWs_counts pre sel))

/-- **`envTs` says `false` rarely**: `romFalse_le_t`. -/
theorem envTs_false_le {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hb : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ claimLen) :
    Pr{let b ← romWorldE (envTs pre sel)}[b = false] ≤
      ENNReal.ofReal ((refusalErrorZk (N + envCalls) : ℝ) + 2 / 2 ^ 192 +
        (lazyError tZkLayout (N + envCalls) : ℝ)) :=
  romFalse_le_t (envTs_callsAtMost hN hb) (hcount_of (envTs_counts pre sel))

/-! ## The flags against the counting environments -/

/-- `cpW` of an environment, in the game. -/
theorem embedE_cpW_lazy (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wCom : Commitment) :
    embedE (cpW envOps.hash envOps.perm (fun c ↦ liftE c) statement index cols wCom) =
      cpW lazyOps.hash lazyOps.perm lazyOps.lift statement index cols wCom := by
  rw [cpW_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_hash, embedE_envOps_perm]
  congr 1
  funext α c
  exact embedE_liftE' c

/-- **The flag `ws` is at most `envWs`'s `false`.** -/
theorem flL_ws_le {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (flL pre sel KFlags.ws))}[b = true] ≤
      Pr{let b ← romWorldE (envWs pre sel)}[b = false] := by
  unfold romWorldE
  rw [pr_runRom, pr_runRom]
  unfold flL realGameE envWs
  simp only [lazyOps_env, embedE_bind', embedE_liftE', bind_assoc]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun z _ ↦ ?_
  rcases sel z.1.1 with _ | ⟨st, w⟩
  · simp [runS_pure]
  dsimp only
  have hv : wZkLayout.Valid wDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩
  simp only [embedE_bind', embedE_pure', bind_assoc, pure_bind, embedE_prefixE, prefixWith_eq_G, hv, ite_true,
    maskedFl_eq, map_bind]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun y _ ↦ ?_
  obtain ⟨⟨⟨idx, cols⟩, σ'⟩, c'⟩ := y
  dsimp only
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ym _ ↦ ?_
  rw [← fst_maskedCommitHF, bind_map_left, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yw _ ↦ ?_
  obtain ⟨⟨⟨wres, w1⟩, σ''⟩, c''⟩ := yw
  dsimp only
  rcases wres with _ | wC
  · simp [flAfterW, KFlags.none, runS_pure]
  dsimp only
  rw [embedE_map, embedE_cpW_lazy]
  simp only [Functor.map_map]
  rw [flAfterW]
  unfold cpW
  rw [indexComOf_eq_G]
  simp only [tDataAt_eq_G, map_bind, bind_assoc]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ya _ ↦ ?_
  obtain ⟨⟨⟨alpha, ch⟩, σa⟩, ca⟩ := ya
  dsimp only
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yt _ ↦ ?_
  rw [← fst_maskedCommitHF, bind_map_left, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yc _ ↦ ?_
  obtain ⟨⟨⟨tres, t1⟩, σc⟩, cc⟩ := yc
  dsimp only
  rcases tres with _ | tC
  · refine le_of_eq_of_le ?_ zero_le
    simp [flAfterT, KFlags.none, runS_pure]
  dsimp only
  rw [flAfterT]
  unfold claimsWith
  simp only [Functor.map_map, map_bind, bind_assoc, pure_bind]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ys _ ↦ ?_
  obtain ⟨⟨⟨s, ch'⟩, σs⟩, cs⟩ := ys
  dsimp only
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yr _ ↦ ?_
  obtain ⟨⟨r, σr⟩, cr⟩ := yr
  dsimp only
  rcases r with _ | ⟨cm, claims⟩
  · refine le_of_eq_of_le ?_ zero_le
    simp [flOpen, KFlags.none, runS_pure]
  simp only [Option.map_some, map_pure, pure_bind, countPoint, flOpen, map_bind]
  generalize wPointOf claims.witness.point = p
  generalize tPointOf claims.copy.point = q
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yo _ ↦ ?_
  obtain ⟨⟨wO, σo⟩, co⟩ := yo
  dsimp only
  by_cases hc : (wHides p && wO.isNone) = true
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    rw [show wZkLayout.hides p = wHides p from rfl, hc, embedE_pure', runS_pure]
    simp
  · refine le_of_eq_of_le ?_ zero_le
    rw [Bool.not_eq_true] at hc
    simp only [hc]
    apply prEvent_eq_zero_of_forall_mem_support
    intro y hy hyt
    have h := mem_support_runS_fst hy
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    rw [hyt] at h
    cases h

/-- `cpT` of an environment, in the game. -/
theorem embedE_cpT_lazy (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (cols : Columns)
    (wC : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) (tCom : Commitment) :
    embedE (cpT envOps.hash envOps.perm statement index cols wC ch tCom) =
      cpT lazyOps.hash lazyOps.perm statement index cols wC ch tCom := by
  rw [cpT_natural (fun x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_hash, embedE_envOps_perm]

/-- **The flag `ts` is at most `envTs`'s `false`.** -/
theorem flL_ts_le {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (flL pre sel KFlags.ts))}[b = true] ≤
      Pr{let b ← romWorldE (envTs pre sel)}[b = false] := by
  unfold romWorldE
  rw [pr_runRom, pr_runRom]
  unfold flL realGameE envTs
  simp only [lazyOps_env, embedE_bind', embedE_liftE', bind_assoc]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun z _ ↦ ?_
  rcases sel z.1.1 with _ | ⟨st, w⟩
  · simp [runS_pure]
  dsimp only
  simp only [embedE_bind', bind_assoc, embedE_prefixE, prefixWith_eq_G, maskedFl_eq, map_bind, embedE_liftE',
    embedE_maskedCommitH_any]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun y _ ↦ ?_
  obtain ⟨⟨⟨idx, cols⟩, σ'⟩, c'⟩ := y
  dsimp only
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ym _ ↦ ?_
  rw [← fst_maskedCommitHF, bind_map_left, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yw _ ↦ ?_
  obtain ⟨⟨⟨wres, w1⟩, σ''⟩, c''⟩ := yw
  dsimp only
  rcases wres with _ | wC
  · refine le_of_eq_of_le ?_ zero_le
    simp [flAfterW, KFlags.none, runS_pure]
  dsimp only
  rw [flAfterW]
  simp only [Functor.map_map, map_bind, bind_assoc, embedE_bind', embedE_alphaE]
  rw [indexComOf_eq_G, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ya _ ↦ ?_
  obtain ⟨⟨⟨alpha, ch⟩, σa⟩, ca⟩ := ya
  dsimp only
  have hvT : tZkLayout.Valid tDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩
  simp only [embedE_pure', pure_bind]
  rw [ite_eq_left hvT]
  simp only [tDataAt_eq_G]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yt _ ↦ ?_
  rw [← fst_maskedCommitHF, bind_map_left, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yc _ ↦ ?_
  obtain ⟨⟨⟨tres, t1⟩, σc⟩, cc⟩ := yc
  dsimp only
  rcases tres with _ | tC
  · refine le_of_eq_of_le ?_ zero_le
    simp [flAfterT, KFlags.none, runS_pure]
  dsimp only
  rw [embedE_map, embedE_cpT_lazy, flAfterT]
  unfold cpT claimsWith
  simp only [Functor.map_map, map_bind, bind_assoc, pure_bind, indexComOf_eq_G]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ys _ ↦ ?_
  obtain ⟨⟨⟨s, ch'⟩, σs⟩, cs⟩ := ys
  dsimp only
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yr _ ↦ ?_
  obtain ⟨⟨r, σr⟩, cr⟩ := yr
  dsimp only
  rcases r with _ | ⟨cm, claims⟩
  · refine le_of_eq_of_le ?_ zero_le
    simp [flOpen, KFlags.none, runS_pure]
  dsimp only
  simp only [flOpen, map_bind, map_pure, bind_assoc, pure_bind, countPoint, indexOpenWith_eq_G]
  generalize wPointOf claims.witness.point = p
  generalize tPointOf claims.copy.point = q
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yo _ ↦ ?_
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yi _ ↦ ?_
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yt' _ ↦ ?_
  obtain ⟨⟨tO, σo⟩, co⟩ := yt'
  dsimp only
  by_cases hc : (wHides q && tO.isNone) = true
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    rw [show tZkLayout.hides q = wHides q from rfl, hc, embedE_pure', runS_pure]
    simp
  · refine le_of_eq_of_le ?_ zero_le
    rw [Bool.not_eq_true] at hc
    simp [hc, runS_pure]

/-! ## The flags in the transfer's flagged game -/

/-- **`ws` in the transfer's flagged game**, for a first phase of at most `N` calls and statements of at most `claimLen`
bytes: `envWs`'s refusals. -/
theorem flag_ws_le {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hb : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ claimLen) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedZ (flGameZ pre sel KFlags.ws)))}[b = true] ≤
      ENNReal.ofReal ((refusalErrorZk (N + envCalls) : ℝ) + (lazyError wZkLayout (N + envCalls) : ℝ)) := by
  rw [embedZ_flGameZ]
  exact (flL_ws_le pre sel).trans (envWs_false_le hN hb)

/-- **`ts` in the transfer's flagged game**, as `flag_ws_le`: `envTs`'s refusals. -/
theorem flag_ts_le {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hb : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ claimLen) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedZ (flGameZ pre sel KFlags.ts)))}[b = true] ≤
      ENNReal.ofReal ((refusalErrorZk (N + envCalls) : ℝ) + 2 / 2 ^ 192 +
        (lazyError tZkLayout (N + envCalls) : ℝ)) := by
  rw [embedZ_flGameZ]
  exact (flL_ts_le pre sel).trans (envTs_false_le hN hb)

end Membership.Zk.Compose

end
