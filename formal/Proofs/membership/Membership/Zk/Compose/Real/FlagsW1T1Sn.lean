-- New here: the masked prover's flags `w1`, `t1`, `sn` are rare, in the random-oracle model.
module

public import Membership.Zk.Compose.Real.Flags
public import Membership.Zk.Compose.Real.FirstAttempt
public import Membership.Zk.Compose.Real.ChalAfter

/-!
# The flags `w1`, `t1` and `sn` in the random-oracle model

`maskedFl` raises `w1` at `W`'s first attempt refused, `t1` at `T`'s, `sn` at `s ∈ sNear`; each flag is decided by
the run up to its event, the rest of the run leaving it down (`maskedFl_eq`, `flAfterW_w1`, `flAfterT_t1`,
`flOpen_sn`).
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.LeanPcs.Prover LeanPcs.Prover Spec.Membership
open Spec.Prover (grindTries)
open Membership.Zk.W (wZkLayout wHides)
open Membership.Zk.T (tZkLayout)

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
    pure ⟨false, false, false, wHides (wPointOf claims.witness.point) && wO.isNone,
      wHides (tPointOf claims.copy.point) && tO.isNone⟩

/-- `maskedFl` after `T`'s commitment. -/
noncomputable def flAfterT (statement : Statement) (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩))
    (cols : Columns) (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) :
    Option (Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) → m KFlags
  | none => pure KFlags.none
  | some tC => do
    let (s, _) ← (ch.absorbAll [(rootHalves (Spec.LeanPcs.digestBytes tC.commitment.root)).1,
      (rootHalves (Spec.LeanPcs.digestBytes tC.commitment.root)).2, tC.commitment.oodValue]).sampleWith π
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
    let tMasks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2))))
    let (tres, t1) ← maskedCommitHF tZkLayout H π (n := tDataVars) Spec.Frame.logInvRate (tWordsOf data) tMasks
    (fun f ↦ { f with t1 := t1 || f.t1 }) <$> flAfterT H π index statement idx cols wC ch tres

/-- **`maskedFl` in parts.** -/
theorem maskedFl_eq (statement : Statement) (cells : Array K) :
    maskedFl H π lift index statement cells = (do
      let (idx, cols) ← prefixG H π lift index cells
      let wMasks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
      let (wres, w1) ← maskedCommitHF wZkLayout H π (n := wDataVars) Spec.Frame.logInvRate (wDataOf cols) wMasks
      (fun f ↦ { f with w1 := w1 || f.w1 }) <$> flAfterW H π lift index statement idx cols wres) := by
  unfold maskedFl
  refine bind_congr fun p ↦ ?_
  obtain ⟨idx, cols⟩ := p
  refine bind_congr fun wm ↦ bind_congr fun r ↦ ?_
  obtain ⟨wres, w1⟩ := r
  rcases wres with _ | wC
  · rfl
  simp only [flAfterW]
  congr 1

variable [LawfulMonad m]

/-- The openings raise no flag but `ws`, `ts`. -/
theorem flOpen_proj (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩))
    (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (tC : Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩)
    (r : Option (Commitments × Claims)) :
    (fun f : KFlags ↦ (f.w1, f.t1, f.sn)) <$> flOpen H π index idx wC tC r =
      (fun _ ↦ (false, false, false)) <$> flOpen H π index idx wC tC r := by
  rcases r with _ | ⟨cm, claims⟩
  · simp [flOpen, KFlags.none]
  · simp only [flOpen, map_bind, map_pure]

/-- After `T`'s commitment, `w1` and `t1` stay down. -/
theorem flAfterT_proj (statement : Statement)
    (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩)) (cols : Columns)
    (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain)
    (tres : Option (Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩)) :
    (fun f : KFlags ↦ (f.w1, f.t1)) <$> flAfterT H π index statement idx cols wC ch tres =
      (fun _ ↦ (false, false)) <$> flAfterT H π index statement idx cols wC ch tres := by
  rcases tres with _ | tC
  · simp [flAfterT, KFlags.none]
  · simp only [flAfterT, map_bind, Functor.map_map]
    refine bind_congr fun sc ↦ bind_congr fun r ↦ ?_
    have h := congrArg (fun x ↦ (fun p : Bool × Bool × Bool ↦ (p.1, p.2.1)) <$> x)
      (flOpen_proj H π index idx wC tC r)
    simp only [Functor.map_map] at h
    exact h

/-- After `W`'s commitment, `w1` stays down. -/
theorem flAfterW_w1 (statement : Statement)
    (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩)) (cols : Columns)
    (wres : Option (Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩)) :
    (fun f : KFlags ↦ f.w1) <$> flAfterW H π lift index statement idx cols wres =
      (fun _ ↦ false) <$> flAfterW H π lift index statement idx cols wres := by
  rcases wres with _ | wC
  · simp [flAfterW, KFlags.none]
  · simp only [flAfterW, map_bind, Functor.map_map]
    refine bind_congr fun ac ↦ bind_congr fun tm ↦ bind_congr fun q ↦ ?_
    have h := congrArg (fun x ↦ (fun p : Bool × Bool ↦ p.1) <$> x)
      (flAfterT_proj H π index statement idx cols wC ac.2 q.1)
    simp only [Functor.map_map] at h
    exact h

end Parts

/-! ## In the game -/

open LeanPcs.Zk (LSpec RomCache RomSim lazyImpl plainBase runRom runS runS_bind runS_pure runS_map
  attemptErrorSharp)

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

/-- **`W`'s first attempt refused, in `maskedCommitHF` on two masks**, is at most as likely as the first attempt's
commitment refused on its own (`maskedCommitH` on the first masks). -/
theorem pr_firstHF_le {L : ZkLayout} {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n))
    (a b : Vector K (2 ^ (n + 2))) (σ : RomSim) (c : RomCache) :
    Pr{let z ← runS (maskedCommitHF L lazyOps.hash lazyOps.perm logInvRate data [a, b]) σ c}[z.1.1.2 = true] ≤
      Pr{let z ← runS ((fun r ↦ r.isNone) <$> maskedCommitH L lazyOps.hash lazyOps.perm logInvRate data [a]) σ c}[
        z.1.1 = true] := by
  rw [runS_map, prEvent_map]
  by_cases hmin : n + 2 < Spec.LeanPcs.Zk.minVariables
  · simp [maskedCommitHF, maskedCommitH, hmin, runS_pure]
  simp only [maskedCommitHF, maskedCommitH, hmin, ite_false]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun w _ ↦ ?_
  rcases w.1.1 with _ | committed
  · simp [runS_pure]
  dsimp only
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun v _ ↦ ?_
  by_cases hok : (v.1.1.all fun x ↦ !inK x) = true
  · simp [hok, runS_pure]
  · simp only [hok, ite_false, Bool.false_eq_true, runS_pure, prEvent_pure]
    refine (prEvent_le_one _).trans (le_of_eq ?_)
    simp

private theorem lazyOps_lift_bind' {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) :
    lazyOps.lift (c >>= f) = lazyOps.lift c >>= fun a ↦ lazyOps.lift (f a) := by
  simp only [lazyOps, Rpm.Free.bind_def, Rpm.Free.interp_bind]

private theorem lazyOps_lift_pure' {α : Type} (a : α) : lazyOps.lift (pure a : Rpm.Comp α) = pure a := rfl

/-- After `W`'s commitment, the flag `w1` is the first attempt's. -/
theorem w1_after (statement : Statement) (idx : Option (Prover.Committed ⟨(deployedIndex ()).vars,
    Spec.Frame.logInvRate⟩)) (cols : Columns) (w1 : Bool)
    (wres : Option (Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩)) :
    KFlags.w1 <$> ((fun f ↦ { f with w1 := w1 || f.w1 }) <$>
      flAfterW lazyOps.hash lazyOps.perm lazyOps.lift (deployedIndex ()) statement idx cols wres) =
      (fun _ ↦ w1) <$> flAfterW lazyOps.hash lazyOps.perm lazyOps.lift (deployedIndex ()) statement idx cols wres := by
  have h := congrArg (fun x ↦ (fun b ↦ w1 || b) <$> x)
    (flAfterW_w1 lazyOps.hash lazyOps.perm lazyOps.lift (deployedIndex ()) statement idx cols wres)
  simp only [Functor.map_map, Bool.or_false] at h ⊢
  exact h

/-! ## `w1` -/

/-- **The `W`-cut environment**: the first phase; on its pair, the prefix (the index's commitment and the padding)
and `W`'s data; no call after; an inadmissible choice where there is no pair. -/
noncomputable def envW1 {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    Environment wZkLayout := do
  let c ← liftE pre
  match sel c with
  | none => pure ⟨0, 0, Vector.replicate _ 0, fun _ ↦ pure (default, fun _ ↦ pure false)⟩
  | some (_, w) => do
    let (_, cols) ← prefixE w
    pure ⟨wDataVars, Spec.Frame.logInvRate, wDataOf cols, fun _ ↦ pure (default, fun _ ↦ pure false)⟩

/-- **The flag `w1` is at most the `W`-cut environment's first attempt refused.** -/
theorem flL_w1_le_first {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (flL pre sel KFlags.w1))}[b = true] ≤
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (realFirst (envW1 pre sel)))}[b = true] := by
  rw [pr_runRom, pr_runRom]
  unfold flL realFirst lazyPre envW1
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
  simp only [lift_draws_two lazyOps lazyOps_lift_bind' lazyOps_lift_pure', bind_assoc, pure_bind]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ya _ ↦ ?_
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yb _ ↦ ?_
  refine le_trans ?_ (pr_firstHF_le (L := wZkLayout) _ _ ya.1.1 yb.1.1 _ _)
  rw [runS_bind]
  refine pr_bind_le_of_support _ _ _ _ fun v b hb hev ↦ ?_
  rw [w1_after, runS_map, support_map] at hb
  obtain ⟨u, -, rfl⟩ := hb
  exact hev

/-- **The `W`-cut environment's calls**: the first phase's and the index's commitment. -/
theorem envW1_calls {γ : Type} {pre : Rpm.Comp γ} (sel : γ → Option (Statement × Witness)) {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N) :
    (envW1 pre sel).CallsAtMost (N + indexCommitCalls) := by
  intro commitment proof
  unfold envW1
  simp only [bind_assoc]
  refine LeanPcs.Zk.Calls.cost_bind (a := N) (b := indexCommitCalls) (liftE_cost _ _ hN) (fun c ↦ ?_) le_rfl
  rcases sel c with _ | ⟨st, w⟩
  · simp only [pure_bind]
    exact Common.isWeightBound_pure _ _ _
  · simp only [bind_assoc, pure_bind]
    refine (prefixE_bind_cost w _ 0 fun x ↦ ?_).mono (by omega)
    obtain ⟨_, _⟩ := x
    exact Common.isWeightBound_pure _ _ _

/-- **The flag `w1` is rare**: `W`'s first attempt refused, within `attemptErrorSharp` and the Merkle-lazy step's
error at the first phase's calls and the index's commitment. -/
theorem flL_w1_le {γ : Type} {pre : Rpm.Comp γ} (sel : γ → Option (Statement × Witness)) {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (flL pre sel KFlags.w1))}[b = true] ≤
      ENNReal.ofReal (attemptErrorSharp wDataVars (N + indexCommitCalls)) +
        ENNReal.ofReal (lazyError wZkLayout (N + indexCommitCalls)) :=
  (flL_w1_le_first pre sel).trans (realFirst_le (envW1_calls sel hN) fun _ _ h ↦ h.1)

end Membership.Zk.Compose

end
