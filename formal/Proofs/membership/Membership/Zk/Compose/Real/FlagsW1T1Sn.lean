-- New here: the masked prover's flags `w1`, `t1`, `sn` are rare, in the random-oracle model.
module

public import Membership.Zk.Compose.Real.Flags
public import Membership.Zk.Compose.Real.FirstAttempt
public import Membership.Zk.Compose.Real.ChalAfter
public import Membership.Zk.Compose.Real.FlagGame

/-!
# The flags `w1`, `t1` and `sn` in the random-oracle model

`maskedFl` raises `w1` at `W`'s first attempt refused, `t1` at `T`'s, `sn` at `s ∈ sNear`; each flag is decided by
the run up to its event, the rest of the run leaving it down (`maskedFl_eq`, `flAfterW_w1`, `flAfterT_proj`,
`flOpen_proj`). In the game (`flL`, the transfer's flagged game `embedZ_flGameZ`), each is at most an event of a
leanPCS environment's run:

* **`flag_w1_le`**: `W`'s first attempt refused, `realFirst_le` at the `W`-cut environment (`envW1`);
* **`flag_t1_le`**: `T`'s, `realFirst_le` at the `T`-cut environment with `W` honest (`envT1`);
* **`flag_sn_le`**: `s ∈ sNear` drawn after `T`'s commitment, `romChal_le` after the `T`-cut first phase (`preSn`).
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.LeanPcs.Prover LeanPcs.Prover Spec.Membership
open Spec.Prover (grindTries)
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
  unfold maskedFl tailFl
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

/-! ## `t1` -/

/-- A layout's honest commitment as an environment's, in the game. -/
theorem embedE_maskedCommitH_any {L : ZkLayout} {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n))
    (masks : List (Vector K (2 ^ (n + 2)))) :
    embedE (maskedCommitH L envOps.hash envOps.perm (n := n) logInvRate data masks) =
      maskedCommitH L lazyOps.hash lazyOps.perm (n := n) logInvRate data masks := by
  rw [maskedCommitH_natural (L := L) (fun {_} x ↦ embedE x) (fun a ↦ embedE_pure' a)
    (fun x f ↦ embedE_bind' x f), embedE_envOps_hash, embedE_envOps_perm]

/-- **The `T`-cut environment with `W` honest**: the first phase; on its pair, the prefix, `W`'s masks and its honest
commitment in its layout, `α`, and `T`'s data; no call after; an inadmissible choice where there is no pair or `W` is
refused. -/
noncomputable def envT1 {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    Environment tZkLayout := do
  let c ← liftE pre
  match sel c with
  | none => pure ⟨0, 0, Vector.replicate _ 0, fun _ ↦ pure (default, fun _ ↦ pure false)⟩
  | some (st, w) => do
    let (idx, cols) ← prefixE w
    let wMasks ← liftE (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
    match ← maskedCommitH wZkLayout envOps.hash envOps.perm (n := wDataVars) Spec.Frame.logInvRate (wDataOf cols)
        wMasks with
    | none => pure ⟨0, 0, Vector.replicate _ 0, fun _ ↦ pure (default, fun _ ↦ pure false)⟩
    | some wC => do
      let (alpha, _) ← alphaE st (indexComOf idx) wC.commitment
      pure ⟨tDataVars, Spec.Frame.logInvRate, tWordsOf (tDataAt st cols alpha),
        fun _ ↦ pure (default, fun _ ↦ pure false)⟩

/-- After `T`'s commitment, the flag `t1` is its first attempt's. -/
theorem t1_after (statement : Statement) (idx : Option (Prover.Committed ⟨(deployedIndex ()).vars,
    Spec.Frame.logInvRate⟩)) (cols : Columns) (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain)
    (t1 : Bool) (tres : Option (Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩)) :
    (fun f : KFlags ↦ t1 || f.t1) <$>
      flAfterT lazyOps.hash lazyOps.perm (deployedIndex ()) statement idx cols wC ch tres =
      (fun _ ↦ t1) <$> flAfterT lazyOps.hash lazyOps.perm (deployedIndex ()) statement idx cols wC ch tres := by
  have h := congrArg (fun x ↦ (fun p : Bool × Bool ↦ t1 || p.2) <$> x)
    (flAfterT_proj lazyOps.hash lazyOps.perm (deployedIndex ()) statement idx cols wC ch tres)
  simp only [Functor.map_map, Bool.or_false] at h ⊢
  exact h

/-- **The flag `t1` is at most the `T`-cut environment's first attempt refused.** -/
theorem flL_t1_le_first {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (flL pre sel KFlags.t1))}[b = true] ≤
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (realFirst (envT1 pre sel)))}[b = true] := by
  rw [pr_runRom, pr_runRom]
  unfold flL realFirst lazyPre envT1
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
  rw [← fst_maskedCommitHF, bind_map_left, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun v _ ↦ ?_
  obtain ⟨⟨⟨wres, w1⟩, σ''⟩, c''⟩ := v
  dsimp only
  rcases wres with _ | wC
  · simp [flAfterW, runS_pure, KFlags.none]
  have hv : tZkLayout.Valid tDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩
  simp only [flAfterW, Functor.map_map, map_bind, embedE_bind', embedE_pure', embedE_alphaE, bind_assoc, pure_bind,
    hv, ite_true]
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ya _ ↦ ?_
  obtain ⟨⟨⟨alpha, ch⟩, σ3⟩, c3⟩ := ya
  dsimp only
  simp only [lift_draws_two lazyOps lazyOps_lift_bind' lazyOps_lift_pure', bind_assoc, pure_bind]
  rw [tDataAt_eq_G, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ya _ ↦ ?_
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yb _ ↦ ?_
  refine le_trans ?_ (pr_firstHF_le (L := tZkLayout) _ _ ya.1.1 yb.1.1 _ _)
  rw [runS_bind]
  refine pr_bind_le_of_support _ _ _ _ fun v b hb hev ↦ ?_
  rw [t1_after, runS_map, support_map] at hb
  obtain ⟨u, -, rfl⟩ := hb
  exact hev

/-- `W`'s honest commitment on `zkAttempts` masks at its shape (`commitCost_26`). -/
def wCommitCallsD : Nat := 2 * (5 * 2 ^ 21 + 26 + 26)

/-- The calls of the `T`-cut environment's first phase: the phase's, the prefix, `W`'s commitment and `α`. -/
def tCutCalls (N : Nat) : Nat := N + indexCommitCalls + wCommitCallsD + (labelBlocks + 2)

/-- **The `T`-cut environment's calls**, for statements of at most `98` bytes. -/
theorem envT1_calls {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 98) :
    (envT1 pre sel).CallsAtMost (tCutCalls N) := by
  intro commitment proof
  unfold envT1 tCutCalls
  simp only [bind_assoc]
  refine LeanPcs.Zk.Calls.cost_bind (a := N) (b := indexCommitCalls + wCommitCallsD + (labelBlocks + 2))
    (liftE_cost _ _ hN) (fun c ↦ ?_) (by omega)
  rcases h : sel c with _ | ⟨st, w⟩
  · simp only [pure_bind]
    exact Common.isWeightBound_pure _ _ _
  simp only [bind_assoc]
  refine (prefixE_bind_cost w _ (wCommitCallsD + (labelBlocks + 2)) fun x ↦ ?_).mono (by omega)
  obtain ⟨idx, cols⟩ := x
  refine liftE_liftCoins_bind_cost _ _ _ fun masks hmasks ↦ ?_
  have hlen : masks.length = zkAttempts := LeanPcs.Zk.length_of_mem_support_draws _ _ masks hmasks
  refine LeanPcs.Zk.Calls.cost_bind (a := wCommitCallsD) (b := labelBlocks + 2)
    ((LeanPcs.Zk.Masked.Calls.zkCommitH_cost' (L := wZkLayout) hashCost_envOps _ _ masks).mono ?_)
    (fun r ↦ ?_) le_rfl
  · rw [hlen]
    have := LeanPcs.Zk.Masked.Calls.commitCost_26
    show zkAttempts * (LeanPcs.Zk.Masked.Calls.commitCost ⟨26, 1⟩ + 26) ≤ wCommitCallsD
    unfold zkAttempts wCommitCallsD
    omega
  rcases r with _ | wC
  · simp only [pure_bind]
    exact Common.isWeightBound_pure _ _ _
  simp only [bind_assoc, pure_bind]
  refine LeanPcs.Zk.Calls.cost_bind (a := labelBlocks + 2) (b := 0)
    ((alphaE_cost _ _ _).mono (Nat.add_le_add_right (blocks_label_le_two (hsel c st w h) _) 2))
    (fun _ ↦ Common.isWeightBound_pure _ _ _) (by omega)

/-- **The flag `t1` is rare**: `T`'s first attempt refused, within `attemptErrorSharp` and the Merkle-lazy step's
error at the `T`-cut environment's calls. -/
theorem flL_t1_le {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 98) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (flL pre sel KFlags.t1))}[b = true] ≤
      ENNReal.ofReal (attemptErrorSharp tDataVars (tCutCalls N)) +
        ENNReal.ofReal (lazyError tZkLayout (tCutCalls N)) :=
  (flL_t1_le_first pre sel).trans (realFirst_le (envT1_calls hN hsel) fun _ _ h ↦ h.1)

/-! ## `sn` -/

/-- **The `T`-cut first phase for `s`**: the first phase; on its pair, the prefix, `W`'s masks and honest commitment,
`α`, and `T`'s data with the chain's state after `α`; zero data and a zero state where there is no pair or `W` is
refused. -/
noncomputable def preSn {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    OracleComp ESpec (Vector K (tZkLayout.dataLen tDataVars) × Spec.Bytes) := do
  let c ← liftE pre
  match sel c with
  | none => pure (tWordsOf none, List.replicate 32 0)
  | some (st, w) => do
    let (idx, cols) ← prefixE w
    let wMasks ← liftE (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
    match ← maskedCommitH wZkLayout envOps.hash envOps.perm (n := wDataVars) Spec.Frame.logInvRate (wDataOf cols)
        wMasks with
    | none => pure (tWordsOf none, List.replicate 32 0)
    | some wC => do
      let (alpha, ch) ← alphaE st (indexComOf idx) wC.commitment
      pure (tWordsOf (tDataAt st cols alpha), ch.state)

/-- After the claims, the flag `sn` is `s`'s. -/
theorem sn_open (d : Bool) (idx : Option (Prover.Committed ⟨(deployedIndex ()).vars, Spec.Frame.logInvRate⟩))
    (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) (tC : Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩)
    (r : Option (Commitments × Claims)) :
    (fun f : KFlags ↦ d || f.sn) <$> flOpen lazyOps.hash lazyOps.perm (deployedIndex ()) idx wC tC r =
      (fun _ ↦ d) <$> flOpen lazyOps.hash lazyOps.perm (deployedIndex ()) idx wC tC r := by
  have h := congrArg (fun x ↦ (fun p : Bool × Bool × Bool ↦ d || p.2.2) <$> x)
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
  rw [← fst_maskedCommitHF, bind_map_left, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun v _ ↦ ?_
  obtain ⟨⟨⟨wres, w1⟩, σ''⟩, c''⟩ := v
  dsimp only
  rcases wres with _ | wC
  · simp [flAfterW, runS_pure, KFlags.none]
  have hv : tZkLayout.Valid tDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩
  simp only [flAfterW, Functor.map_map, map_bind, embedE_bind', embedE_pure', bind_assoc, pure_bind, hv, ite_true]
  rw [← indexComOf_eq_G, ← embedE_alphaE, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun ya hya ↦ ?_
  have hch := (alphaRun_chain hya).1
  obtain ⟨⟨⟨alpha, ⟨st0, pend⟩⟩, σ3⟩, c3⟩ := ya
  simp only [Chain.mk.injEq, true_and] at hch
  subst hch
  dsimp only
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun yt _ ↦ ?_
  rw [tDataAt_eq_G, ← fst_maskedCommitHF, bind_map_left, runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun v _ ↦ ?_
  obtain ⟨⟨⟨tres, t1⟩, σ4⟩, c4⟩ := v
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

/-- **The `T`-cut first phase's calls**, for statements of at most `98` bytes. -/
theorem preSn_cost {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 98) :
    Common.QueryCostAtMost (preSn pre sel) envCost (tCutCalls N) := by
  unfold preSn tCutCalls
  refine LeanPcs.Zk.Calls.cost_bind (a := N) (b := indexCommitCalls + wCommitCallsD + (labelBlocks + 2))
    (liftE_cost _ _ hN) (fun c ↦ ?_) (by omega)
  rcases h : sel c with _ | ⟨st, w⟩
  · exact Common.isWeightBound_pure _ _ _
  refine (prefixE_bind_cost w _ (wCommitCallsD + (labelBlocks + 2)) fun x ↦ ?_).mono (by omega)
  obtain ⟨idx, cols⟩ := x
  refine liftE_liftCoins_bind_cost _ _ _ fun masks hmasks ↦ ?_
  have hlen : masks.length = zkAttempts := LeanPcs.Zk.length_of_mem_support_draws _ _ masks hmasks
  refine LeanPcs.Zk.Calls.cost_bind (a := wCommitCallsD) (b := labelBlocks + 2)
    ((LeanPcs.Zk.Masked.Calls.zkCommitH_cost' (L := wZkLayout) hashCost_envOps _ _ masks).mono ?_)
    (fun r ↦ ?_) le_rfl
  · rw [hlen]
    have := LeanPcs.Zk.Masked.Calls.commitCost_26
    show zkAttempts * (LeanPcs.Zk.Masked.Calls.commitCost ⟨26, 1⟩ + 26) ≤ wCommitCallsD
    unfold zkAttempts wCommitCallsD
    omega
  rcases r with _ | wC
  · exact Common.isWeightBound_pure _ _ _
  refine LeanPcs.Zk.Calls.cost_bind (a := labelBlocks + 2) (b := 0)
    ((alphaE_cost _ _ _).mono (Nat.add_le_add_right (blocks_label_le_two (hsel c st w h) _) 2))
    (fun _ ↦ Common.isWeightBound_pure _ _ _) (by omega)

/-- The `T`-cut first phase's chain state is `32` bytes. -/
theorem preSn_state {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    ∀ o ∈ support (preSn pre sel), o.2.length = 32 := by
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

/-- **The environment of `s` after the `T`-cut first phase** makes its first phase's calls and the challenge's two. -/
theorem chalEnvSn_calls {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 98) (Bad : E → Bool) :
    (chalEnv Spec.Frame.logInvRate (preSn pre sel) Bad).CallsAtMost (tCutCalls N + 2) := by
  intro commitment proof
  unfold chalEnv
  simp only [bind_assoc, pure_bind]
  refine LeanPcs.Zk.Calls.cost_bind_of_support (preSn_cost hN hsel) fun o ho ↦ ?_
  obtain ⟨data, st⟩ := o
  have h32 : st.length = 32 := preSn_state pre sel _ ho
  dsimp only
  refine (LeanPcs.Zk.Calls.cost_bind_of_support (b := 0)
    (sampleWithG_cost hashCost_envOps (chainOk_absorbAll h32 rfl (by simp))) fun _ _ ↦ ?_).mono (by omega)
  exact Common.isWeightBound_pure _ _ _

/-- A uniform coordinate is in `sNear` with probability at most `2^67 / 2^192`. -/
theorem prEvent_oodCoord_sNear_le :
    Pr{let y ← $ᵗ Common.KState320}[decide (LeanPcs.Zk.oodCoord (state320Equiv.symm y) ∈ sNear) = true] ≤
      ((2 ^ 67 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) := by
  classical
  refine (prEvent_mono _ _ _ fun y hy ↦ (⟨LeanPcs.Zk.oodCoord (state320Equiv.symm y),
    Finset.mem_toList.mpr (of_decide_eq_true hy), rfl⟩ :
      ∃ g ∈ sNear.toList, LeanPcs.Zk.oodCoord (state320Equiv.symm y) = g)).trans ?_
  refine (Common.Interactive.prEvent_exists_mem_list_le _ _ (fun g y ↦ LeanPcs.Zk.oodCoord (state320Equiv.symm y) = g)
    fun g _ ↦ LeanPcs.Zk.prEvent_oodCoord_eq g).trans ?_
  gcongr
  rw [Finset.length_toList]
  exact card_sNear_le

/-- **The flag `sn` is rare**: `s ∈ sNear` after `T`'s commitment, within `commitBoundF` at the `T`-cut first
phase's calls, `2^67 / 2^192`, and the Merkle-lazy step's error. -/
theorem flL_sn_le {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 98) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (flL pre sel KFlags.sn))}[b = true] ≤
      commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) (tCutCalls N) +
        ((2 ^ 67 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) + ENNReal.ofReal (lazyError tZkLayout (tCutCalls N + 2)) :=
  (flL_sn_le_chal pre sel).trans (romChal_le (L := tZkLayout) ⟨rfl, rfl⟩ (preSn_cost hN hsel) (preSn_state pre sel)
    _ prEvent_oodCoord_sNear_le (chalEnvSn_calls hN hsel _))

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

/-- **`w1` in the transfer's flagged game.** -/
theorem flag_w1_le {γ : Type} {pre : Rpm.Comp γ} (sel : γ → Option (Statement × Witness)) {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (LeanPcs.Zk.embedZ (flGameZ pre sel KFlags.w1)))}[b = true] ≤
      ENNReal.ofReal (attemptErrorSharp wDataVars (N + indexCommitCalls)) +
        ENNReal.ofReal (lazyError wZkLayout (N + indexCommitCalls)) := by
  rw [embedZ_flGameZ]
  exact flL_w1_le sel hN

/-- **`t1` in the transfer's flagged game**, for statements of at most `98` bytes. -/
theorem flag_t1_le {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 98) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (LeanPcs.Zk.embedZ (flGameZ pre sel KFlags.t1)))}[b = true] ≤
      ENNReal.ofReal (attemptErrorSharp tDataVars (tCutCalls N)) +
        ENNReal.ofReal (lazyError tZkLayout (tCutCalls N)) := by
  rw [embedZ_flGameZ]
  exact flL_t1_le hN hsel

/-- **`sn` in the transfer's flagged game**, for statements of at most `98` bytes. -/
theorem flag_sn_le {γ : Type} {pre : Rpm.Comp γ} {sel : γ → Option (Statement × Witness)} {N : Nat}
    (hN : pre.QueryCostAtMost Rpm.permutationCallCost N)
    (hsel : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 98) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (LeanPcs.Zk.embedZ (flGameZ pre sel KFlags.sn)))}[b = true] ≤
      commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) (tCutCalls N) +
        ((2 ^ 67 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) + ENNReal.ofReal (lazyError tZkLayout (tCutCalls N + 2)) := by
  rw [embedZ_flGameZ]
  exact flL_sn_le hN hsel

end Membership.Zk.Compose

end
