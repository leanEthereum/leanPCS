-- New here: the end of `W`'s hybrids is the start of `T`'s.
module

public import Membership.Zk.Compose.End.Games

/-!
# The boundary between `W`'s hybrids and `T`'s

**`boundary_eq_with`**: after any first phase, `hybW2With` (`W` simulated, cut around `W`) and `hybT1With` (the same,
cut around `T`) output `true` with the same probability.

* `gameWith`: one game of both cuts, `W`'s commitment, opening and the branch where `T`'s commitment is not made left
  open. `W`'s cut is it with `W`'s Merkle-lazy calls run by the game (`lazyGame_envW`); `T`'s with them run as an
  environment's (`realGameE_envT`, by `maskedCommitH_natural` and `zkProveStopH_natural` through `embedE`).
* `REq`, `OEq`: two computations of the game run alike (value, simulator state and cache) or output alike, from every
  state. An environment's form of a game computation runs as it (`relTriple_toE` with `toE_lazyCommit`,
  `toE_lazyProve`); where `T`'s commitment is not made, `W`'s cut still opens `W` before `false` (`OEq.then_false`).
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanPcs Spec.LeanPcs Security.LeanPcs LeanVM.Parameters
  LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (History LSpec LazyCommitted RomCache RomSim lazyImpl plainBase runRom runS runS_bind runS_pure)
open LeanPcs.Zk (Pick)
open LeanVM.Prover (grindTries)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

section Game

variable (start : OracleComp ESpec Start)
  (wCommit : Vector K (2 ^ (wDataVars + 2)) → OracleComp LSpec (Option (LazyCommitted wDataVars)))
  (wProve : LazyCommitted wDataVars → Vector E wDataVars → E → OracleComp LSpec (Option Spec.Bytes × History))
  (refused : LazyCommitted wDataVars → Columns → OracleComp LSpec Bool)

/-- **The game of both cuts**, `W`'s commitment and opening and what is done when `T`'s commitment is not made left
open. -/
noncomputable def gameWith : OracleComp LSpec Bool := do
  let (statement, witness, decide) ← embedE start
  let (index, cols) ← embedE (prefixE witness)
  let wMasks ← lazyOps.lift (Rpm.liftCoins (uniformTable (wDataVars + 2)))
  let made ← wCommit wMasks
  let wCommitted := made.getD (LeanPcs.Zk.LazyCommitted.none wDataVars)
  let (alpha, ch) ← embedE (alphaE statement (indexComOf index) wCommitted.commitment)
  let data := tDataAt statement cols alpha
  let tMasks ← lazyOps.lift (Rpm.liftCoins (uniformTable (tDataVars + 2)))
  match ← maskedCommitH tZkLayout lazyOps.hash (n := tDataVars) Spec.Frame.logInvRate
      (tWordsOf data) tMasks with
  | none => refused wCommitted cols
  | some tCommitted =>
    let (revealed, r) ← embedE (claimsE statement (indexComOf index) wCommitted.commitment tCommitted.commitment
      ch cols)
    let wPoint := match r with
      | some (_, claims) => wPointOf claims.witness.point
      | none => default
    let (wO, _) ← wProve wCommitted wPoint (wZkLayout.value (wDataOf cols) wPoint)
    let iO ← embedE (indexOpenE index r)
    let tO ← zkProveStopH tZkLayout lazyOps.hash lazyOps.perm tCommitted
      (match r with
        | some (_, claims) => tPointOf claims.copy.point
        | none => default) grindTries
    embedE (decide (proofOfAll index data wCommitted.commitment tCommitted.commitment revealed r wO iO tO))

end Game

/-- **On an admitted shape the Merkle-lazy commitment is made**: a continuation reads it as `some` of the commitment
that stands for none in the other case. -/
theorem lazyCommit_bind_some {β : Type} {n logInvRate : Nat} (hvalid : ZkValid n logInvRate) (pick : Pick n)
    (masks : Vector K (2 ^ (n + 2))) (g : Option (LazyCommitted n) → OracleComp LSpec β) :
    lazyCommit lazyOps pick logInvRate masks >>= g =
      lazyCommit lazyOps pick logInvRate masks >>= fun made ↦ g (some (made.getD (LazyCommitted.none n))) := by
  obtain ⟨first, rest, hl, -⟩ := LeanPcs.Zk.ladder_zkValid hvalid
  have hmin : ¬(n + 2 < Spec.LeanPcs.Zk.minVariables) := Nat.not_lt.mpr hvalid.2
  simp only [lazyCommit, hmin, ↓reduceIte, hl, bind_assoc, pure_bind, Option.getD_some]

/-- An environment's tree hash in the game is the game's. -/
theorem embedE_envOps_hash : (fun x ↦ embedE (envOps.hash x)) = lazyOps.hash := by
  funext x
  simp [embedE, envOps, lazyOps, askE]

/-- An environment's permutation in the game is the game's. -/
theorem embedE_envOps_perm : (fun x ↦ embedE (envOps.perm x)) = lazyOps.perm := by
  funext x
  simp [embedE, envOps, lazyOps, askE]

/-- `embedE` commutes with bind. -/
theorem embedE_bind' {α β : Type} (x : OracleComp ESpec α) (f : α → OracleComp ESpec β) :
    embedE (x >>= f) = embedE x >>= fun a ↦ embedE (f a) := by
  simp [embedE]

/-- `embedE` maps `pure` to `pure`. -/
theorem embedE_pure' {α : Type} (a : α) : embedE (pure a : OracleComp ESpec α) = pure a := by
  simp [embedE]

/-- `embedE` of a lifted computation is its lazy lift. -/
theorem embedE_liftE' {α : Type} (c : Rpm.Comp α) : embedE (liftE c) = lazyOps.lift c :=
  @embedE_liftE α c

/-- `T`'s honest commitment as an environment's, in the game. -/
theorem embedE_maskedCommitH {n : Nat} (logInvRate : Nat) (data : Vector K (tZkLayout.dataLen n))
    (masks : Vector K (2 ^ (n + 2))) :
    embedE (maskedCommitH tZkLayout envOps.hash (n := n) logInvRate data masks) =
      maskedCommitH tZkLayout lazyOps.hash (n := n) logInvRate data masks := by
  rw [maskedCommitH_natural (L := tZkLayout) (fun {_} x ↦ embedE x) (fun a ↦ embedE_pure' a)
    (fun x f ↦ embedE_bind' x f), embedE_envOps_hash]

/-- `T`'s honest opening as an environment's, in the game. -/
theorem embedE_zkProveStopH {n logInvRate : Nat} (committed : Prover.Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) (fuel : Nat) :
    embedE (zkProveStopH tZkLayout envOps.hash envOps.perm (n := n) (logInvRate := logInvRate) committed p fuel) =
      zkProveStopH tZkLayout lazyOps.hash lazyOps.perm (n := n) (logInvRate := logInvRate) committed p fuel := by
  rw [zkProveStopH_natural (L := tZkLayout) (fun {_} x ↦ embedE x) (fun a ↦ embedE_pure' a)
    (fun x f ↦ embedE_bind' x f), embedE_envOps_hash, embedE_envOps_perm]

section T

variable (start : OracleComp ESpec Start)

/-- **`T`'s cut is the game** with `W`'s Merkle-lazy commitment and opening run as an environment's. -/
theorem realGameE_envT :
    realGameE (envTWith start) =
      gameWith start
        (fun masks ↦ embedE (lazyCommit envOps (fakePick wZkLayout wDataVars) Spec.Frame.logInvRate masks))
        (fun committed p value ↦ embedE (lazyProve wZkLayout envOps (fakePick wZkLayout wDataVars)
          Spec.Frame.logInvRate committed p value))
        (fun _ _ ↦ pure false) := by
  have hv : tZkLayout.Valid tDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩
  simp only [realGameE, lazyOps_env, envTWith, gameWith, embedE_bind', embedE_pure', bind_assoc, pure_bind,
    embedE_liftE', hv, ↓reduceIte]
  refine bind_congr fun st ↦ ?_
  refine bind_congr fun x ↦ ?_
  refine bind_congr fun masks ↦ ?_
  refine bind_congr fun made ↦ ?_
  refine bind_congr fun a ↦ ?_
  refine bind_congr fun tm ↦ ?_
  refine bind_congr fun m ↦ ?_
  rcases m with _ | tc
  · rfl
  · refine bind_congr fun y ↦ ?_
    rcases y with ⟨rev, _ | ⟨cm, cl⟩⟩ <;> rfl

end T

section W

variable (start : OracleComp ESpec Start)

/-- **`W`'s cut, `W` simulated, is the game** with `W`'s Merkle-lazy commitment and opening run by the game, and,
when `T`'s commitment is not made, `W`'s opening at the default point before `false`. -/
theorem lazyGame_envW :
    lazyGame (fun n _ ↦ fakePick wZkLayout n) (envWWith start) =
      gameWith start
        (fun masks ↦ lazyCommit lazyOps (fakePick wZkLayout wDataVars) Spec.Frame.logInvRate masks)
        (fun committed p value ↦ lazyProve wZkLayout lazyOps (fakePick wZkLayout wDataVars) Spec.Frame.logInvRate
            committed p value)
        (fun committed cols ↦ lazyProve wZkLayout lazyOps (fakePick wZkLayout wDataVars) Spec.Frame.logInvRate
            committed default
          (wZkLayout.value (wDataOf cols) default) >>= fun _ ↦ pure false) := by
  have hv : wZkLayout.Valid wDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩
  simp only [lazyGame, lazyWorldWith, lazyOps_env, envWWith, gameWith, embedE_bind', embedE_pure', bind_assoc,
    pure_bind, embedE_liftE', hv, ↓reduceIte, embedE_maskedCommitH]
  refine bind_congr fun st ↦ ?_
  refine bind_congr fun x ↦ ?_
  refine bind_congr fun masks ↦ ?_
  rw [lazyCommit_bind_some hv.zk]
  refine bind_congr fun made ↦ ?_
  dsimp only
  refine bind_congr fun a ↦ ?_
  refine bind_congr fun tm ↦ ?_
  refine bind_congr fun m ↦ ?_
  rcases m with _ | tc
  · simp only [embedE_pure', pure_bind]
  · simp only [embedE_bind', embedE_pure', bind_assoc, pure_bind, embedE_zkProveStopH]
    refine bind_congr fun y ↦ ?_
    rcases y with ⟨rev, _ | ⟨cm, cl⟩⟩ <;> rfl

end W

/-! ## Runs alike -/

section Runs

/-- **Two computations of the game run alike**: from every state, the same value, state and cache. -/
def REq {α : Type} (X Y : OracleComp LSpec α) : Prop :=
  ∀ σ c, RelTriple (runS X σ c) (runS Y σ c) (EqRel _)

/-- **Two computations of the game output alike**: from every state, the same value. -/
def OEq {α : Type} (X Y : OracleComp LSpec α) : Prop :=
  ∀ σ c, RelTriple (runS X σ c) (runS Y σ c) fun z w ↦ z.1.1 = w.1.1

theorem REq.refl {α : Type} (X : OracleComp LSpec α) : REq X X := fun _ _ ↦ relTriple_refl _

theorem OEq.refl {α : Type} (X : OracleComp LSpec α) : OEq X X := fun σ c ↦
  relTriple_post_mono (relTriple_refl (runS X σ c)) fun _ _ h ↦ by rw [show _ = _ from h]

/-- An environment's form of a computation of the game runs as the computation. -/
theorem REq.toE {α : Type} (y : OracleComp LSpec α) : REq (embedE (toE y)) y := fun σ c ↦
  @relTriple_toE α y σ c

/-- A sequence whose first parts run alike and whose rests output alike outputs alike. -/
theorem OEq.bind {α β : Type} {A A' : OracleComp LSpec α} {B B' : α → OracleComp LSpec β} (hA : REq A A')
    (hB : ∀ a, OEq (B a) (B' a)) : OEq (A >>= B) (A' >>= B') := fun σ c ↦ by
  rw [runS_bind, runS_bind]
  refine relTriple_bind (hA σ c) fun z w h ↦ ?_
  rw [show z = w from h]
  exact hB _ _ _

/-- A computation, then `false`, outputs as `false`. -/
theorem OEq.then_false {α : Type} (X : OracleComp LSpec α) : OEq (X >>= fun _ ↦ pure false) (pure false) :=
  fun σ c ↦ by
  rw [runS_bind, runS_pure, show (pure ((false, σ), c) : ProbComp ((Bool × RomSim) × RomCache)) =
    (pure () : ProbComp Unit) >>= fun _ ↦ pure ((false, σ), c) from (pure_bind _ _).symm]
  refine relTriple_bind (R := fun _ _ ↦ True) (relTriple_true _ _) fun z _ _ ↦ ?_
  rw [runS_pure]
  exact relTriple_pure_pure rfl

theorem OEq.symm {α : Type} {X Y : OracleComp LSpec α} (h : OEq X Y) : OEq Y X := fun σ c ↦
  relTriple_post_mono (relTriple_symm (h σ c)) fun _ _ e ↦ e.symm

/-- **The game of both cuts outputs alike** when `W`'s commitments and openings run alike and what is done when `T`'s
commitment is not made outputs alike. -/
theorem gameWith_oeq (start : OracleComp ESpec Start)
    {c₁ c₂ : Vector K (2 ^ (wDataVars + 2)) → OracleComp LSpec (Option (LazyCommitted wDataVars))}
    {p₁ p₂ : LazyCommitted wDataVars → Vector E wDataVars → E → OracleComp LSpec (Option Spec.Bytes × History)}
    {r₁ r₂ : LazyCommitted wDataVars → Columns → OracleComp LSpec Bool}
    (hc : ∀ masks, REq (c₁ masks) (c₂ masks))
    (hp : ∀ committed q value, REq (p₁ committed q value) (p₂ committed q value))
    (hr : ∀ committed cols, OEq (r₁ committed cols) (r₂ committed cols)) :
    OEq (gameWith start c₁ p₁ r₁) (gameWith start c₂ p₂ r₂) := by
  unfold gameWith
  refine OEq.bind (REq.refl _) fun st ↦ ?_
  rcases st with ⟨statement, witness, decide⟩
  refine OEq.bind (REq.refl _) fun x ↦ ?_
  rcases x with ⟨index, cols⟩
  refine OEq.bind (REq.refl _) fun masks ↦ ?_
  refine OEq.bind (hc masks) fun made ↦ ?_
  refine OEq.bind (REq.refl _) fun a ↦ ?_
  rcases a with ⟨alpha, ch⟩
  refine OEq.bind (REq.refl _) fun tm ↦ ?_
  refine OEq.bind (REq.refl _) fun m ↦ ?_
  rcases m with _ | tc
  · exact hr _ _
  · refine OEq.bind (REq.refl _) fun y ↦ ?_
    rcases y with ⟨rev, r⟩
    refine OEq.bind (hp _ _ _) fun z ↦ ?_
    rcases z with ⟨wO, h⟩
    refine OEq.bind (REq.refl _) fun iO ↦ ?_
    refine OEq.bind (REq.refl _) fun tO ↦ ?_
    exact OEq.refl _

end Runs

/-! ## The boundary -/

/-- A game in the random-oracle model from the first state is its run's value. -/
theorem runRom_eq_runS {α : Type} (X : OracleComp LSpec α) :
    runRom (simulateQ (lazyImpl plainBase) X) =
      (fun z ↦ z.1.1) <$> runS X (Common.SimState.init Common.KState320.zero) ∅ := by
  simp [runRom, runS, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **The end of `W`'s hybrids is the start of `T`'s**, after any first phase: `hybW2With` and `hybT1With` output
`true` with the same probability. -/
theorem boundary_eq_with (start : OracleComp ESpec Start) :
    Pr{let b ← hybW2With start}[b = true] = Pr{let b ← hybT1With start}[b = true] := by
  have h := gameWith_oeq start
    (c₁ := fun masks ↦ embedE (lazyCommit envOps (fakePick wZkLayout wDataVars) Spec.Frame.logInvRate masks))
    (c₂ := fun masks ↦ lazyCommit lazyOps (fakePick wZkLayout wDataVars) Spec.Frame.logInvRate masks)
    (p₁ := fun committed p value ↦ embedE (lazyProve wZkLayout envOps (fakePick wZkLayout wDataVars)
          Spec.Frame.logInvRate committed p value))
    (p₂ := fun committed p value ↦ lazyProve wZkLayout lazyOps (fakePick wZkLayout wDataVars)
          Spec.Frame.logInvRate committed p value)
    (r₁ := fun _ _ ↦ pure false)
    (r₂ := fun committed cols ↦ lazyProve wZkLayout lazyOps (fakePick wZkLayout wDataVars)
          Spec.Frame.logInvRate committed default (wZkLayout.value (wDataOf cols) default) >>=
            fun _ ↦ pure false)
    (fun masks ↦ by
      rw [← toE_lazyCommit]
      exact REq.toE _)
    (fun committed p value ↦ by
      rw [← toE_lazyProve (L := wZkLayout)]
      exact REq.toE _)
    (fun _ _ ↦ (OEq.then_false _).symm)
  have hW : hybW2With start = (fun z ↦ z.1.1) <$> runS (gameWith start
      (fun masks ↦ lazyCommit lazyOps (fakePick wZkLayout wDataVars) Spec.Frame.logInvRate masks)
      (fun committed p value ↦ lazyProve wZkLayout lazyOps (fakePick wZkLayout wDataVars)
          Spec.Frame.logInvRate committed p value)
      (fun committed cols ↦ lazyProve wZkLayout lazyOps (fakePick wZkLayout wDataVars)
          Spec.Frame.logInvRate committed default (wZkLayout.value (wDataOf cols) default) >>=
            fun _ ↦ pure false)) (Common.SimState.init Common.KState320.zero) ∅ := by
    show runRom (simulateQ (lazyImpl plainBase)
      (lazyGame (fun n _ ↦ fakePick wZkLayout n) (envWWith start))) = _
    rw [@lazyGame_envW start, runRom_eq_runS]
  have hT : hybT1With start = (fun z ↦ z.1.1) <$> runS (gameWith start
      (fun masks ↦ embedE (lazyCommit envOps (fakePick wZkLayout wDataVars) Spec.Frame.logInvRate masks))
      (fun committed p value ↦ embedE (lazyProve wZkLayout envOps (fakePick wZkLayout wDataVars)
          Spec.Frame.logInvRate committed p value))
      (fun _ _ ↦ pure false)) (Common.SimState.init Common.KState320.zero) ∅ := by
    show runRom (simulateQ (lazyImpl plainBase) (realGameE (envTWith start))) = _
    rw [@realGameE_envT start, runRom_eq_runS]
  rw [hW, hT]
  exact (prEvent_eq_of_relTriple_eqRel (relTriple_map (h _ _)) fun b ↦ b = true).symm

end Membership.Zk.Compose

end
