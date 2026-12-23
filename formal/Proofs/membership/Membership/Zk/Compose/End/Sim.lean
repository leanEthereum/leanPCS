-- New here: membership's simulator, a witness-free prover of the Merkle-lazy game run on the random oracles' state.
module

public import PcsUse.Zk.Simulator
public import Security.Membership

/-!
# Membership's simulator

leanPCS's simulator (`LeanPcs.Zk.Masked.zkSimulator`) answers the distinguisher's calls of `π`, `π⁻¹` in the
two-oracle random-oracle model, lazily sampled, by the indifferentiability simulator (`lazyImpl plainBase`), and makes
its commitment and opening as Merkle-lazy computations of the game (`OracleComp LSpec`) on the same state.
Membership's simulator does the same with a whole proof: given a computation of the game that makes a proof from the
statement alone (`fake`), it answers a call as leanPCS's does and makes a proof by running `fake` on its state.

* `MemWorld`: the state, the indifferentiability simulator's state and the two random oracles' cache; `MemWorld.run`
  runs a computation of the game on it.
* `memSimulator fake`: the simulator (`Security.Membership.Simulator`); a call is answered from a simulated proof's
  programming when it reads `H` at a point the proof wrote (`memFromProof`, `hRead`).
* **`idealWorld_toProbComp`**: its ideal world, read in VCVio, is the game `fake statement`, then the distinguisher,
  run in the random-oracle model from the first state (`runRom`).
-/

@[expose] public section

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs.Zk.Masked
open Spec.Membership (Statement Proof)

/-- **The simulator's state**: the indifferentiability simulator's state and the cache of the two random oracles. -/
structure MemWorld where
  sim : RomSim
  cache : RomCache

/-- The first state: no edge, no answer. -/
noncomputable def MemWorld.start : MemWorld := ⟨Common.SimState.init Common.KState320.zero, ∅⟩

/-- **A computation of the game run from a state**, in the two-oracle random-oracle model. -/
noncomputable def MemWorld.run {α : Type} (world : MemWorld) (x : OracleComp LSpec α) : ProbComp (α × MemWorld) :=
  (fun r ↦ (r.1.1, ⟨r.1.2, r.2⟩)) <$> ((simulateQ (lazyImpl plainBase) x).run world.sim).run world.cache

theorem MemWorld.run_pure {α : Type} (world : MemWorld) (a : α) :
    world.run (pure a : OracleComp LSpec α) = pure (a, world) := by
  simp only [MemWorld.run, simulateQ_pure, StateT.run_pure, map_pure]

theorem MemWorld.run_bind {α β : Type} (world : MemWorld) (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    world.run (x >>= f) = world.run x >>= fun r ↦ r.2.run (f r.1) := by
  simp only [MemWorld.run, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

/-- **A computation of the game on the simulator's states.** -/
noncomputable def memRun {α : Type} (x : OracleComp LSpec α) : StateT MemWorld ProbComp α :=
  fun world ↦ world.run x

theorem memRun_pure {α : Type} (a : α) : memRun (pure a : OracleComp LSpec α) = pure a :=
  funext fun world ↦ world.run_pure a

theorem memRun_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    memRun (x >>= f) = memRun x >>= fun a ↦ memRun (f a) :=
  funext fun world ↦ world.run_bind x f

open Classical in
/-- **The message of `H` the indifferentiability simulator reads for `π x`**, in its state `σ` (`x` on lanes): for a
call it has answered, the message its answer's path pads; for a new call at a node rooted at a path that pads a
message with `x`'s block (`Common.simulator2`), that message; none otherwise. -/
noncomputable def hReadAt (σ : RomSim) (x : Common.KState320) : Option Spec.Bytes :=
  match Common.forwardLookup σ.edges x with
  | some y => (σ.chains.find? fun p ↦ decide (p.1 = y)).bind fun p ↦ Common.padding320.unpad p.2
  | none => (Common.chainOf σ.chains x).bind fun p ↦ Common.padding320.unpad (p.2 ++ [Common.blockTo p.1 x])

/-- **The message of `H` read for a call** of `π` or `π⁻¹`: `π⁻¹ y` reads that of the call into `y`. -/
noncomputable def hRead (σ : RomSim) : Rpm.PermutationQuery → Option Spec.Bytes
  | .forward x => hReadAt σ (LeanPcs.state320Equiv x)
  | .inverse y => (Common.inverseLookup σ.edges (LeanPcs.state320Equiv y)).bind (hReadAt σ)

open Classical in
/-- **A call answered from what a simulated proof programmed**: in the state `world`, the call reads `H` at a point
whose answer the proof that took the state from `before` to `after` set or changed. -/
noncomputable def memFromProof (before after world : MemWorld) (q : Rpm.PermutationQuery) : Bool :=
  match hRead world.sim q with
  | some m => decide (after.cache (.inl m) ≠ before.cache (.inl m))
  | none => false

/-- **Membership's simulator** from a computation of the game that proves a statement: a call of `π` or `π⁻¹`
answered by the indifferentiability simulator over the lazily sampled random oracles (`lazyImpl plainBase`), a proof
made by `fake` on the same state. Reducible, so that its state is `MemWorld` to `simp`. -/
@[reducible] noncomputable def memSimulator (fake : Statement → OracleComp LSpec (Option Proof)) :
    Security.Membership.Simulator where
  State := MemWorld
  start := MemWorld.start
  answer world q := Rpm.Coins.ofProbComp (world.run (askL (.permutation q)))
  prove world statement := Rpm.Coins.ofProbComp (world.run (fake statement))
  fromProof := memFromProof

/-- A coin of the game in the random-oracle run (`LeanPcs.Zk.Masked.simulateQ_coin_run`, with no layout). -/
theorem coin_run (n : Nat) (σ : RomSim) (cache : RomCache) :
    ((simulateQ (lazyImpl plainBase) (askL (.coin n))).run σ).run cache =
      (fun a ↦ ((a, σ), cache)) <$> ($[0..n] : ProbComp _) := by
  have h : (unifFwdImpl HFS n).run cache = (fun x ↦ (x, cache)) <$> ($[0..n] : ProbComp _) := by
    rw [unifFwdImpl, QueryImpl.liftTarget_apply_run]
    rfl
  simp [askL, lazyImpl, plainBase, toRSpec, Common.advImpl2, h]

variable (fake : Statement → OracleComp LSpec (Option Proof))

/-- The simulator answers a query of the model as the game's run does. -/
theorem liftState_handle (q : Rpm.Query) :
    Rpm.liftState ((memSimulator fake).handle q) = memRun (askL q) := by
  funext world
  rcases q with n | p
  · show (StateT.lift (Rpm.coin n) world : Rpm.Coins _).toProbComp = world.run (askL (.coin n))
    rw [MemWorld.run, coin_run, Functor.map_map]
    simp [StateT.lift, Rpm.Coins.toProbComp, Rpm.coin, Rpm.Free.ask, map_eq_bind_pure_comp]
  · exact Rpm.Coins.toProbComp_ofProbComp _

/-- The simulator runs a computation of the distinguisher as the game's run does. -/
theorem liftState_interp_handle {α : Type} (c : Rpm.Comp α) :
    Rpm.liftState (c.interp (memSimulator fake).handle) = memRun (lazyOps.lift c) := by
  rw [Rpm.Free.map_interp _ (fun x ↦ Rpm.liftState x) Rpm.liftState_pure Rpm.liftState_bind]
  simp only [lazyOps]
  rw [Rpm.Free.map_interp (m := OracleComp LSpec) askL (fun x ↦ memRun x) memRun_pure memRun_bind]
  exact congrArg (fun h ↦ c.interp h) (funext (liftState_handle fake))

/-- **The ideal world is the game `fake statement`, then the distinguisher**, run in the random-oracle model. -/
theorem idealWorld_toProbComp (statement : Statement) (distinguisher : Security.Membership.Distinguisher) :
    (Security.Membership.idealWorld (memSimulator fake) statement distinguisher).toProbComp =
      runRom (simulateQ (lazyImpl plainBase) (fake statement >>= fun proof ↦ lazyOps.lift (distinguisher proof))) := by
  have hrun : ∀ x : StateT MemWorld Rpm.Coins Bool,
      (x.run' MemWorld.start).toProbComp = Prod.fst <$> (Rpm.liftState x).run MemWorld.start :=
    fun x ↦ by rw [StateT.run'_eq, Rpm.Coins.toProbComp_map]; rfl
  have hD : ∀ proof, Rpm.liftState ((distinguisher proof).interp (memSimulator fake).handle) =
      memRun (lazyOps.lift (distinguisher proof)) := fun proof ↦ liftState_interp_handle fake _
  have hsim : Rpm.liftState ((memSimulator fake).simulate statement) = memRun (fake statement) := by
    funext world
    exact Rpm.Coins.toProbComp_ofProbComp _
  have hall : Rpm.liftState ((memSimulator fake).simulate statement >>= fun proof ↦
      (distinguisher proof).interp (memSimulator fake).handle) =
      memRun (fake statement >>= fun proof ↦ lazyOps.lift (distinguisher proof)) := by
    rw [Rpm.liftState_bind, memRun_bind, hsim]
    exact bind_congr hD
  unfold Security.Membership.idealWorld
  rw [hrun, hall]
  show Prod.fst <$> MemWorld.start.run _ = _
  simp only [MemWorld.run, MemWorld.start, runRom, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **The ideal world's probability of `true`** is the game's. -/
theorem idealWorld_Pr (statement : Statement) (distinguisher : Security.Membership.Distinguisher) :
    ENNReal.ofReal (Rpm.Pr (Security.Membership.idealWorld (memSimulator fake) statement distinguisher) (· = true)) =
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase)
        (fake statement >>= fun proof ↦ lazyOps.lift (distinguisher proof)))}[b = true] := by
  rw [← idealWorld_toProbComp, Rpm.prEvent_toProbComp]

/-- info: 'Membership.Zk.Compose.idealWorld_toProbComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idealWorld_toProbComp

end Membership.Zk.Compose

end
