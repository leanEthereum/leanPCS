module

public import LeanPcs.Zk.Masked.Instance
public import LeanPcs.Zk.Simulator

/-!
# The simulator of leanPCS's zero knowledge

The simulator `zkSimulator` of `Security.LeanPcs.ZeroKnowledge` is the Merkle-lazy world of the masked
layouts' chain (`LeanPcs.Zk.Masked`) in leanPCS's layout (`leanPcsLayout`) on the simulator's table
(`fakePick`), which does not read the data. Its state holds the
indifferentiability simulator's state, the cache of the two random oracles `H` and `F`, and the
commitment it made: the masks and the levels of the planted tree of level `0`.

* `answer` answers a call of `π` or `π⁻¹` as the Merkle-lazy world does (`lazyImpl plainBase`): by
  the indifferentiability simulator over `H` and `F`, lazily sampled.
* `commit` draws the masks and makes the Merkle-lazy commitment (`lazyCommit`) to zero data: the
  root of a planted tree with the value of the masks' table at the out-of-domain point. If every
  masks is refused it gives the commitment that stands for none.
* `prove` is the Merkle-lazy opening (`lazyProve`) of a table with the claimed value at the point
  and the committed value at the out-of-domain point. It stops at the first fold challenge of
  level `0` in `K`, where it returns no proof: the prover's script and the verifier's program end
  there (`stopScript`, `stopInK`).

Each step is a computation of VCVio's coins, read as one of the statement's coins
(`Security.Rpm.Coins.ofProbComp`). The ideal world is the Merkle-lazy world on the simulator's table that
goes on when no commitment is made, with the distinguisher as its environment (`envOf`,
`IdealEq`).
-/

@[expose] public section

open Security

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs.Zk

open Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol Spec.Verifier LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile Spec.Verifier.Compile
open Masked (ZkLayout leanPcsLayout envOf)

/-- **The simulator's state**: the indifferentiability simulator's state, the cache of the two
random oracles, and the commitment made, with the number of variables of its data. -/
structure SimWorld where
  sim : RomSim
  cache : RomCache
  committed : Option ((n : Nat) × LazyCommitted n)

/-- The simulator's first state: no edge, no answer, no commitment. -/
noncomputable def SimWorld.start : SimWorld :=
  ⟨Common.SimState.init Common.KState320.zero, ∅, none⟩

/-- **A computation of the Merkle-lazy game run from a state of the simulator**, in the two-oracle
random-oracle model. -/
noncomputable def SimWorld.run {α : Type} (world : SimWorld) (x : OracleComp LSpec α) :
    ProbComp (α × SimWorld) :=
  (fun r ↦ (r.1.1, { world with sim := r.1.2, cache := r.2 })) <$>
    ((simulateQ (lazyImpl plainBase) x).run world.sim).run world.cache

/-- **The simulator's commitment** to data of `2^n` words: the masks, then the Merkle-lazy
commitment to zero data, or the commitment that stands for none. -/
noncomputable def simCommit (n logInvRate : Nat) : OracleComp LSpec (LazyCommitted n) := do
  let masks ← Masked.lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (n + 2))))
  let made ← Masked.lazyCommit Masked.lazyOps (Masked.fakePick leanPcsLayout n) logInvRate masks
  pure (made.getD (LazyCommitted.none n))

/-- **The simulator's opening** from the commitment it made: the Merkle-lazy opening on the
simulator's table, which stops at the first fold challenge of level `0` in `K` and returns no
proof there; none without a commitment to data of `2^n` words. -/
noncomputable def simProve (made : Option ((n : Nat) × LazyCommitted n)) (n logInvRate : Nat)
    (p : Vector E n) (value : E) : OracleComp LSpec (Option Proof) :=
  match made with
  | some ⟨n', committed⟩ =>
    if h : n' = n then
      Prod.fst <$> Masked.lazyProve leanPcsLayout Masked.lazyOps (Masked.fakePick leanPcsLayout n) logInvRate
          (h ▸ committed) p value
    else pure none
  | none => pure none

/-- **The simulator of leanPCS's zero knowledge.** Its opening stops at the first fold challenge
of level `0` in `K` and returns no proof there (`simProve`). Reducible, so that its state is
`SimWorld` to `simp`. -/
@[reducible] noncomputable def zkSimulator : Simulator where
  State := SimWorld
  start := SimWorld.start
  answer world q := Rpm.Coins.ofProbComp (world.run (Masked.askL (.permutation q)))
  commit world n logInvRate := Rpm.Coins.ofProbComp
    ((fun r ↦ (r.1.commitment, { r.2 with committed := some ⟨n, r.1⟩ })) <$>
      world.run (simCommit n logInvRate))
  prove world n logInvRate _ p value := Rpm.Coins.ofProbComp
    (world.run (simProve world.committed n logInvRate p value))

/-- **The ideal world is the Merkle-lazy world on the simulator's table** that goes on when no
commitment is made: they output `true` with the same probability. -/
def IdealEq : Prop :=
  ∀ distinguisher : ZeroKnowledgeDistinguisher,
    ENNReal.ofReal (Rpm.Pr (idealWorld zkSimulator distinguisher) (· = true)) =
      Pr{let b ← Masked.lazyWorld true (fun n _ ↦ Masked.fakePick leanPcsLayout n) (envOf distinguisher)}[b = true]

/-! ## The game's computations on the simulator's states -/

/-- A state with another commitment. -/
def SimWorld.withCommitted (world : SimWorld) (made : Option ((n : Nat) × LazyCommitted n)) :
    SimWorld :=
  { world with committed := made }

theorem SimWorld.run_pure {α : Type} (world : SimWorld) (a : α) :
    world.run (pure a : OracleComp LSpec α) = pure (a, world) := by
  simp only [SimWorld.run, simulateQ_pure, StateT.run_pure, map_pure]

theorem SimWorld.run_bind {α β : Type} (world : SimWorld) (x : OracleComp LSpec α)
    (f : α → OracleComp LSpec β) :
    world.run (x >>= f) = world.run x >>= fun r ↦ r.2.run (f r.1) := by
  simp only [SimWorld.run, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

/-- A computation of the game reads and writes the commitment of no state. -/
theorem SimWorld.run_withCommitted {α : Type} (world : SimWorld)
    (made : Option ((n : Nat) × LazyCommitted n)) (x : OracleComp LSpec α) :
    (world.withCommitted made).run x =
      (fun r ↦ (r.1, r.2.withCommitted made)) <$> world.run x := by
  simp only [SimWorld.run, SimWorld.withCommitted, Functor.map_map]

/-- **A computation of the Merkle-lazy game on the simulator's states.** -/
noncomputable def gameRun {α : Type} (x : OracleComp LSpec α) : StateT SimWorld ProbComp α :=
  fun world ↦ world.run x

theorem gameRun_pure {α : Type} (a : α) : gameRun (pure a : OracleComp LSpec α) = pure a :=
  funext fun world ↦ world.run_pure a

theorem gameRun_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    gameRun (x >>= f) = gameRun x >>= fun a ↦ gameRun (f a) :=
  funext fun world ↦ world.run_bind x f

/-- **The simulator answers a query of the model as the game's run does.** -/
theorem liftState_handle (q : Rpm.Query) :
    Rpm.liftState (zkSimulator.handle q) = gameRun (Masked.askL q) := by
  funext world
  rcases q with n | p
  · show (StateT.lift (Rpm.coin n) world : Rpm.Coins _).toProbComp = world.run (Masked.askL (.coin n))
    rw [SimWorld.run, Masked.simulateQ_coin_run, Functor.map_map]
    simp [StateT.lift, Rpm.Coins.toProbComp, Rpm.coin, Rpm.Free.ask, map_eq_bind_pure_comp]
  · exact Rpm.Coins.toProbComp_ofProbComp _

/-- The simulator runs a computation of the distinguisher as the game's run does. -/
theorem liftState_interp_handle {α : Type} (c : Rpm.Comp α) :
    Rpm.liftState (c.interp zkSimulator.handle) = gameRun (Masked.lazyOps.lift c) := by
  rw [Rpm.Free.map_interp _ (fun x ↦ Rpm.liftState x) Rpm.liftState_pure Rpm.liftState_bind]
  simp only [Masked.lazyOps]
  rw [Rpm.Free.map_interp (m := OracleComp LSpec) Masked.askL (fun x ↦ gameRun x) gameRun_pure
    gameRun_bind]
  exact congrArg (fun h ↦ c.interp h) (funext liftState_handle)

/-! ## The ideal world, its steps on the simulator's states -/

/-- The simulator's commitment on its states. -/
noncomputable def commitStep (n logInvRate : Nat) : StateT SimWorld ProbComp Commitment :=
  fun world ↦ (fun r ↦ (r.1.commitment, r.2.withCommitted (some ⟨n, r.1⟩))) <$>
    world.run (simCommit n logInvRate)

/-- The simulator's opening on its states. -/
noncomputable def proveStep (n logInvRate : Nat) (p : Vector E n) (value : E) :
    StateT SimWorld ProbComp (Option Proof) :=
  fun world ↦ world.run (simProve world.committed n logInvRate p value)

/-- What the ideal world does after the commitment, on the simulator's states. -/
noncomputable def idealTail (choice : ZeroKnowledgeChoice) (commitment : Commitment) :
    StateT SimWorld ProbComp Bool := do
  let pd ← gameRun (Masked.lazyOps.lift (choice.choosePoint commitment))
  let proof ← proveStep choice.n choice.logInvRate pd.1
    (multilinearEval (choice.data.toList.map ofK) pd.1.toList)
  gameRun (Masked.lazyOps.lift (pd.2 proof))

/-- **The ideal world on the simulator's states**, in VCVio. -/
noncomputable def idealSteps (distinguisher : ZeroKnowledgeDistinguisher) :
    StateT SimWorld ProbComp Bool := do
  let choice ← gameRun (Masked.lazyOps.lift distinguisher)
  if ZkValid choice.n choice.logInvRate then
    let commitment ← commitStep choice.n choice.logInvRate
    idealTail choice commitment
  else pure false

/-- The statement's ideal world, read in VCVio, is `idealSteps` from the simulator's first
state. -/
theorem idealWorld_toProbComp (distinguisher : ZeroKnowledgeDistinguisher) :
    (idealWorld zkSimulator distinguisher).toProbComp =
      Prod.fst <$> (idealSteps distinguisher).run SimWorld.start := by
  have hrun : ∀ x : StateT SimWorld Rpm.Coins Bool,
      (x.run' SimWorld.start).toProbComp = Prod.fst <$> (Rpm.liftState x).run SimWorld.start :=
    fun x ↦ by rw [StateT.run'_eq, Rpm.Coins.toProbComp_map]; rfl
  unfold idealWorld
  rw [hrun]
  refine congrArg (fun z : StateT SimWorld ProbComp Bool ↦ Prod.fst <$> z.run SimWorld.start) ?_
  rw [Rpm.liftState_bind, liftState_interp_handle, idealSteps]
  refine bind_congr fun choice ↦ ?_
  by_cases hvalid : ZkValid choice.n choice.logInvRate
  · simp only [hvalid, ↓reduceIte]
    rw [Rpm.liftState_bind]
    refine congrArg₂ (· >>= ·) ?_ (funext fun commitment ↦ ?_)
    · funext world
      exact Rpm.Coins.toProbComp_ofProbComp _
    · rw [Rpm.liftState_bind, liftState_interp_handle, idealTail]
      refine bind_congr fun pd ↦ ?_
      obtain ⟨p, decide⟩ := pd
      rw [Rpm.liftState_bind]
      refine congrArg₂ (· >>= ·) ?_ (funext fun proof ↦ liftState_interp_handle _)
      funext world
      exact Rpm.Coins.toProbComp_ofProbComp _
  · simp only [hvalid, ↓reduceIte]
    rfl

/-! ## The Merkle-lazy game on the simulator's table -/

/-- What the Merkle-lazy game on the simulator's table does after the commitment. -/
noncomputable def gameTail (choice : ZeroKnowledgeChoice) (committed : LazyCommitted choice.n) :
    OracleComp LSpec Bool := do
  let pd ← Masked.lazyOps.lift (choice.choosePoint committed.commitment)
  let proof ← Prod.fst <$> Masked.lazyProve leanPcsLayout Masked.lazyOps (Masked.fakePick leanPcsLayout choice.n)
      choice.logInvRate committed pd.1
    (multilinearEval (choice.data.toList.map ofK) pd.1.toList)
  Masked.lazyOps.lift (pd.2 proof)

/-- **The Merkle-lazy game on the simulator's table that goes on when no commitment is made**,
by the simulator's commitment. -/
theorem lazyGame_fake (distinguisher : ZeroKnowledgeDistinguisher) :
    Masked.lazyGame true (fun n _ ↦ Masked.fakePick leanPcsLayout n) (envOf distinguisher) =
      (do
        let choice ← Masked.lazyOps.lift distinguisher
        if ZkValid choice.n choice.logInvRate then
          let committed ← simCommit choice.n choice.logInvRate
          gameTail choice committed
        else pure false) := by
  have hvalid_iff : ∀ n logInvRate, leanPcsLayout.Valid n logInvRate ↔ ZkValid n logInvRate :=
    fun _ _ ↦ Iff.rfl
  have hvalue : ∀ {n : Nat} (data : Vector K (leanPcsLayout.dataLen n)) (p : Vector E n),
      leanPcsLayout.value data p = multilinearEval (data.toList.map ofK) p.toList := fun _ _ ↦ rfl
  simp only [Masked.lazyGame, Masked.lazyWorldWith, envOf, Masked.lazyOps_env, Masked.embedE_map,
    Masked.embedE_liftE, bind_map_left, hvalid_iff, hvalue]
  refine bind_congr fun choice ↦ ?_
  by_cases hvalid : ZkValid choice.n choice.logInvRate
  · simp only [hvalid, ↓reduceIte, simCommit, gameTail, bind_assoc, pure_bind, bind_map_left]
  · simp only [hvalid, ↓reduceIte]

/-- **The ideal world's tail is the game's**, from a state that holds the commitment, which the
game's run keeps. -/
theorem idealTail_run (choice : ZeroKnowledgeChoice) (committed : LazyCommitted choice.n)
    (world : SimWorld) :
    (idealTail choice committed.commitment).run
        (world.withCommitted (some ⟨choice.n, committed⟩)) =
      (fun r ↦ (r.1, r.2.withCommitted (some ⟨choice.n, committed⟩))) <$>
        world.run (gameTail choice committed) := by
  have hprove : ∀ (p : Vector E choice.n) (value : E) (w : SimWorld),
      (proveStep choice.n choice.logInvRate p value).run
          (w.withCommitted (some ⟨choice.n, committed⟩)) =
        (fun r ↦ (r.1, r.2.withCommitted (some ⟨choice.n, committed⟩))) <$>
          w.run (Prod.fst <$> Masked.lazyProve leanPcsLayout Masked.lazyOps (Masked.fakePick leanPcsLayout choice.n)
              choice.logInvRate committed p
            value) := fun p value w ↦ by
    show (w.withCommitted _).run (simProve (some ⟨choice.n, committed⟩) choice.n choice.logInvRate
      p value) = _
    rw [SimWorld.run_withCommitted]
    simp only [simProve, ↓reduceDIte]
  simp only [idealTail, gameTail, StateT.run_bind, SimWorld.run_bind, map_bind]
  show (world.withCommitted _).run _ >>= _ = _
  rw [SimWorld.run_withCommitted, bind_map_left]
  refine bind_congr fun r ↦ ?_
  rw [hprove, bind_map_left]
  refine bind_congr fun r' ↦ ?_
  exact SimWorld.run_withCommitted _ _ _

/-- **The ideal world on the simulator's states gives the game's bit**, from every state. -/
theorem idealSteps_run (distinguisher : ZeroKnowledgeDistinguisher) (world : SimWorld) :
    Prod.fst <$> (idealSteps distinguisher).run world =
      Prod.fst <$> world.run
          (Masked.lazyGame true (fun n _ ↦ Masked.fakePick leanPcsLayout n) (envOf distinguisher)) := by
  rw [lazyGame_fake, idealSteps, StateT.run_bind, SimWorld.run_bind, map_bind, map_bind]
  refine bind_congr fun r ↦ ?_
  by_cases hvalid : ZkValid r.1.n r.1.logInvRate
  · simp only [hvalid, ↓reduceIte, StateT.run_bind, SimWorld.run_bind, map_bind]
    rw [show (commitStep r.1.n r.1.logInvRate).run r.2 =
      (fun z ↦ (z.1.commitment, z.2.withCommitted (some ⟨r.1.n, z.1⟩))) <$>
        r.2.run (simCommit r.1.n r.1.logInvRate) from rfl, bind_map_left]
    refine bind_congr fun r' ↦ ?_
    rw [idealTail_run, Functor.map_map]
  · simp only [hvalid, ↓reduceIte, StateT.run_pure, SimWorld.run_pure, map_pure]

/-- **The ideal world is the Merkle-lazy world on the simulator's table** (`IdealEq`). -/
theorem ideal_eq : IdealEq := by
  intro distinguisher
  have h : (idealWorld zkSimulator distinguisher).toProbComp =
      Masked.lazyWorld true (fun n _ ↦ Masked.fakePick leanPcsLayout n) (envOf distinguisher) := by
    rw [idealWorld_toProbComp, idealSteps_run, Masked.lazyWorld, runRom, SimWorld.run]
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
    rfl
  rw [← h, Rpm.prEvent_toProbComp]

end LeanPcs.Zk

end
