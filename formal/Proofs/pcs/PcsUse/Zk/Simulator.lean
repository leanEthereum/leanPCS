module

public import LeanVM.Pcs.Zk.Simulator
public import PcsUse.Zk.Hybrids

/-!
# The simulator of leanPCS's zero knowledge

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Simulator.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

The simulator `zkSimulator` of `ZeroKnowledge` (`Layout.lean`) is the Merkle-lazy world of `Hybrids.lean`
on the simulator's table (`fakePick`), which does not read the data. Its state holds the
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
(`Rpm.Coins.ofProbComp`). The ideal world is the Merkle-lazy world on the simulator's table that
goes on when no commitment is made (`IdealEq`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

open OracleComp OracleSpec
open scoped ENNReal


namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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
  let masks ← lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (n + 2))))
  let made ← lazyCommit lazyOps (fakePick n) logInvRate masks
  pure (made.getD (LazyCommitted.none n))

/-- **The simulator's opening** from the commitment it made: the Merkle-lazy opening on the
simulator's table, which stops at the first fold challenge of level `0` in `K` and returns no
proof there; none without a commitment to data of `2^n` words. -/
noncomputable def simProve (made : Option ((n : Nat) × LazyCommitted n)) (n logInvRate : Nat)
    (p : Vector E n) (value : E) : OracleComp LSpec (Option Proof) :=
  match made with
  | some ⟨n', committed⟩ =>
    if h : n' = n then
      Prod.fst <$> lazyProve lazyOps (fakePick n) logInvRate (h ▸ committed) p value
    else pure none
  | none => pure none

/-- **The simulator of leanPCS's zero knowledge.** Its opening stops at the first fold challenge
of level `0` in `K` and returns no proof there (`simProve`). Reducible, so that its state is
`SimWorld` to `simp`. -/
@[reducible] noncomputable def zkSimulator : Simulator where
  State := SimWorld
  start := SimWorld.start
  answer world q := Rpm.Coins.ofProbComp (world.run (askL (.permutation q)))
  commit world n logInvRate := Rpm.Coins.ofProbComp
    ((fun r ↦ (r.1.commitment, { r.2 with committed := some ⟨n, r.1⟩ })) <$>
      world.run (simCommit n logInvRate))
  prove world n logInvRate _ p value := Rpm.Coins.ofProbComp
    (world.run (simProve world.committed n logInvRate p value))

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

theorem SimWorld.run_map {α β : Type} (world : SimWorld) (f : α → β) (x : OracleComp LSpec α) :
    world.run (f <$> x) = (fun r ↦ (f r.1, r.2)) <$> world.run x := by
  simp only [SimWorld.run, simulateQ_map, StateT.run_map, Functor.map_map]

/-- A computation of the game reads and writes the commitment of no state. -/
theorem SimWorld.run_withCommitted {α : Type} (world : SimWorld)
    (made : Option ((n : Nat) × LazyCommitted n)) (x : OracleComp LSpec α) :
    (world.withCommitted made).run x =
      (fun r ↦ (r.1, r.2.withCommitted made)) <$> world.run x := by
  simp only [SimWorld.run, SimWorld.withCommitted, Functor.map_map]

/-- A coin of the game in the random-oracle run. -/
theorem simulateQ_coin_run (n : Nat) (σ : RomSim) (cache : RomCache) :
    ((simulateQ (lazyImpl plainBase) (askL (.coin n))).run σ).run cache =
      (fun a ↦ ((a, σ), cache)) <$> ($[0..n] : ProbComp _) := by
  have h : (unifFwdImpl HFS n).run cache =
      (fun x ↦ (x, cache)) <$> ($[0..n] : ProbComp _) := by
    rw [unifFwdImpl, QueryImpl.liftTarget_apply_run]
    rfl
  simp [askL, lazyImpl, plainBase, toRSpec, Common.advImpl2, h]

/-! ## The ideal world, its steps on the simulator's states -/

/-! ## The Merkle-lazy game on the simulator's table -/

end LeanPcs.Zk.Masked

end
