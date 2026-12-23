-- New here: membership's simulator, the end of the hybrids with the witness's reads replaced.
module

public import Membership.Zk.Compose.End.Games

/-!
# Membership's simulator

`fakeProof`: the proof `hybT2` makes (`W` and `T` simulated, Merkle-lazy on the simulator's tables), with what it
still reads of the witness replaced:

* the revealed values `X, C, S` are uniform elements of `E` (the padding rows make them so, `revealed_uniform`), the
  two others `σ_u(s)`, `σ_v(s)` the index's;
* `W`'s and `T`'s openings claim the verifier's values (`claims.witness.value`, `claims.copy.value`), which are the
  data's at the honest run's points;
* the proof is made whatever `T`'s data (`tableData`), which the simulator cannot compute.

No padding, no column, no `T` data: it reads the statement alone. `simulator`: membership's simulator,
`memSimulator fakeProof` (`Sim.lean`).
-/

@[expose] public section

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

/-- A uniform element of `E`: its three limbs uniform words. -/
def uniformE : Rpm.Coins E := do
  let a ← uniformWord
  let b ← uniformWord
  let c ← uniformWord
  return E.ofLimbs a b c

/-- **The revealed values `σ_u(s)`, `σ_v(s)`**: the index's, the last two of `revealedAt` (which reads no column for
them). -/
def publicRevealed (s : E) : List E := (revealedAt deployedIndex #[] #[] s).drop 3

/-- **The simulator's proof** of a statement, as a computation of the game: the index committed and opened
honestly; `W` and `T` committed and opened Merkle-lazily on the simulator's tables (`fakePick`), the openings at the
verifier's points with the verifier's values; `X, C, S` uniform. -/
noncomputable def fakeProof (statement : Statement) : OracleComp LSpec (Option Proof) := do
  let index ← embedE (Prover.commitH envOps.hash envOps.perm indexShapeD
    (toWords deployedIndex.vars deployedIndex.table))
  let wMasks ← lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
  let wCommitted := (← lazyCommit lazyOps (@fakePick wZkLayout wDataVars) Spec.Frame.logInvRate wMasks).getD
    (LazyCommitted.none wDataVars)
  let (_, ch) ← embedE (alphaE statement (indexComOf index) wCommitted.commitment)
  let tMasks ← lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2))))
  let tCommitted := (← lazyCommit lazyOps (@fakePick tZkLayout tDataVars) Spec.Frame.logInvRate tMasks).getD
    (LazyCommitted.none tDataVars)
  let tCom := tCommitted.commitment
  let (s, _) ← embedE ((ch.absorbAll [(rootHalves (digestBytes tCom.root)).1, (rootHalves (digestBytes tCom.root)).2,
    tCom.oodValue]).sampleWith envOps.perm)
  let xcs ← lazyOps.lift (Rpm.liftCoins (draws 3 uniformE))
  let revealed := xcs ++ publicRevealed s
  let r ← embedE (verifyWith envOps.perm (indexComOf index) statement (streamOf wCommitted.commitment tCom revealed)
    deployedIndex.circuit.logRows)
  let (wO, _) ← @lazyProve wZkLayout _ _ lazyOps _ (@fakePick wZkLayout wDataVars) Spec.Frame.logInvRate wCommitted
    (match r with
      | some (_, claims) => wPointOf claims.witness.point
      | none => default)
    (match r with
      | some (_, claims) => claims.witness.value
      | none => 0)
  let iO ← embedE (indexOpenE index r)
  let (tO, _) ← @lazyProve tZkLayout _ _ lazyOps _ (@fakePick tZkLayout tDataVars) Spec.Frame.logInvRate tCommitted
    (match r with
      | some (_, claims) => tPointOf claims.copy.point
      | none => default)
    (match r with
      | some (_, claims) => claims.copy.value
      | none => 0)
  return proofOfAll index (some ⟨#[], #[]⟩) wCommitted.commitment tCom revealed r wO iO tO

/-- **Membership's simulator**: `fakeProof` on the random oracles' state, every call of `π`, `π⁻¹` answered by the
indifferentiability simulator over them. -/
@[reducible] noncomputable def simulator : Security.Membership.Simulator := memSimulator fakeProof

/-- **The ideal world** of membership's simulator, as a game: `fakeProof`, then the distinguisher. -/
noncomputable def idealGame (statement : Statement) (distinguisher : Security.Membership.Distinguisher) :
    ProbComp Bool :=
  runRom (simulateQ (lazyImpl plainBase) (fakeProof statement >>= fun proof ↦ lazyOps.lift (distinguisher proof)))

/-- The ideal world's probability of `true` is `idealGame`'s. -/
theorem ideal_Pr (statement : Statement) (distinguisher : Security.Membership.Distinguisher) :
    ENNReal.ofReal (Rpm.Pr (Security.Membership.idealWorld simulator statement distinguisher) (· = true)) =
      Pr{let b ← idealGame statement distinguisher}[b = true] :=
  idealWorld_Pr fakeProof statement distinguisher

/-- info: 'Membership.Zk.Compose.ideal_Pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ideal_Pr

end Membership.Zk.Compose

end
