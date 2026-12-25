module

public import PcsUse.Zk.Step.RunIdealSteps
public import PcsUse.Zk.Step.HashedLe
public import LeanVM.Pcs.Complete.Moves
public import LeanVM.Pcs.Complete.Levels
public import PcsUse.Zk.Step.MerkleWalk
public import PcsUse.Zk.WithHash
public import LeanVM.Pcs.Zk.Stop.Defs
public import LeanVM.Protocol.Compile.SpecRules.Grind
public import LeanVM.Protocol.EndToEnd.Sound.Moves
public import LeanVM.Pcs.Zk.Stop.Program
public import LeanVM.Pcs.Zk.Step.RunIdealOpening

/-!
# The opening from a fresh start

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/RunIdealOpening.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

Step S5 of the run against the ideal opening (`RunIdealSteps.lean`) is
`opening_step_proved` (`RunIdealOpeningStep.lean`), from three steps:

| step | statement | what it says |
| --- | --- | --- |
| S5a | `opening_run_le` | the run in the environment is the driver's run in the oracles (proved) |
| S5b | `driverLeIdeal` | the driver's run against the ideal driver's, on any script (`RunIdealDriver.lean`) |
| S5c | `idealDriver_coins_le_proved` | the ideal driver's challenges of level `0` are the ideal ones (`RunIdealOpeningCoins.lean`) |

**The ideal driver** (`driveIdeal`) answers the script's moves as `driveLazy` does, with no
oracle: a challenge is a uniform draw, a proof of work always finds a nonce and draws the
challenge it leaves, a commitment keeps the height of its tree, and an opening is at the
program's positions.

S5b is the comparison of the two drivers on any script (`DriverLeIdeal`): from a sponge whose
next duplex inputs are new and answered by `F` (`SpFresh`), every answer of the driver is a
fresh uniform state, so the histories of the two runs have one law, but for a failed proof of
work and the coincidences of capacities (`hybridErr`). The opening's case of it is
`opening_le_idealDriver` (`RunIdealDriver.lean`), proved from it: the script first sends the scalar of the fresh start,
which is absorbed with no call, and the program is within a budget of `2^81` calls.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`, `[ZkLayoutM2]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (prodRound grindTries)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The sponge's next inputs -/

/-! ## The ideal driver -/

/-- **The driver against the ideal driver, on any script.** From states of the oracles of size
`N` at which the next duplex inputs of the driver's sponge are new and answered by `F`
(`SpFresh`), for a driver that has not failed, whose sponge holds at most `rateScalars`
waiting scalars (a scalar absorbed by a longer queue is in no lane of the duplex input, so every
nonce of a search would ask `π` at one input), whose program's proofs of work are of at most
`Whir.queryGrindingBits` bits and which is within a budget of `b` calls (`DriverOk`), and a
state that agrees with the driver's for the ideal driver (`Agree`): an event of the history of
the script's moves, or a failed proof of work, is at most as likely in the driver's run in the
oracles as the event in the ideal driver's run, plus `hybridErr N b`.

Its proof, by induction on the script with the driver's state, the oracles' states and the
budget, a move at a time (`driveLazy_send`, `driveLazy_sample`, `driveLazy_grind`,
`driveLazy_commit`, `driveLazy_query_some`, `driveLazy_rows`, `driveLazy_stopped`):

* A duplex call at an input that is `FreshF` is answered by a uniform state (`simStep_fresh`,
  `FreshF.freshAt`), `F`'s. After it every input with the last nine lanes of the answer is
  `FreshF` (`FreshAll`), unless one of the at most `N + b` edges or answers of `F` has those
  lanes, or the answer is not rooted and an older rooted state has its capacity
  (`prEvent_cap_eq`); where the answer is rooted, it is the first rooted state of its capacity,
  and an input that keeps its last rate lane pads no message, the last byte of the block being
  zero (`Common.tagPadBytes`), so `simKey` is `F`'s (`simKey_of_unpad_none`).
* Calls of `H` and programmed points keep `FreshF`. A scalar absorbed with none waiting turns
  `FreshAll` into `FreshStartAt` at it, and later scalars keep it.
* A challenge: `challengeOf` of a uniform state is uniform on `E` (`Rom.sum_challengeOf_div`),
  as the ideal driver's draw.
* A proof of work (`findNonceBelow`, `searchM`): the inputs of the nonces are distinct and `FreshF`,
  and stay so after a try unless its answer has their capacity; a try passes with probability
  `2^-bits`, lane `3` of a uniform state (`Rom.avg_missProb_eq`); the challenge of the passing
  answer is uniform given lane `3`, as the ideal driver's draw; none of `grindTries` tries
  passes with probability at most `missProb 17 ^ grindTries ≤ 2^-320`
  (`Rom.missProb_pow_four_le`). The nonce found is asked again at edges (`simStep_hit`).
* The budget: `interp_cost`, `step`; each call adds at most one edge, one answer of `F` and one
  rooted state. -/
def DriverLeIdeal : Prop :=
  ∀ (N b : Nat) (c : Rpm.Free (Move Word) Move.Answer Unit) (d d' : LazyDriver (List E))
    (s : RomSim) (cch : RomCache) (Ev : History → Prop),
    Agree d d' → d.failed = false → d.sponge.pending.length ≤ rateScalars →
    Sized3 N s cch → SpFresh s cch d.sponge →
    (d.stopped = true ∨ LeanVM.Protocol.EndToEnd.Sound.Moves (· ≤ Whir.queryGrindingBits) True
      (fun _ ↦ True) (fun _ ↦ False) d.program) →
    DriverOk b d →
    Pr{let w ← runS ((c.interp (driveLazy lazyOps grindTries fun _ ↦ (0, []))).run d) s cch}[
        Ev w.1.1.2.heard ∨ w.1.1.2.failed = true] ≤
      Pr{let w ← (c.interp (driveIdeal fun _ ↦ (0, []))).run d'}[Ev w.2.heard] +
        ENNReal.ofReal (hybridErr N b)

/-! ## The steps -/

omit [ZkLayoutFacts] [ZkLayoutM2] in
/-- **Every move joins the history with its answer.** -/
theorem driveLazy_heard {A : Type} (fuel : Nat) (fallback : History → Nat × List Nat)
    (q : Move Word) (d : LazyDriver A) :
    ∀ r ∈ support ((driveLazy lazyOps fuel fallback q).run d),
      r.2.heard = d.heard ++ [⟨q, r.1⟩] := by
  cases q with
  | send x =>
    simp only [driveLazy, StateT.run]
    split
    · exact forall_support_bind fun _ ↦ forall_support_pure rfl
    · exact forall_support_pure rfl
  | sample =>
    simp only [driveLazy, StateT.run]
    split
    · exact forall_support_bind fun _ ↦ forall_support_pure rfl
    · exact forall_support_pure rfl
  | grind =>
    simp only [driveLazy, StateT.run]
    split
    · refine forall_support_bind fun o ↦ ?_
      cases o with
      | none => exact forall_support_pure rfl
      | some n => exact forall_support_bind fun _ ↦ forall_support_pure rfl
    · exact forall_support_pure rfl
  | commit word =>
    simp only [driveLazy, StateT.run]
    split
    · exact forall_support_bind fun _ ↦ forall_support_bind fun _ ↦
        forall_support_bind fun _ ↦ forall_support_pure rfl
    · exact forall_support_pure rfl
  | query =>
    simp only [driveLazy, StateT.run]
    split
    · split
      · exact forall_support_pure rfl
      · exact forall_support_pure rfl
    · exact forall_support_pure rfl
  | rows opened =>
    simp only [driveLazy, StateT.run]
    split
    · split
      · exact forall_support_pure rfl
      · split
        · exact forall_support_bind fun _ ↦ forall_support_pure rfl
        · exact forall_support_pure rfl
    · exact forall_support_pure rfl

omit [ZkLayoutFacts] in
/-- **The script's move of the environment is the driver's move in the oracles**, the game's own
state keeping all but the driver's. -/
theorem gameEnv_iop_run (choice : EnvChoice) (q : Move Word) (st : GState choice.n) :
    (gameEnv plainBase choice (.iop q)).run st =
      (fun w ↦ (w.1.1.1, ({ st.1 with driver := w.1.1.2 }, (w.1.2, w.2)))) <$>
        runS ((driveLazy lazyOps grindTries (fun _ ↦ (0, [])) q).run st.1.driver) st.2.1
          st.2.2 := by
  rw [gameEnv, inRomS_run, inRom_run, Functor.map_map]
  show _ <$> runS ((fun y ↦ (y.1, { st.1 with driver := y.2 })) <$>
    (driveLazy lazyOps grindTries (fun _ ↦ (0, [])) q).run st.1.driver) st.2.1 st.2.2 = _
  rw [runS_map, Functor.map_map]

omit [ZkLayoutFacts] in
/-- **The run of a script in the environment is the driver's run in the oracles**: an event of
the history of the driver, which is its history at the start and then the script's moves, and
of whether a proof of work failed. -/
theorem opening_run_le {choice : EnvChoice}
    (c : Rpm.Free (Move Word) Move.Answer Unit) (st : GState choice.n)
    (Ev : History → Bool → Prop) :
    Pr{let b ← (fun y ↦ Ev (st.1.driver.heard ++ iopPart y.1.transcript)
          (Rpm.Free.Trace.finalState st y.1).1.driver.failed) <$>
        (iopMoves c).runTrace (gameEnv plainBase choice) st}[b] ≤
      Pr{let w ← runS ((c.interp (driveLazy lazyOps grindTries fun _ ↦ (0, []))).run st.1.driver)
          st.2.1 st.2.2}[Ev w.1.1.2.heard w.1.1.2.failed] := by
  induction c generalizing st with
  | pure a =>
    refine le_of_eq ?_
    rw [iopMoves, Rpm.Free.runTrace_pure, map_pure, Rpm.Free.interp_pure, StateT.run_pure, runS_pure]
    show Pr{let b ← (pure (Ev (st.1.driver.heard ++ []) st.1.driver.failed) : ProbComp Prop)}[b] = _
    rw [List.append_nil]
    simp
  | query q k ih =>
    rw [iopMoves, Rpm.Free.runTrace_query, map_bind, gameEnv_iop_run, bind_map_left,
      Rpm.Free.interp_query, StateT.run_bind, runS_bind]
    simp only [Functor.map_map]
    refine prEvent_bind_mono_support _ _ _ _ fun w hw ↦ ?_
    have hheard := driveLazy_heard grindTries (fun _ ↦ (0, [])) q st.1.driver w.1.1
      (mem_support_of_runS _ _ _ w hw)
    refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
      (ih w.1.1.1 ({ st.1 with driver := w.1.1.2 }, (w.1.2, w.2)))
    have hy' : Ev (st.1.driver.heard ++ ⟨q, w.1.1.1⟩ :: iopPart y.1.transcript)
        (Rpm.Free.Trace.finalState
          (({ st.1 with driver := w.1.1.2 }, (w.1.2, w.2)) : GState choice.n) y.1).1.driver.failed :=
      hy
    show Ev (w.1.1.2.heard ++ iopPart y.1.transcript) _
    rw [hheard, List.append_assoc]
    exact hy'

/-- **A scalar sent to a sponge with none waiting is absorbed with no call.** -/
theorem driveLazy_send_first {A : Type} (fuel : Nat) (fallback : History → Nat × List Nat)
    (x : E) (k' : E → VerifierProgram A) (state : KeccakState) (trees : List (Tree × Nat))
    (front back : Bytes) (heard : History) :
    (driveLazy lazyOps fuel fallback (.send x)).run
        ⟨.read k', ⟨state, [], none⟩, trees, front, back, heard, false, false, false⟩ =
      (pure ((), LazyDriver.hear ⟨k' x, ⟨state, [(x, dsObserve)], none⟩, trees,
          front ++ x.toBytes, back, heard, false, false, false⟩ (.send x) ()) :
        OracleComp LSpec (Move.Answer (Move.send x : Move Word) × LazyDriver A)) := by
  rw [driveLazy_send]
  simp [absorb, rateScalars]

-- The bound's constants are powers of two past the default exponent threshold (256).

end LeanPcs.Zk.Masked

end
