module

public import VerifierCircuit.Proof.FinishUTopologyAnnounced
public import VerifierCircuit.Proof.FinishUTopologyPlacementsNew
public import VerifierCircuit.Proof.FinishUTopologyBusBalance
public import VerifierCircuit.Proof.FinishUTopologyTable
public import VerifierCircuit.Proof.FinishUTopologyKeccak
public import VerifierCircuit.Proof.FinishWhirUTopologyLast
public import Spec.VerifierCircuit.Universal.Walk
import Batteries.Control.Lemmas

/-! # Topology of the walk of a range

Two runs of the walk of a range from transcripts with the same sponge, front words and units record one topology for
any hints (`walkU_topology`). They end with the same sponge, front words and units, the same bytecode claim and
openings that agree up to the values of the one-hots of their ladders (`walkU_geometry`, the twin of
`walk_geometry`). The sizes of the two classes agree up to their hint values, so each phase reads them through
their erased forms.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout)

/-- A pair of runs keeps a fact of each run of its left program. -/
theorem WalkPairU.returns {α β : Type} {f : Walk α} {g : Walk β} {R : α → β → Prop} {P : α → Prop}
    (h : WalkPairU f g R) (left : WalkReturns f P) : WalkPairU f g (fun a b => R a b ∧ P a) :=
  ⟨fun st _ _ _ _ _ _ top run run' =>
    let ⟨top', r, tr⟩ := h.run st top run run'
    ⟨top', ⟨r, left.run run⟩, tr⟩⟩

/-- The OOD sample at two stacks that agree up to their values records one topology for any hints, and its weight
program records a topology that the hints do not change. -/
theorem readOodU_topology {a b : OneHot} (h : Erase.oneHot a = Erase.oneHot b) :
    WalkPairU (Universal.readOod a) (Universal.readOod b) (fun c d => c = d ∧ ∀ x, FixedBuild (c.1 x)) := by
  unfold Universal.readOod
  rw [OneHot.mask_like h]
  refine (WalkPairU.liftEq (mask_topology b)).bindEq fun m => ?_
  refine (WalkPairU.mapListEq m fun sel =>
    switched_pairU sel _ sampleU_topology fun v => Mux.val_topology v sel _).bindEq fun z => ?_
  exact (scalar_topology.toU KeepsUnits.nextScalar).bindEq fun _ => StatePair.pure ⟨rfl, eqEval_topology z⟩

/-- The ring switch does not read the value of the height one-hot. -/
theorem ringSwitch_erase (pt s : List Val) (height : OneHot) :
    Universal.ringSwitch pt s (Erase.oneHot height) = Universal.ringSwitch pt s height := rfl

/-- The ring switch at two heights that agree up to their values records one topology for any hints, and its weight
program records a topology that the hints do not change. -/
theorem ringSwitchU_pair (pt s : List Val) {a b : OneHot} (h : Erase.oneHot a = Erase.oneHot b) :
    WalkPairU (Universal.ringSwitch pt s a) (Universal.ringSwitch pt s b)
      (fun c d => c = d ∧ ∀ x, FixedBuild (c.2 x)) := by
  rw [← ringSwitch_erase pt s a, h, ringSwitch_erase]
  have keeps : KeepsUnits (Universal.ringSwitch pt s b) := by
    unfold Universal.ringSwitch
    exact (KeepsUnits.samples _).bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
      KeepsUnits.pure _
  exact ((ringSwitchU_topology pt s b).toU keeps).returns ((ringSwitchU_good pt s b).imp fun _ h x => (h x).1)

private theorem claimsU_topology (out input : List Val) :
    WalkPairU (keccakClaims out input) (keccakClaims out input) Eq := by
  unfold keccakClaims
  exact ((samples_topology _).toU (KeepsUnits.samples _)).bindEq fun _ =>
    (WalkPairU.liftEq (kernel_topology _)).bindEq fun _ =>
    (WalkPairU.liftEq (keccakWindows_topology ..)).bindEq fun _ => (WalkPairU.liftEq (dot_topology ..)).bindEq
    fun _ => (WalkPairU.liftEq (dot_topology ..)).bindEq fun _ => StatePair.pure rfl

private def exposeU (v : Val) : Walk Ext := do
  let limbs ← v.limbs
  for w in limbs do Word.expose w
  return limbs

private theorem exposeU_topology (v : Val) : WalkPairU (exposeU v) (exposeU v) Eq := by
  unfold exposeU
  refine (WalkPairU.liftEq (limbs_topology v)).bindEq fun e => ?_
  let step (w : Word) (_ : PUnit) : Walk (ForInStep PUnit) := do Word.expose w; pure (.yield ())
  change WalkPairU (do let _ ← forIn e.toArray PUnit.unit step; pure e)
    (do let _ ← forIn e.toArray PUnit.unit step; pure e) Eq
  rw [← Array.forIn_toList]
  exact (WalkPairU.forInEq _ _ fun w _ => (WalkPairU.liftEq (expose_topology w)).bindEq
    fun _ => StatePair.pure rfl).bindEq fun _ => StatePair.pure rfl

/-- Each class that `readAnnounced` reads has a stack and a bus depth of fewer than 64 coordinates. -/
structure StackFits (l : Layout) (r : Range) : Prop where
  run : WalkReturns (Universal.readAnnounced l r) fun a =>
    a.1.stacking.stack.high < 64 ∧ a.1.stacking.depth.high < 64

/-- Two results of the walk with the same bytecode claim and openings that agree up to the hint values. -/
def WalkLike (a b : Universal.WalkResult) : Prop :=
  a.bytecodePoint = b.bytecodePoint ∧ a.bytecodeValue = b.bytecodeValue ∧ OpeningGeometryU a.opening b.opening

/-- Two runs of the walk record one topology for any hints and give the same bytecode claim and like openings. -/
theorem walkU_topology (l : Layout) (r : Range) (small : l.stackLog < 64) (fits : StackFits l r) (ws : Digest) :
    WalkPairU (Universal.walk l r ws) (Universal.walk l r ws) WalkLike := by
  unfold Universal.walk
  refine ((readAnnouncedU_topology l r small).returns fits.run).bind ?_
  rintro ⟨counts, rows⟩ ⟨counts', rows'⟩ ⟨⟨hc, hr⟩, stackFits⟩
  dsimp only at hr stackFits ⊢
  subst hr
  have stacking : StackingLike counts.stacking counts'.stacking := ⟨hc.1, congrArg Counts.stacking hc.2⟩
  refine (StatePair.lift (placementsNew_topology stacking l stackFits)).bind fun p p' pl => ?_
  refine (digest_topology.toU KeepsUnits.nextDigest).bindEq fun root => ?_
  refine (readOodU_topology (congrArg (·.stacking.stack) hc.2)).bind ?_
  rintro ⟨oodAt, oodValue⟩ _ ⟨rfl, oodFixed⟩
  refine (verifyBusBalanceU_topology l hc.2 pl rows).bindEq fun bus => ?_
  refine sampleU_topology.bindEq fun base => (WalkPairU.liftEq (powers_topology _ _)).bindEq fun xi => ?_
  refine (WalkPairU.liftEq (dot_topology _ _)).bindEq fun total => ?_
  refine (tableSumcheckU_topology _ hc.2 ..).bindEq fun ev => ?_
  refine sampleU_topology.bindEq fun c => ?_
  refine (WalkPairU.forInEq _ _ fun x cl => ?_).bindEq fun claims => ?_
  · obtain ⟨⟨a, b⟩, col⟩ := x
    exact (WalkPairU.liftEq (mle_topology _ _)).bindEq fun _ => StatePair.pure rfl
  refine (claimsU_topology _ _).bindEq ?_
  rintro ⟨⟨out, ov⟩, ins, iv⟩
  dsimp only
  have heights := congrArg (·[LeanVM.Protocol.Verifier.opKeccak]?) (congrArg Counts.heights hc.2)
  simp only [Erase.counts, List.getElem?_map] at heights
  revert heights
  cases counts.heights[LeanVM.Protocol.Verifier.opKeccak]? <;> cases
      counts'.heights[LeanVM.Protocol.Verifier.opKeccak]? <;>
    intro heights <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at heights
  · exact StatePair.failure
  refine (keccakReductionU_topology heights ..).bindEq ?_
  rintro ⟨kpt, slices⟩
  dsimp only
  refine (ringSwitchU_pair kpt slices heights).bind ?_
  rintro ⟨target, weight⟩ _ ⟨rfl, weightFixed⟩
  dsimp only
  rw [commits_like pl]
  refine (WalkPairU.mapListEq _ fun v => exposeU_topology v).bindEq fun point => ?_
  refine (exposeU_topology _).bindEq fun value => ?_
  refine (guard_pair _).bindEq fun _ => ?_
  refine sampleU_topology.bindEq fun base => (WalkPairU.liftEq (powers_topology _ _)).bindEq fun scales => ?_
  refine (WalkPairU.liftEq (dot_topology _ _)).bindEq fun target => StatePair.pure ⟨rfl, rfl, rfl,
    congrArg Counts.ladder hc.2, rfl, fun xs => ?_⟩
  apply SameRuns.bind (atCube_topology pl 0 xs); rintro shared _ rfl
  rw [above_like pl, onStack_like pl]
  exact ((above_topology p' _ shared).bindEq fun _ => (weightFixed xs).bindEq fun _ => (mul_topology _ _).bindEq
    fun _ => (onStack_topology p' _ shared).bindEq fun _ => (oodFixed xs).bindEq fun _ => dot_topology _ _).sameRuns

/-- Two runs of the walk from transcripts with the same sponge, front words and units record one topology for any
hints. They end with the same sponge, front words and units, the same bytecode claim and openings that agree up to
the values of the one-hots of their ladders. -/
theorem walkU_geometry (l : Layout) (r : Range) (small : l.stackLog < 64) (fits : StackFits l r) (ws : Digest)
    {x y : Transcript} (start : SameTranscriptU x y) :
    SameRuns ((Universal.walk l r ws).run x) ((Universal.walk l r ws).run y) (fun (a,t) (b,u) =>
      SameTranscriptU t u ∧ a.bytecodePoint = b.bytecodePoint ∧ a.bytecodeValue = b.bytecodeValue ∧
      OpeningGeometryU a.opening b.opening) := by
  apply SameRuns.imp ((walkU_topology l r small fits ws).run start)
  rintro _ _ ⟨⟨point, value, opening⟩, st⟩
  exact ⟨st, point, value, opening⟩

end VerifierCircuit.Proof
