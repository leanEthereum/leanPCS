module

public import Pi2.Sound.Chals

/-!
# The traced experiment, finer

`Pi2.Sound.experimentT` keeps what π2's verifier returned; the soundness proof needs its challenges. At an instance
whose verifier reads three claim hashes (`Shaped`, which `Algebra` gives at every deployment), the verifier is its
seed, a Keccak-256 chain, then arithmetic (`verifyWith_eq`), so the frame check is the finer check (`acceptsF`,
keeping the seed and the chain's states) read coarsely (`acceptsT_eq`), and the traced experiment the finer one
(`experimentF`) read coarsely (`experimentT_eq`): an event of the traced experiment is the finer one's (`Pr_traced`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2
open Security.Recursion (Setup Adversary deployments instanceAt reduceOf statementOf)

/-- **An instance of a fold's shape**: three claim hashes read, the fold's, rows of its width. -/
structure Shaped (fold : Fold) (inst : Instance) : Prop where
  hReads : inst.spec.reads = [.hash, .hash, .hash]
  hFold : inst.spec.fold = fold
  hLogRow : inst.spec.logRow = foldLogRow fold

/-- `Algebra`'s instances are of the fold's shape. -/
theorem Algebra.shaped {fold : Fold} {cells : Security.Recursion.StreamCells} {bad : BadSets}
    (alg : Algebra fold cells bad) {d : Spec.Recursion.Deployment} (hd : d ∈ deployments fold) (st : Setup) :
    Shaped fold (instanceAt d st) :=
  ⟨alg.hReads d hd st, alg.hFold d hd st, alg.hLogRow d hd st⟩

/-- **The verifier's chain**: the seed's message, the seed, the segments, the states. -/
structure ChainView where
  seedMsg : Bytes
  seed : Bytes
  segs : List Bytes
  states : List Bytes

/-- **What the finer check reads**: the verifier's chain (where the claim is π2's), its reduction, the openings'
verdicts. -/
structure ReadsF where
  chain : Option ChainView
  reduced : Option Reduced
  verdicts : Option (List Bool)

/-- The coarse reads. -/
def ReadsF.coarse (r : ReadsF) : Reads := ⟨r.reduced, r.verdicts⟩

/-- **π2's verifier in the model, finer**: the seed, the chain, the reduction read off the states. -/
def reduceF (fold : Fold) (inst : Instance) (input : Bytes) : Rpm.Comp (Option ChainView × Option Reduced) :=
  match publicInputOf (input.take claimBytesLen) with
  | none => pure (none, none)
  | some publicInput => do
    let seedMsg := fold.name ++ inst.iv ++ input.take claimBytesLen
    let seed ← keccak256With Rpm.queryPermutation seedMsg
    let segs := segs (input.drop claimBytesLen) 0 0 (blocksOf fold)
    let states ← chainWith Rpm.queryPermutation seed segs
    pure (some ⟨seedMsg, seed, segs, states⟩,
      verifyCore fold inst.spec (statementWords publicInput) (input.drop claimBytesLen) states)

/-- At a shaped instance, the reduction is the finer `reduceF`'s result. -/
theorem reduceOf_eq {fold : Fold} {d : Spec.Recursion.Deployment} {st : Setup}
    (h : Shaped fold (instanceAt d st)) (input : Bytes) :
    reduceOf d st input = Prod.snd <$> reduceF fold (instanceAt d st) input := by
  unfold reduceOf reduceF
  rw [verifyWith_eq _ _ fold h.hReads h.hFold h.hLogRow]
  cases publicInputOf (input.take claimBytesLen) with
  | none => simp only [map_pure]
  | some publicInput =>
    simp only [map_bind, map_pure]
    rfl

/-- **The frame check, finer.** -/
def acceptsF (fold : Fold) (deployment : Spec.Recursion.Deployment) (setup : Setup)
    (attempt : Security.Frame.Attempt) : Rpm.Comp (Option ReadsF) :=
  match Spec.Frame.piopInput attempt.data, Spec.Frame.statement attempt.data with
  | some input, some statement => do
    let (chain, r) ← reduceF fold (instanceAt deployment setup) input
    match r with
    | none => pure (some ⟨chain, none, none⟩)
    | some reduced =>
      if statementOf (instanceAt deployment setup) reduced = statement then do
        let verdicts ← attempt.openings.mapM fun (claim, proof) ↦
          LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate claim proof
        pure (some ⟨chain, some reduced, some verdicts⟩)
      else pure (some ⟨chain, some reduced, none⟩)
  | _, _ => pure none

theorem acceptsT_eq {fold : Fold} {d : Spec.Recursion.Deployment} {st : Setup}
    (h : Shaped fold (instanceAt d st)) (attempt : Security.Frame.Attempt) :
    acceptsT d st attempt = (Option.map ReadsF.coarse) <$> acceptsF fold d st attempt := by
  unfold acceptsT acceptsF
  cases Spec.Frame.piopInput attempt.data with
  | none => simp only [map_pure, Option.map_none]
  | some input =>
    cases Spec.Frame.statement attempt.data with
    | none => simp only [map_pure, Option.map_none]
    | some statement =>
      simp only
      rw [reduceOf_eq h, bind_map_left, map_bind]
      refine bind_congr fun p ↦ ?_
      obtain ⟨chain, r⟩ := p
      rcases r with _ | reduced
      · simp only [map_pure, Option.map_some]
        rfl
      · simp only
        split
        · simp only [map_bind, map_pure, Option.map_some]
          rfl
        · simp only [map_pure, Option.map_some]
          rfl

/-- **A finer traced outcome**: the setups, the frame, the calls of the setups and the adversary, the finer reads. -/
structure OutcomeF where
  setup : Option Setup
  attempt : Security.Frame.Attempt
  log : Rpm.Log
  reads : Option ReadsF

/-- The coarse traced outcome. -/
def OutcomeF.coarse (o : OutcomeF) : TraceOutcome := ⟨o.setup, o.attempt, o.log, o.reads.map ReadsF.coarse⟩

/-- **The traced experiment, finer.** -/
def experimentF (fold : Fold) (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) : Rpm.Comp OutcomeF := do
  match ← Security.Recursion.setup deployment program with
  | none => return ⟨none, default, [], none⟩
  | some setup =>
    let (attempt, log) ← Security.Frame.recorded (adversary setup)
    let reads ← acceptsF fold deployment setup attempt
    return ⟨some setup, attempt, setup.log ++ log, reads⟩

theorem experimentT_eq {fold : Fold} {d : Spec.Recursion.Deployment}
    (h : ∀ st, Shaped fold (instanceAt d st)) (program : Spec.KeccakVm.Program) (adversary : Adversary) :
    experimentT d program adversary = OutcomeF.coarse <$> experimentF fold d program adversary := by
  unfold experimentT experimentF
  simp only [map_bind]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | setup
  · simp only [map_pure]
    rfl
  · simp only [map_bind, map_pure]
    refine bind_congr fun q ↦ ?_
    rw [acceptsT_eq (h setup), bind_map_left]
    rfl

/-- **An event of the traced experiment is the finer one's.** -/
theorem Pr_traced {fold : Fold} {d : Spec.Recursion.Deployment} (h : ∀ st, Shaped fold (instanceAt d st))
    (program : Spec.KeccakVm.Program) (adversary : Adversary) (p : TraceOutcome → Prop) :
    Rpm.Pr (Rpm.run (experimentT d program adversary)) p =
      Rpm.Pr (Rpm.run (experimentF fold d program adversary)) fun o ↦ p o.coarse := by
  rw [experimentT_eq h, PcsUse.run_map, PcsUse.Pr_map]

end Pi2.Sound

/-- info: 'Pi2.Sound.experimentT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.experimentT_eq

end
