module

public import Recursion.Complete.Needs.Stream
public import Membership.Completeness.Opening

/-!
# The recursion's completeness experiment, staged

The traced experiment (`expT`) with each stop of the honest run named (`Stop`): the setup without a commitment, π1's
prover making no proof, a claim not π2's, a commitment not made, π2's verifier refusing the prover's own stream, an
opening refused. **`expN`** runs in `ExceptT`, each stop thrown with its name, π2's prover cut at its commitments
(`streamWith_eq`) so that each commitment and its opening stand apart; **`expT_eq_expN`**: the traced experiment is
`expN`'s outcome, read.
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Security.Recursion
open Membership.Completeness (someOr mergeE)

/-- **Where the honest run stops.** -/
inductive Stop where
  | setup
  | pi1
  | scope
  | commit
  | verify
  | wProve
  | sProve
  | qProve
  deriving DecidableEq

/-- **The staged outcome**: the traced one, and the stop. -/
structure NOut where
  out : TOut
  stop : Option Stop

/-- A stop after π1's proof: no proof of π2's. -/
def stopOut (d : Spec.Recursion.Deployment) (st : Setup) (choice : CompletenessChoice) (pi1 : Spec.Pi1.Proof)
    (s : Stop) : NOut :=
  ⟨⟨choice, false, pi1FailsOf d st choice pi1, false, none, (instanceAt d st).circuit⟩, some s⟩

/-- **π2's prover staged, then the frame check**, after π1's proof. -/
def honestN (d : Spec.Recursion.Deployment) (st : Setup) (choice : CompletenessChoice) (pi1 : Spec.Pi1.Proof) :
    ExceptT NOut Rpm.Comp NOut :=
  let inst := instanceAt d st
  let plan := planAt d.fold d.pi1Shape programIv st.pi1
  let claim := (claimOf choice).bytes
  let stop := stopOut d st choice pi1
  match Spec.Pi2.publicInputOf claim with
  | none => throw (stop .scope)
  | some publicInput => do
    let w := plan.witness (plan.words publicInput pi1.stream)
    let reads := plan.reads w
    let seed ← (keccak256With Rpm.queryPermutation (inst.spec.fold.name ++ inst.iv ++ claim) : Rpm.Comp _)
    let wCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.witnessShape
      (stackOf inst.circuit.witnessShape.n (wWordsOf inst.circuit w))) (stop .commit)
    let r1 ← someOr ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 seed reads)).run (stop .commit)
    let qCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (qShapeOf inst.circuit)
      (qWordsOf inst w r1.1.1 r1.1.2)) (stop .commit)
    let r2 ← someOr ((tailQ Rpm.queryPermutation inst w qCom.commitment).run r1.2).run (stop .commit)
    let reduced ← someOr (inst.verifyWith Rpm.queryPermutation claim r2.2.data) (stop .verify)
    let sCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.setupShape
      (setupWords inst.circuit)) (stop .commit)
    let pw ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation wCom (Membership.toPoint _ reduced.witness.1))
      (stop .wProve)
    let ps ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation sCom (Membership.toPoint _ reduced.setup.1))
      (stop .sProve)
    let pq ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation qCom (Membership.toPoint _ reduced.quotient.1))
      (stop .qProve)
    let pi2 : Spec.Pi2.Proof := ⟨r2.2.data, ((inst.claims reduced).drop inst.pi1Calls.length).zip [pw, ps, pq]⟩
    let r ← (checkTWith Rpm.queryPermutation d st (frameOf choice pi1 pi2) : Rpm.Comp _)
    pure ⟨⟨choice, r.2, pi1FailsOf d st choice pi1, true, r.1, inst.circuit⟩, none⟩

/-- **The honest part staged**: π1's proof, then `honestN`. -/
def honestS (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (st : Setup)
    (choice : CompletenessChoice) : ExceptT NOut Rpm.Comp NOut := do
  match ← (Spec.Pi1.proveWith Spec.Frame.keccakPermutation Rpm.queryPermutation d.pi1Shape programIv program
      choice.publicInput choice.witness : Rpm.Comp _) with
  | none => throw ⟨⟨choice, false, true, false, none, (instanceAt d st).circuit⟩, some .pi1⟩
  | some pi1 => honestN d st choice pi1

/-- **The staged experiment.** -/
def expN (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : ExceptT NOut Rpm.Comp NOut := do
  match ← (setup d program : Rpm.Comp _) with
  | none =>
    let choice ← (adversary default : Rpm.Comp _)
    throw ⟨⟨choice, false, false, false, none, default⟩, some .setup⟩
  | some st =>
    let choice ← (adversary st : Rpm.Comp _)
    honestS d program st choice

/-- **The honest prover on a witness, staged, then a continuation.** -/
theorem proveWitnessWith_bind {β : Type} (inst : Instance) (claim reads : Bytes) (w : Array K)
    (k : Option Spec.Pi2.Proof → Rpm.Comp β) :
    proveWitnessWith Rpm.queryPermutation inst claim reads w >>= k = (do
      let seed ← keccak256With Rpm.queryPermutation (inst.spec.fold.name ++ inst.iv ++ claim)
      match ← LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.witnessShape
          (stackOf inst.circuit.witnessShape.n (wWordsOf inst.circuit w)) with
      | none => k none
      | some wCom =>
        match ← ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 seed reads)).run with
        | none => k none
        | some ((alpha, gamma), c1) =>
          match ← LeanPcs.Prover.commit Rpm.queryPermutation (qShapeOf inst.circuit) (qWordsOf inst w alpha gamma) with
          | none => k none
          | some qCom =>
            match ← ((tailQ Rpm.queryPermutation inst w qCom.commitment).run c1).run with
            | none => k none
            | some (_, c2) =>
              match ← inst.verifyWith Rpm.queryPermutation claim c2.data with
              | none => k none
              | some reduced =>
                match ← LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.setupShape
                    (setupWords inst.circuit) with
                | none => k none
                | some sCom =>
                  match ← LeanPcs.Prover.prove Rpm.queryPermutation wCom
                      (Membership.toPoint _ reduced.witness.1) with
                  | none => k none
                  | some pw =>
                    match ← LeanPcs.Prover.prove Rpm.queryPermutation sCom
                        (Membership.toPoint _ reduced.setup.1) with
                    | none => k none
                    | some ps =>
                      match ← LeanPcs.Prover.prove Rpm.queryPermutation qCom
                          (Membership.toPoint _ reduced.quotient.1) with
                      | none => k none
                      | some pq => k (some ⟨c2.data,
                          ((inst.claims reduced).drop inst.pi1Calls.length).zip [pw, ps, pq]⟩)) := by
  unfold proveWitnessWith
  rw [bind_assoc, streamWith_bind]
  refine bind_congr fun seed ↦ bind_congr fun ow ↦ ?_
  rcases ow with _ | wCom
  · simp only [pure_bind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ⟨⟨alpha, gamma⟩, c1⟩
  · simp only [pure_bind]
  refine bind_congr fun oq ↦ ?_
  rcases oq with _ | qCom
  · simp only [pure_bind]
  refine bind_congr fun r ↦ ?_
  rcases r with _ | ⟨_, c2⟩
  · simp only [Option.map_none, pure_bind]
  simp only [Option.map_some, bind_assoc]
  refine bind_congr fun ov ↦ ?_
  rcases ov with _ | reduced
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun os ↦ ?_
  rcases os with _ | sCom
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | pw
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | ps
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | pq
  · simp only [pure_bind]
  simp only [pure_bind]

set_option linter.unusedSimpArgs false in
theorem honestWith_eq (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (st : Setup)
    (choice : CompletenessChoice) :
    honestWith Rpm.queryPermutation d program st choice =
      (fun r ↦ (mergeE r).out) <$> (honestS d program st choice).run := by
  unfold honestWith honestS
  simp only [Membership.Completeness.run_lift_bind, map_bind]
  refine bind_congr fun o1 ↦ ?_
  rcases o1 with _ | pi1
  · simp only [ExceptT.run_throw, map_pure]
    rfl
  · dsimp only
    unfold honestN Spec.Pi2.proveWith
    rcases hp : Spec.Pi2.publicInputOf (claimOf choice).bytes with _ | publicInput
    · simp only [hp, pure_bind, ExceptT.run_throw, map_pure]
      rfl
    · simp only [hp]
      rw [proveWitnessWith_bind]
      simp only [liftM, bind_assoc, Membership.Completeness.run_lift_bind, Membership.Completeness.run_someOr_bind,
        map_bind]
      refine bind_congr fun seed ↦ ?_
      refine bind_congr fun ow ↦ ?_
      rcases ow with _ | wCom
      · simp only [ExceptT.run_throw, map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ⟨⟨alpha, gamma⟩, c1⟩
      · simp only [ExceptT.run_throw, map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun oq ↦ ?_
      rcases oq with _ | qCom
      · simp only [ExceptT.run_throw, map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | ⟨_, c2⟩
      · simp only [ExceptT.run_throw, map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun ov ↦ ?_
      rcases ov with _ | reduced
      · simp only [ExceptT.run_throw, map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun os ↦ ?_
      rcases os with _ | sCom
      · simp only [ExceptT.run_throw, map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | pw
      · simp only [ExceptT.run_throw, map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ps
      · simp only [ExceptT.run_throw, map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | pq
      · simp only [ExceptT.run_throw, map_pure]
        rfl
      simp only [map_bind, map_pure]
      rfl

set_option linter.unusedSimpArgs false in
/-- **The traced experiment is the staged one, read.** -/
theorem expT_eq_expN (hp : Pi1Honest) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    expT d program adversary = (fun r ↦ (mergeE r).out) <$> (expN d program adversary).run := by
  unfold expT expN
  simp only [liftM, Membership.Completeness.run_lift_bind, map_bind]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | st
  · simp only [Membership.Completeness.run_lift_bind, map_bind, ExceptT.run_throw, map_pure]
    rfl
  · simp only [Membership.Completeness.run_lift_bind, map_bind]
    refine bind_congr fun choice ↦ ?_
    rw [embed_honestWith hp, honestWith_eq]

end Recursion.Complete

/-- info: 'Recursion.Complete.expT_eq_expN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.expT_eq_expN

end
