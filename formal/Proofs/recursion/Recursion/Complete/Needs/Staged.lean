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

/-- What the staged run holds before π2's prover: the setups, the choice, π1's proof, π1's public input. -/
abbrev B0 : Type := Setup × CompletenessChoice × Spec.Pi1.Proof × Bytes

/-- π2's instance of a staged run. -/
abbrev instOf (d : Spec.Recursion.Deployment) (b : B0) : Instance := instanceAt d b.1

/-- π2's witness of a staged run (`Spec.Pi2.proveWith`'s). -/
abbrev wOf (d : Spec.Recursion.Deployment) (b : B0) : Array K :=
  (planAt d.fold d.pi1Shape programIv b.1.pi1).witness
    ((planAt d.fold d.pi1Shape programIv b.1.pi1).words b.2.2.2 b.2.2.1.stream)

/-- The public reads of a staged run. -/
abbrev readsOf (d : Spec.Recursion.Deployment) (b : B0) : Bytes :=
  (planAt d.fold d.pi1Shape programIv b.1.pi1).reads (wOf d b)

/-- A stop of a staged run. -/
abbrev stopB (d : Spec.Recursion.Deployment) (b : B0) (s : Stop) : NOut := stopOut d b.1 b.2.1 b.2.2.1 s

/-- **π2's prover staged, then the frame check**, from what the run holds before it. -/
def after0 (d : Spec.Recursion.Deployment) (b : B0) : ExceptT NOut Rpm.Comp NOut := do
  let inst := instOf d b
  let claim := (claimOf b.2.1).bytes
  let w := wOf d b
  let seed ← (keccak256With Rpm.queryPermutation (inst.spec.fold.name ++ inst.iv ++ claim) : Rpm.Comp _)
  let wCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.witnessShape
    (stackOf inst.circuit.witnessShape.n (wWordsOf inst.circuit w))) (stopB d b .commit)
  let r1 ← someOr ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 seed (readsOf d b))).run
    (stopB d b .commit)
  let qCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (qShapeOf inst.circuit)
    (qWordsOf inst w r1.1.1 r1.1.2)) (stopB d b .commit)
  let r2 ← someOr ((tailQ Rpm.queryPermutation inst w claim (readsOf d b) r1.1.1 r1.1.2 qCom.commitment).run r1.2).run
    (stopB d b .commit)
  let reduced ← someOr (inst.verifyWith Rpm.queryPermutation claim r2.2.data) (stopB d b .verify)
  let sCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.setupShape
    (setupWords inst.circuit)) (stopB d b .commit)
  let pw ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation wCom (Membership.toPoint _ reduced.witness.1))
    (stopB d b .wProve)
  let ps ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation sCom (Membership.toPoint _ reduced.setup.1))
    (stopB d b .sProve)
  let pq ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation qCom (Membership.toPoint _ reduced.quotient.1))
    (stopB d b .qProve)
  let pi2 : Spec.Pi2.Proof := ⟨r2.2.data, ((inst.claims reduced).drop inst.pi1Calls.length).zip [pw, ps, pq]⟩
  let r ← (checkTWith Rpm.queryPermutation d b.1 (frameOf b.2.1 b.2.2.1 pi2) : Rpm.Comp _)
  pure ⟨⟨b.2.1, r.2, pi1FailsOf d b.1 b.2.1 b.2.2.1, true, r.1, inst.circuit⟩, none⟩

/-- **π2's prover staged, then the frame check**, after π1's proof. -/
def honestN (d : Spec.Recursion.Deployment) (st : Setup) (choice : CompletenessChoice) (pi1 : Spec.Pi1.Proof) :
    ExceptT NOut Rpm.Comp NOut :=
  match Spec.Pi2.publicInputOf (claimOf choice).bytes with
  | none => throw (stopOut d st choice pi1 .scope)
  | some publicInput => after0 d (st, choice, pi1, publicInput)

/-- **The honest part staged**: π1's proof, then `honestN`. -/
def honestS (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (st : Setup)
    (choice : CompletenessChoice) : ExceptT NOut Rpm.Comp NOut := do
  match ← (Spec.Pi1.proveWith Spec.Frame.keccakPermutation Rpm.queryPermutation d.pi1Shape programIv program
      choice.publicInput choice.witness : Rpm.Comp _) with
  | none => throw ⟨⟨choice, false, true, false, none, (instanceAt d st).circuit⟩, some .pi1⟩
  | some pi1 => honestN d st choice pi1

/-- The staged experiment, by its matches. -/
def expN0 (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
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
            match ← ((tailQ Rpm.queryPermutation inst w claim reads alpha gamma qCom.commitment).run c1).run with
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
    · simp only [hp, after0]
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
/-- The traced experiment is `expN0`'s outcome, read. -/
theorem expT_eq_expN0 (hp : Pi1Honest) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    expT d program adversary = (fun r ↦ (mergeE r).out) <$> (expN0 d program adversary).run := by
  unfold expT expN0
  simp only [liftM, Membership.Completeness.run_lift_bind, map_bind]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | st
  · simp only [Membership.Completeness.run_lift_bind, map_bind, ExceptT.run_throw, map_pure]
    rfl
  · simp only [Membership.Completeness.run_lift_bind, map_bind]
    refine bind_congr fun choice ↦ ?_
    rw [embed_honestWith hp, honestWith_eq]

/-- **Before π2's prover**: the setups, the choice, π1's proof, π1's public input; each stop thrown. -/
def pre0 (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : ExceptT NOut Rpm.Comp B0 := do
  match ← (setup d program : Rpm.Comp _) with
  | none =>
    let choice ← (adversary default : Rpm.Comp _)
    throw ⟨⟨choice, false, false, false, none, default⟩, some .setup⟩
  | some st =>
    let choice ← (adversary st : Rpm.Comp _)
    match ← (Spec.Pi1.proveWith Spec.Frame.keccakPermutation Rpm.queryPermutation d.pi1Shape programIv program
        choice.publicInput choice.witness : Rpm.Comp _) with
    | none => throw ⟨⟨choice, false, true, false, none, (instanceAt d st).circuit⟩, some .pi1⟩
    | some pi1 =>
      match Spec.Pi2.publicInputOf (claimOf choice).bytes with
      | none => throw (stopOut d st choice pi1 .scope)
      | some publicInput => pure (st, choice, pi1, publicInput)

/-- **The staged experiment**: before π2's prover, then π2's prover staged and the frame check. -/
def expN (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : ExceptT NOut Rpm.Comp NOut :=
  pre0 d program adversary >>= after0 d

set_option linter.unusedSimpArgs false in
theorem expN_eq (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : expN d program adversary = expN0 d program adversary := by
  unfold expN pre0 expN0 honestS honestN
  simp only [liftM, bind_assoc]
  apply ExceptT.ext
  simp only [Membership.Completeness.run_lift_bind]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | st
  · simp only [Membership.Completeness.run_lift_bind, bind_assoc, Membership.Completeness.throw_bind']
  · simp only [Membership.Completeness.run_lift_bind, bind_assoc]
    refine bind_congr fun choice ↦ bind_congr fun o ↦ ?_
    rcases o with _ | pi1
    · simp only [Membership.Completeness.throw_bind']
    · rcases Spec.Pi2.publicInputOf (claimOf choice).bytes with _ | publicInput
      · simp only [Membership.Completeness.throw_bind']
      · simp only [pure_bind]

/-- **The traced experiment is the staged one, read.** -/
theorem expT_eq_expN (hp : Pi1Honest) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    expT d program adversary = (fun r ↦ (mergeE r).out) <$> (expN d program adversary).run := by
  rw [expN_eq, expT_eq_expN0 hp]

/-- `Always` through a map, back. -/
theorem always_of_map {α β : Type} {f : α → β} {P : β → Prop} :
    ∀ {c : Rpm.Comp α}, PcsUse.Always (f <$> c) P → PcsUse.Always c fun a ↦ P (f a)
  | .pure _, h => h
  | .query _ k, h => fun r ↦ always_of_map (c := k r) (h r)

theorem portLimbs_length (p : Plan) (w : Array K) (src : Layout.Source) : (p.portLimbs w src).length = src.limbs := by
  unfold Plan.portLimbs
  split <;> simp

end Recursion.Complete

/-- info: 'Recursion.Complete.expT_eq_expN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.expT_eq_expN

/-- info: 'Recursion.Complete.expN_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.expN_eq

/-- info: 'Recursion.Complete.proveWitnessWith_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.proveWitnessWith_bind

end
