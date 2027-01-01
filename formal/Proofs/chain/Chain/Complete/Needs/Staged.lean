module

public import Chain.Complete.End
public import Chain.Complete.Needs.Stream
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Chain
public import PcsUse.Honest
import Base.Facts

/-!
# The chain's honest run, staged

π2's honest prover, staged at its commitments (`proveWitnessWith_bind`). The staged experiment (`expN`) names each stop
and is the traced experiment, read (`expT_eq_expN`).
-/

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (bytecodeWords)
open Pi2.Complete.Alg (wWordsOf)
open Pi2.Sound (quotientShape)
open Security.Recursion
open PcsUse.Honest (someOr mergeE)

/-- **The honest prover on a witness, staged, then a continuation.** -/
theorem proveWitnessWith_bind {β : Type} (inst : Instance) (claim reads : Bytes) (w : Array K)
    (k : Option Spec.Pi2.Proof → Rpm.Comp β) :
    proveWitnessWith Rpm.queryPermutation inst claim reads w >>= k = (do
      let seed ← Spec.Chain.chainStateWith Rpm.queryPermutation (inst.spec.fold.name ++ inst.iv ++ claim)
      match ← Spec.LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.witnessShape
          (stackOf inst.circuit.witnessShape.n (wWordsOf inst.circuit w)) with
      | none => k none
      | some wCom =>
        match ← ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 seed reads)).run with
        | none => k none
        | some ((alpha, gamma), c1) =>
          match ← Spec.LeanPcs.Prover.commit Rpm.queryPermutation (quotientShape inst.circuit)
              (qWordsOf inst w alpha gamma) with
          | none => k none
          | some qCom =>
            match ← ((tailQ Rpm.queryPermutation inst w claim reads alpha gamma qCom.commitment).run c1).run with
            | none => k none
            | some (_, c2) =>
              match ← inst.verifyWith Rpm.queryPermutation claim c2.data with
              | none => k none
              | some reduced =>
                match ← Spec.LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.setupShape
                    (setupWords inst.circuit) with
                | none => k none
                | some sCom =>
                  match ← Spec.LeanPcs.Prover.prove Rpm.queryPermutation wCom
                      (Membership.toPoint _ reduced.witness.1) with
                  | none => k none
                  | some pw =>
                    match ← Spec.LeanPcs.Prover.prove Rpm.queryPermutation sCom
                        (Membership.toPoint _ reduced.setup.1) with
                    | none => k none
                    | some ps =>
                      match ← Spec.LeanPcs.Prover.prove Rpm.queryPermutation qCom
                          (Membership.toPoint _ reduced.quotient.1) with
                      | none => k none
                      | some pq => k (some ⟨c2.data,
                          ((inst.claims reduced).drop inst.innerCalls.length).zip [pw, ps, pq]⟩)) := by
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

/-- A port has as many limbs as its source. -/
theorem portLimbs_length (p : Plan) (w : Array K) (src : Layout.Source) : (p.portLimbs w src).length = src.limbs := by
  unfold Plan.portLimbs
  split <;> simp

end

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Pi2.Complete.Alg (wWordsOf)
open Pi2.Sound (quotientShape)
open Security.Pi1
open Security.Recursion (Setup)
open PcsUse.Honest (someOr mergeE)

/-- Where the honest run stops. -/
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

/-- The staged outcome, the traced one and the stop. -/
structure NOut where
  out : TOut
  stop : Option Stop

/-- A stop of π2's prover. The frame fails with no proof of π2's. -/
def stopOut (T : Target) (st : Setup) (s : Stop) : NOut :=
  ⟨⟨.frameFailure, false, none, (T.instanceAt st).circuit⟩, some s⟩

/-- What the staged run holds before π2's prover. -/
structure B0 where
  /-- The setups' commitments. -/
  setup : Setup
  /-- The frame's resolved claim. -/
  claim : Frame.ResolvedClaim
  /-- π1's proof. -/
  proof : Pi1.Proof
  /-- The claim's message. -/
  publicInput : Bytes

/-- π2's instance of a staged run. -/
abbrev instOf (T : Target) (b : B0) : Instance := T.instanceAt b.setup

/-- π2's witness of a staged run (`Spec.Pi2.proveWith`'s). -/
abbrev wOf (T : Target) (b : B0) : Array K :=
  (T.planAt b.setup.fixed).witness ((T.planAt b.setup.fixed).words b.publicInput b.proof.stream)

/-- The public reads of a staged run. -/
abbrev readsOf (T : Target) (b : B0) : Bytes := (T.planAt b.setup.fixed).reads (wOf T b)

/-- A stop of a staged run. -/
abbrev stopB (T : Target) (b : B0) (s : Stop) : NOut := stopOut T b.setup s

/-- What the run holds before π2's prover, a claim of π2's form with its message the public input. -/
def PreOk (b : B0) : Prop := Spec.Pi2.publicInputOf b.claim.bytes = some b.publicInput

/-- π2's prover staged, then the frame check, from what the run holds before it. -/
def after0 (T : Target) (b : B0) : ExceptT NOut Rpm.Comp NOut := do
  let inst := instOf T b
  let claim := b.claim.bytes
  let w := wOf T b
  let seed ← (Spec.Chain.chainStateWith Rpm.queryPermutation (inst.spec.fold.name ++ inst.iv ++ claim) : Rpm.Comp _)
  let wCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.witnessShape
    (stackOf inst.circuit.witnessShape.n (wWordsOf inst.circuit w))) (stopB T b .commit)
  let r1 ← someOr ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 seed (readsOf T b))).run
    (stopB T b .commit)
  let qCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (quotientShape inst.circuit)
    (qWordsOf inst w r1.1.1 r1.1.2)) (stopB T b .commit)
  let r2 ← someOr ((tailQ Rpm.queryPermutation inst w claim (readsOf T b) r1.1.1 r1.1.2 qCom.commitment).run r1.2).run
    (stopB T b .commit)
  let reduced ← someOr (inst.verifyWith Rpm.queryPermutation claim r2.2.data) (stopB T b .verify)
  let sCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.setupShape
    (setupWords inst.circuit)) (stopB T b .commit)
  let pw ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation wCom (Membership.toPoint _ reduced.witness.1))
    (stopB T b .wProve)
  let ps ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation sCom (Membership.toPoint _ reduced.setup.1))
    (stopB T b .sProve)
  let pq ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation qCom (Membership.toPoint _ reduced.quotient.1))
    (stopB T b .qProve)
  let pi2 : Spec.Pi2.Proof := ⟨r2.2.data, ((inst.claims reduced).drop inst.innerCalls.length).zip [pw, ps, pq]⟩
  let r ← (checkTWith Rpm.queryPermutation T b.setup (frameOf b.claim b.proof pi2) : Rpm.Comp _)
  pure ⟨⟨if r.2 then .accepted else .frameFailure, true, r.1, inst.circuit⟩, none⟩

/-- The staged experiment, a run before π2's prover, then `after0`. -/
def expN (T : Target) (pre : ExceptT NOut Rpm.Comp B0) : ExceptT NOut Rpm.Comp NOut := pre >>= after0 T

/-- The honest run after π1's proof, staged. It runs π1's two checks, the claim's form, then `after0`. -/
def honestN (d : Deployment) (T : Target) (st : Setup) (i : Input) (proof : Pi1.Proof) :
    ExceptT NOut Rpm.Comp NOut := do
  let att : Attempt := ⟨proof, i⟩
  let verified ← (checkedWith Rpm.queryPermutation d .verifier st.fixed att : Rpm.Comp _)
  let recorded ← (checkedWith Rpm.queryPermutation d .recorded st.fixed att : Rpm.Comp _)
  if !verified || !recorded then throw ⟨⟨.pi1Failure, false, none, (T.instanceAt st).circuit⟩, some .pi1⟩
  else
    match Spec.Pi2.publicInputOf (claimOf d i).bytes with
    | none => throw (stopOut T st .scope)
    | some publicInput => after0 T ⟨st, claimOf d i, proof, publicInput⟩

/-- The honest run after the adversary's choice, staged. It runs the stock prover, π1's honest prover, then
`honestN`. -/
def honestS (d : Deployment) (T : Target) (base : StockProver) (st : Setup) (c : Input × Execution) :
    ExceptT NOut Rpm.Comp NOut :=
  match Id.run (base keccakPerm d.program c.1 c.2 d.rate) with
  | none => throw ⟨⟨.stockFailure, false, none, (T.instanceAt st).circuit⟩, some .pi1⟩
  | some u =>
    if !acceptsU d.program c.1 u then throw ⟨⟨.stockFailure, false, none, (T.instanceAt st).circuit⟩, some .pi1⟩
    else do
      match ← (d.honest Frame.keccakPermutation st.fixed c.1 u : Rpm.Comp _) with
      | none => throw ⟨⟨.pi1Failure, false, none, (T.instanceAt st).circuit⟩, some .pi1⟩
      | some proof => honestN d T st c.1 proof

/-- The staged experiment, by its matches. -/
def expN0 (d : Deployment) (T : Target) (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) :
    ExceptT NOut Rpm.Comp NOut := do
  match ← (T.setup : Rpm.Comp _) with
  | none =>
    let _ ← (a default : Rpm.Comp _)
    throw ⟨⟨.frameFailure, false, none, default⟩, some .setup⟩
  | some st =>
    let c ← (a st : Rpm.Comp _)
    honestS d T base st c

/-- π2's honest openings are three. -/
theorem claims_zip_length (inst : Instance) (reduced : Reduced) (pw ps pq : Bytes) :
    (((inst.claims reduced).drop inst.innerCalls.length).zip [pw, ps, pq]).length = 3 := by
  simp [Instance.claims]

theorem restWith_eq (d : Deployment) (T : Target) (st : Setup) (i : Input) (proof : Pi1.Proof) :
    restWith Rpm.queryPermutation d T st i proof = (fun r ↦ (mergeE r).out) <$> (honestN d T st i proof).run := by
  unfold restWith honestN
  simp only [liftM, Base.run_lift_bind, map_bind]
  refine bind_congr fun v ↦ bind_congr fun r ↦ ?_
  split
  · simp only [ExceptT.run_throw, map_pure]
    rfl
  · unfold Spec.Pi2.proveWith
    rcases hp : Spec.Pi2.publicInputOf (claimOf d i).bytes with _ | publicInput
    · simp only [pure_bind, ExceptT.run_throw, map_pure]
      rfl
    · simp only [after0]
      rw [proveWitnessWith_bind]
      simp only [liftM, Base.run_lift_bind, PcsUse.Honest.run_someOr_bind, map_bind]
      refine bind_congr fun seed ↦ ?_
      refine bind_congr fun ow ↦ ?_
      rcases ow with _ | wCom
      · simp only [map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ⟨⟨alpha, gamma⟩, c1⟩
      · simp only [map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun oq ↦ ?_
      rcases oq with _ | qCom
      · simp only [map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | ⟨_, c2⟩
      · simp only [map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun ov ↦ ?_
      rcases ov with _ | reduced
      · simp only [map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun os ↦ ?_
      rcases os with _ | sCom
      · simp only [map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | pw
      · simp only [map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ps
      · simp only [map_pure]
        rfl
      simp only [map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | pq
      · simp only [map_pure]
        rfl
      simp only [claims_zip_length, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, map_bind]
      rfl

theorem honestWith_eq (d : Deployment) (T : Target) (base : StockProver) (st : Setup) (c : Input × Execution) :
    honestWith Rpm.queryPermutation d T base st c (d.honest Frame.keccakPermutation st.fixed c.1) =
      (fun r ↦ (mergeE r).out) <$> (honestS d T base st c).run := by
  unfold honestWith honestS
  rcases Id.run (base keccakPerm d.program c.1 c.2 d.rate) with _ | u
  · simp only [ExceptT.run_throw, map_pure]
    rfl
  · dsimp only
    split
    · simp only [ExceptT.run_throw, map_pure]
      rfl
    · simp only [liftM, Base.run_lift_bind, map_bind]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | proof
      · simp only [ExceptT.run_throw, map_pure]
        rfl
      · exact restWith_eq d T st c.1 proof

/-- The traced experiment is `expN0`'s outcome, read. -/
theorem expT_eq_expN0 (d : Deployment) (T : Target) (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) :
    expT d T base a = (fun r ↦ (mergeE r).out) <$> (expN0 d T base a).run := by
  unfold expT expN0
  simp only [liftM, Base.run_lift_bind, map_bind]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | st
  · simp only [Base.run_lift_bind, map_bind, ExceptT.run_throw, map_pure]
    rfl
  · simp only [Base.run_lift_bind, map_bind]
    refine bind_congr fun c ↦ ?_
    rw [honestWith_eq]

/-- Before π2's prover, the setups, the adversary's choice, the stock prover, π1's run and the claim's form, each stop
thrown. -/
def pre0 (d : Deployment) (T : Target) (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) :
    ExceptT NOut Rpm.Comp B0 := do
  match ← (T.setup : Rpm.Comp _) with
  | none =>
    let _ ← (a default : Rpm.Comp _)
    throw ⟨⟨.frameFailure, false, none, default⟩, some .setup⟩
  | some st =>
    let c ← (a st : Rpm.Comp _)
    match Id.run (base keccakPerm d.program c.1 c.2 d.rate) with
    | none => throw ⟨⟨.stockFailure, false, none, (T.instanceAt st).circuit⟩, some .pi1⟩
    | some u =>
      if !acceptsU d.program c.1 u then throw ⟨⟨.stockFailure, false, none, (T.instanceAt st).circuit⟩, some .pi1⟩
      else do
        match ← (d.honest Frame.keccakPermutation st.fixed c.1 u : Rpm.Comp _) with
        | none => throw ⟨⟨.pi1Failure, false, none, (T.instanceAt st).circuit⟩, some .pi1⟩
        | some proof =>
          let att : Attempt := ⟨proof, c.1⟩
          let verified ← (checkedWith Rpm.queryPermutation d .verifier st.fixed att : Rpm.Comp _)
          let recorded ← (checkedWith Rpm.queryPermutation d .recorded st.fixed att : Rpm.Comp _)
          if !verified || !recorded then
            throw ⟨⟨.pi1Failure, false, none, (T.instanceAt st).circuit⟩, some .pi1⟩
          else
            match Spec.Pi2.publicInputOf (claimOf d c.1).bytes with
            | none => throw (stopOut T st .scope)
            | some publicInput => pure ⟨st, claimOf d c.1, proof, publicInput⟩

theorem expN_eq (d : Deployment) (T : Target) (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) :
    expN T (pre0 d T base a) = expN0 d T base a := by
  unfold expN pre0 expN0 honestS honestN
  simp only [liftM, bind_assoc]
  apply ExceptT.ext
  simp only [Base.run_lift_bind]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | st
  · simp only [Base.run_lift_bind, bind_assoc, Base.throw_bind']
  · simp only [Base.run_lift_bind, bind_assoc]
    refine bind_congr fun c ↦ ?_
    split
    · simp only [Base.throw_bind']
    · split
      · simp only [Base.throw_bind']
      · simp only [Base.run_lift_bind, bind_assoc]
        refine bind_congr fun o ↦ ?_
        rcases o with _ | proof
        · simp only [Base.throw_bind']
        · simp only [Base.run_lift_bind, bind_assoc]
          refine bind_congr fun v ↦ bind_congr fun r ↦ ?_
          split
          · simp only [Base.throw_bind']
          · rcases Spec.Pi2.publicInputOf (claimOf d c.1).bytes with _ | publicInput
            · simp only [Base.throw_bind']
            · simp only [pure_bind]

/-- The traced experiment is the staged one at `pre0`, read. -/
theorem expT_eq_expN (d : Deployment) (T : Target) (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) :
    expT d T base a = (fun r ↦ (mergeE r).out) <$> (expN T (pre0 d T base a)).run := by
  rw [expN_eq, expT_eq_expN0]

end Chain.Complete

end
