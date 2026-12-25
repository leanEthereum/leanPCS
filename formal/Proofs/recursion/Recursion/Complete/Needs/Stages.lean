module

public import Recursion.Complete.Needs.Staged

/-!
# π2's staged prover, one named stage a step

`after0` (π2's prover staged, then the frame check) as a chain of named stages, each a step and the next stage
(`after0_eq`): the hash of the label (`seedOf`), `W`'s commitment (`kW`), `α, γ` (`kM`), `Q`'s commitment (`kQ`), `t`
and the fold (`kT`), the verifier's reduction (`kV`), the setup's commitment (`kS`), the three openings (`kPW`,
`kPS`, `kPQ`), the frame check (`kF`). Facts about every path of the run go one stage at a time
(`alwaysN_bind`), so that no proof elaborates against the whole chain.
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Pi2.Complete.Alg (wWordsOf)
open Pi2.Sound (quotientShape)
open Security.Recursion
open PcsUse (Always always_bind)
open PcsUse.Honest (someOr mergeE AlwaysE)

variable (d : Spec.Recursion.Deployment) (b : B0)

/-- The label's hash. -/
abbrev seedOf : Rpm.Comp Bytes :=
  keccak256With Rpm.queryPermutation ((instOf d b).spec.fold.name ++ (instOf d b).iv ++ (claimOf b.2.1).bytes)

/-- `W`'s committed table. -/
abbrev WCom : Type := LeanPcs.Prover.Committed (instOf d b).circuit.witnessShape
/-- `Q`'s committed table. -/
abbrev QCom : Type := LeanPcs.Prover.Committed (quotientShape (instOf d b).circuit)
/-- The setup's committed table. -/
abbrev SCom : Type := LeanPcs.Prover.Committed (instOf d b).circuit.setupShape

/-- The frame check, then the outcome. -/
def kF (r2 : Unit × Chan) (reduced : Reduced) (pw ps pq : Bytes) : ExceptT NOut Rpm.Comp NOut := do
  let pi2 : Spec.Pi2.Proof :=
    ⟨r2.2.data, (((instOf d b).claims reduced).drop (instOf d b).pi1Calls.length).zip [pw, ps, pq]⟩
  let r ← (checkTWith Rpm.queryPermutation d b.1 (frameOf b.2.1 b.2.2.1 pi2) : Rpm.Comp _)
  pure ⟨⟨b.2.1, r.2, pi1FailsOf d b.1 b.2.1 b.2.2.1, true, r.1, (instOf d b).circuit⟩, none⟩

/-- `Q`'s opening. -/
def kPQ (qCom : QCom d b) (r2 : Unit × Chan) (reduced : Reduced) (pw ps : Bytes) : ExceptT NOut Rpm.Comp NOut := do
  let pq ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation qCom (Membership.toPoint _ reduced.quotient.1))
    (stopB d b .qProve)
  kF d b r2 reduced pw ps pq

/-- The setup's opening. -/
def kPS (qCom : QCom d b) (r2 : Unit × Chan) (reduced : Reduced) (sCom : SCom d b) (pw : Bytes) :
    ExceptT NOut Rpm.Comp NOut := do
  let ps ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation sCom (Membership.toPoint _ reduced.setup.1))
    (stopB d b .sProve)
  kPQ d b qCom r2 reduced pw ps

/-- `W`'s opening. -/
def kPW (wCom : WCom d b) (qCom : QCom d b) (r2 : Unit × Chan) (reduced : Reduced) (sCom : SCom d b) :
    ExceptT NOut Rpm.Comp NOut := do
  let pw ← someOr (LeanPcs.Prover.prove Rpm.queryPermutation wCom (Membership.toPoint _ reduced.witness.1))
    (stopB d b .wProve)
  kPS d b qCom r2 reduced sCom pw

/-- The setup's commitment. -/
def kS (wCom : WCom d b) (qCom : QCom d b) (r2 : Unit × Chan) (reduced : Reduced) :
    ExceptT NOut Rpm.Comp NOut := do
  let sCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (instOf d b).circuit.setupShape
    (setupWords (instOf d b).circuit)) (stopB d b .commit)
  kPW d b wCom qCom r2 reduced sCom

/-- The verifier's reduction of the stream. -/
def kV (wCom : WCom d b) (qCom : QCom d b) (r2 : Unit × Chan) : ExceptT NOut Rpm.Comp NOut := do
  let reduced ← someOr ((instOf d b).verifyWith Rpm.queryPermutation (claimOf b.2.1).bytes r2.2.data)
    (stopB d b .verify)
  kS d b wCom qCom r2 reduced

/-- `Q`'s root and answer, `t`, the fold. -/
def kT (wCom : WCom d b) (qCom : QCom d b) (r1 : (E × E) × Chan) : ExceptT NOut Rpm.Comp NOut := do
  let r2 ← someOr ((tailQ Rpm.queryPermutation (instOf d b) (wOf d b) (claimOf b.2.1).bytes (readsOf d b) r1.1.1 r1.1.2
    qCom.commitment).run r1.2).run
    (stopB d b .commit)
  kV d b wCom qCom r2

/-- `Q`'s commitment. -/
def kQ (wCom : WCom d b) (r1 : (E × E) × Chan) : ExceptT NOut Rpm.Comp NOut := do
  let qCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (quotientShape (instOf d b).circuit)
    (qWordsOf (instOf d b) (wOf d b) r1.1.1 r1.1.2)) (stopB d b .commit)
  kT d b wCom qCom r1

/-- `W`'s root and answer, `α, γ`. -/
def kM (seed : Bytes) (wCom : WCom d b) : ExceptT NOut Rpm.Comp NOut := do
  let r1 ← someOr ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 seed (readsOf d b))).run
    (stopB d b .commit)
  kQ d b wCom r1

/-- `W`'s commitment. -/
def kW (seed : Bytes) : ExceptT NOut Rpm.Comp NOut := do
  let wCom ← someOr (LeanPcs.Prover.commit Rpm.queryPermutation (instOf d b).circuit.witnessShape
    (stackOf (instOf d b).circuit.witnessShape.n (wWordsOf (instOf d b).circuit (wOf d b)))) (stopB d b .commit)
  kM d b seed wCom

/-- **`after0` stage by stage.** -/
theorem after0_eq : after0 d b = (liftM (seedOf d b) : ExceptT NOut Rpm.Comp Bytes) >>= kW d b := rfl

/-- **A staged run's stops and outcome have `Q`.** -/
theorem alwaysN_bind {α : Type} {x : ExceptT NOut Rpm.Comp α} {f : α → ExceptT NOut Rpm.Comp NOut}
    {Q : NOut → Prop} (hx : AlwaysE x Q) (hf : ∀ a, Always (f a).run fun r ↦ Q (mergeE r)) :
    Always (x >>= f).run fun r ↦ Q (mergeE r) := by
  rw [ExceptT.run_bind]
  refine always_bind hx fun r hr ↦ ?_
  rcases r with e | a
  · exact hr e rfl
  · exact hf a

end Recursion.Complete

/-- info: 'Recursion.Complete.after0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.after0_eq

end
