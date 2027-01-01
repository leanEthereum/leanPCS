module

public import Chain.Complete.Needs.Staged

/-!
# π2's staged prover, one named stage a step

`after0` is a chain of named stages (`after0_eq`).
-/

@[expose] public section

open Security

namespace Chain.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (bytecodeWords)
open Pi2.Complete.Alg (wWordsOf)
open Pi2.Sound (quotientShape)
open PcsUse (Always always_bind)
open PcsUse.Honest (someOr mergeE AlwaysE)

variable (T : Target) (b : B0)

/-- The label's hash. -/
abbrev seedOf : Rpm.Comp Bytes :=
  Spec.Chain.chainStateWith Rpm.queryPermutation
    ((instOf T b).spec.fold.name ++ (instOf T b).iv ++ b.claim.bytes)

/-- `W`'s committed table. -/
abbrev WCom : Type := Spec.LeanPcs.Prover.Committed (instOf T b).circuit.witnessShape
/-- `Q`'s committed table. -/
abbrev QCom : Type := Spec.LeanPcs.Prover.Committed (quotientShape (instOf T b).circuit)
/-- The setup's committed table. -/
abbrev SCom : Type := Spec.LeanPcs.Prover.Committed (instOf T b).circuit.setupShape

/-- The frame check, then the outcome. -/
def kF (r2 : Unit × Chan) (reduced : Reduced) (pw ps pq : Bytes) : ExceptT NOut Rpm.Comp NOut := do
  let pi2 : Spec.Pi2.Proof :=
    ⟨r2.2.data, (((instOf T b).claims reduced).drop (instOf T b).innerCalls.length).zip [pw, ps, pq]⟩
  let r ← (checkTWith Rpm.queryPermutation T b.setup (frameOf b.claim b.proof pi2) : Rpm.Comp _)
  pure ⟨⟨if r.2 then .accepted else .frameFailure, true, r.1, (instOf T b).circuit⟩, none⟩

/-- `Q`'s opening. -/
def kPQ (qCom : QCom T b) (r2 : Unit × Chan) (reduced : Reduced) (pw ps : Bytes) : ExceptT NOut Rpm.Comp NOut := do
  let pq ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation qCom (Membership.toPoint _ reduced.quotient.1))
    (stopB T b .qProve)
  kF T b r2 reduced pw ps pq

/-- The setup's opening. -/
def kPS (qCom : QCom T b) (r2 : Unit × Chan) (reduced : Reduced) (sCom : SCom T b) (pw : Bytes) :
    ExceptT NOut Rpm.Comp NOut := do
  let ps ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation sCom (Membership.toPoint _ reduced.setup.1))
    (stopB T b .sProve)
  kPQ T b qCom r2 reduced pw ps

/-- `W`'s opening. -/
def kPW (wCom : WCom T b) (qCom : QCom T b) (r2 : Unit × Chan) (reduced : Reduced) (sCom : SCom T b) :
    ExceptT NOut Rpm.Comp NOut := do
  let pw ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation wCom (Membership.toPoint _ reduced.witness.1))
    (stopB T b .wProve)
  kPS T b qCom r2 reduced sCom pw

/-- The setup's commitment. -/
def kS (wCom : WCom T b) (qCom : QCom T b) (r2 : Unit × Chan) (reduced : Reduced) :
    ExceptT NOut Rpm.Comp NOut := do
  let sCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (instOf T b).circuit.setupShape
    (setupWords (instOf T b).circuit)) (stopB T b .commit)
  kPW T b wCom qCom r2 reduced sCom

/-- The verifier's reduction of the stream. -/
def kV (wCom : WCom T b) (qCom : QCom T b) (r2 : Unit × Chan) : ExceptT NOut Rpm.Comp NOut := do
  let reduced ← someOr ((instOf T b).verifyWith Rpm.queryPermutation b.claim.bytes r2.2.data)
    (stopB T b .verify)
  kS T b wCom qCom r2 reduced

/-- `Q`'s root, `t`, the fold. -/
def kT (wCom : WCom T b) (qCom : QCom T b) (r1 : (E × E) × Chan) : ExceptT NOut Rpm.Comp NOut := do
  let r2 ← someOr ((tailQ Rpm.queryPermutation (instOf T b) (wOf T b) b.claim.bytes
      (readsOf T b) r1.1.1 r1.1.2
    qCom.commitment).run r1.2).run
    (stopB T b .commit)
  kV T b wCom qCom r2

/-- `Q`'s commitment. -/
def kQ (wCom : WCom T b) (r1 : (E × E) × Chan) : ExceptT NOut Rpm.Comp NOut := do
  let qCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (quotientShape (instOf T b).circuit)
    (qWordsOf (instOf T b) (wOf T b) r1.1.1 r1.1.2)) (stopB T b .commit)
  kT T b wCom qCom r1

/-- `W`'s root, `α, γ`. -/
def kM (seed : Bytes) (wCom : WCom T b) : ExceptT NOut Rpm.Comp NOut := do
  let r1 ← someOr ((midWQ Rpm.queryPermutation wCom.commitment).run (chan0 seed (readsOf T b))).run
    (stopB T b .commit)
  kQ T b wCom r1

/-- `W`'s commitment. -/
def kW (seed : Bytes) : ExceptT NOut Rpm.Comp NOut := do
  let wCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (instOf T b).circuit.witnessShape
    (stackOf (instOf T b).circuit.witnessShape.n (wWordsOf (instOf T b).circuit (wOf T b)))) (stopB T b .commit)
  kM T b seed wCom

/-- `after0` stage by stage. -/
theorem after0_eq : after0 T b = (liftM (seedOf T b) : ExceptT NOut Rpm.Comp Bytes) >>= kW T b := rfl

/-- A staged run's stops and outcome have `Q`. -/
theorem alwaysN_bind {α : Type} {x : ExceptT NOut Rpm.Comp α} {f : α → ExceptT NOut Rpm.Comp NOut}
    {Q : NOut → Prop} (hx : AlwaysE x Q) (hf : ∀ a, Always (f a).run fun r ↦ Q (mergeE r)) :
    Always (x >>= f).run fun r ↦ Q (mergeE r) := by
  rw [ExceptT.run_bind]
  refine always_bind hx fun r hr ↦ ?_
  rcases r with e | a
  · exact hr e rfl
  · exact hf a

end Chain.Complete

end
