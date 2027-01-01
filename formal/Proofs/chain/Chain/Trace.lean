module

public import LeanPCS.Security.Middle
public import Pi2.Sound.Trace

/-!
# π2 on M, the frame check traced

The chain's frame check (`Security.Middle.frameAccepts`) checks the frame's input, then runs π2's check at the instance
compiled from M's recording. `acceptsT` returns what π2's check reads from the permutation. `Pi2Good` holds when M's
recorded reading at Keccak-f[1600], on the frame's input and the stream that π2's extractor reads from `W`, returns
three claims with the `h40` hashes of π2's stream. `Pi2Fails` is an accepted frame with π2's own claims declared last
where `Pi2Good` does not hold. `OuterSound` bounds it by `Security.Recursion.pi2Bound`.
-/

open LeanPCS

@[expose] public section

namespace Chain

open Security Security.Middle
open Pi2.Sound (Reads TraceOutcome blockOk)

/-- The frame check at an instance, traced. It returns π2's reduction and, where the
contract's statement is the frame's, the openings' verdicts. -/
def acceptsT (inst : Spec.Pi2.Instance) (a : Frame.Attempt) : Rpm.Comp (Option Reads) :=
  match Spec.Frame.piopInput a.data, Spec.Frame.statement a.data with
  | some input, some statement => do
    match ← reduceFrame inst input with
    | none => pure (some ⟨none, none⟩)
    | some reduced =>
      if Recursion.statementOf inst reduced = statement then do
        let verdicts ← a.openings.mapM fun (claim, proof) ↦
          Spec.LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate claim proof
        pure (some ⟨some reduced, some verdicts⟩)
      else pure (some ⟨some reduced, none⟩)
  | _, _ => pure none

/-- π2's verdict from what the check read, as in `Pi2.Sound.verdict`. -/
def verdict (inst : Spec.Pi2.Instance) (a : Frame.Attempt) : Option Reads → Bool
  | some ⟨some reduced, some verdicts⟩ =>
    match Spec.Frame.piopInput a.data, Spec.Frame.statement a.data with
    | some _, some statement =>
      decide (Recursion.statementOf inst reduced = statement) && blockOk statement a.openings verdicts
    | _, _ => false
  | _ => false

/-- The traced experiment runs the setups, the adversary with its calls recorded, and the traced frame check. -/
def experimentT (d : Deployment) (fold : Spec.Pi2.Fold) (a : FrameAdversary) : Rpm.Comp TraceOutcome := do
  let some s ← chainSetup d fold | return ⟨none, default, [], none⟩
  let (attempt, calls) ← Frame.recorded (a s)
  let reads ← acceptsT (d.instanceAt fold s) attempt
  return ⟨some s, attempt, s.log ++ calls, reads⟩

/-- The traced outcome's verdict checks the frame's input, then π2's verdict. -/
def accepted (d : Deployment) (fold : Spec.Pi2.Fold) (o : TraceOutcome) : Bool :=
  match o.setup with
  | some s => (inputOf d o.attempt.data).isSome && verdict (d.instanceAt fold s) o.attempt o.reads
  | none => false

/-- π2's part holds when M's recorded reading at F's root, on the frame's input and the stream of π2's extractor,
returns claims with the `h40` hashes that π2's verifier read from its stream. -/
def Pi2Good (d : Deployment) (fold : Spec.Pi2.Fold) (pcs : LeanPcs.CommitmentExtractor) (o : TraceOutcome) :
    Prop :=
  ∃ s reduced i stream claims, o.setup = some s ∧ o.reduced = some reduced ∧ inputOf d o.attempt.data = some i ∧
    extractStream d fold s pcs o.attempt.data o.log = some stream ∧
    Id.run (d.claimsWith .recorded Spec.keccakPerm s.fixed i stream) = some claims ∧
    reduced.hashes = claims.toList.map Spec.Frame.claimHash

/-- π2 fails when the frame is accepted with π2's own claims declared last and π2's part does not hold. -/
def Pi2Fails (d : Deployment) (fold : Spec.Pi2.Fold) (pcs : LeanPcs.CommitmentExtractor) (o : TraceOutcome) :
    Prop :=
  accepted d fold o = true ∧
    (∃ s reduced, o.setup = some s ∧ o.reduced = some reduced ∧
      o.declared.drop (o.declared.length - ((d.instanceAt fold s).claims reduced).length) =
        (d.instanceAt fold s).claims reduced) ∧
    ¬ Pi2Good d fold pcs o

/-- π2's soundness on M. An adversary of at most `q` calls makes π2 fail with probability at most
`pi2Bound fold q`. -/
def OuterSound (d : Deployment) (fold : Spec.Pi2.Fold) (pcs : LeanPcs.CommitmentExtractor) : Prop :=
  ∀ a q, Budget a q → probability (experimentT d fold a) (Pi2Fails d fold pcs) ≤ Recursion.pi2Bound fold q

/-- M's recorded reading with Keccak-f[1600] in the model's monad makes no call and returns its value in `Id`. -/
def RecordedPure (m : Protocol) : Prop :=
  ∀ root i stream, m.claimsWith (n := Rpm.Comp) .recorded Spec.Frame.keccakPermutation root i stream =
    pure (Id.run (m.claimsWith .recorded Spec.keccakPerm root i stream))

end Chain

end
