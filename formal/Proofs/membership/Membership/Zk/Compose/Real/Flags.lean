-- New here: `hybW1`'s masked prover with the flags of the runs where it parts from the deployed prover.
module

public import Membership.Zk.Compose.Real.Unif
public import Membership.Zk.Compose.Real.Hides

/-!
# The masked prover's flags

`hybW1`'s masked prover (`maskedG`) parts from the deployed one only at a reported run (`unifCoupling_at`). Where the
report is not one of `α ∈ alphaBad` or `t = 1`, the masked prover's own run shows it (`KFlags`):

* `sn`: the challenge `s` is in `sNear`;
* `ws`, `ts`: `W`'s or `T`'s stopped opening gives none at a point that hides the data.

`maskedFl` is the masked prover's run up to its openings, giving the flags.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec Spec.LeanPcs Security.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics
  LeanVM.Arithmetization LeanPcs.Field
open _root_.LeanPcs hiding Statement
open LeanPcs.Zk.Masked Spec.LeanPcs.Prover LeanPcs.Prover Spec.Membership
open _root_.LeanPcs hiding Statement
open LeanVM.Prover (grindTries)
open Membership.Zk.W (wZkLayout wHides)
open Membership.Zk.T (tZkLayout)

/-! ## The flags -/

/-- **The flags of a run of the masked prover**: `s ∈ sNear`, `W`'s or `T`'s stopped opening none at a point that
hides the data. -/
structure KFlags where
  sn : Bool
  ws : Bool
  ts : Bool

/-- Some flag is raised. -/
def KFlags.any (f : KFlags) : Bool := f.sn || f.ws || f.ts

/-- No flag. -/
def KFlags.none : KFlags := ⟨false, false, false⟩

section G

variable {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
  (lift : ∀ {α : Type}, Rpm.Comp α → m α) (index : Index)

/-- **The masked prover's run after `T`'s commitment, with its flags**: `s` (`sn`), the verifier's claims, the
stopped openings of `W` and `T` (`ws`, `ts`) and the index's opening between them. -/
noncomputable def tailFl (statement : Statement) (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩))
    (cols : Columns) (wC : Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩)
    (tC : Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) (ch : Chain) : m KFlags := do
  let (s, _) ← (ch.absorb (Spec.LeanPcs.digestBytes tC.commitment.root)).sampleWith π
  let revealed := revealedAt index cols.uC cols.vC s
  (fun f ↦ { f with sn := decide (s ∈ sNear) || f.sn }) <$>
    match ← verifyWith π (indexComOfG index idx) statement (streamOf wC.commitment tC.commitment revealed)
      index.circuit.logRows with
    | none => pure KFlags.none
    | some (cm, claims) => do
      let wO ← zkProveStopH wZkLayout H π wC (wPointOf claims.witness.point) grindTries
      let _ ← indexOpenG H π index idx (some (cm, claims))
      let tO ← zkProveStopH tZkLayout H π tC (tPointOf claims.copy.point) grindTries
      pure ⟨false, wHides (wPointOf claims.witness.point) && wO.isNone,
        wHides (tPointOf claims.copy.point) && tO.isNone⟩

/-- **The masked prover's run up to its openings, with its flags** (`maskedG`'s steps, `s` drawn in sight). -/
noncomputable def maskedFl (statement : Statement) (cells : Array K) : m KFlags := do
  let (idx, cols) ← prefixG H lift index cells
  let wMasks ← lift (Rpm.liftCoins (uniformTable (wDataVars + 2)))
  match ← maskedCommitH wZkLayout H (n := wDataVars) Spec.Frame.logInvRate (wDataOf cols) wMasks with
  | none => pure KFlags.none
  | some wC => do
    let (alpha, ch) ← alphaWith π statement (indexComOfG index idx) wC.commitment
    let data := tDataAtG index statement cols alpha
    let tMasks ← lift (Rpm.liftCoins (uniformTable (tDataVars + 2)))
    match ← maskedCommitH tZkLayout H (n := tDataVars) Spec.Frame.logInvRate (tWordsOf data) tMasks with
    | none => pure KFlags.none
    | some tC => tailFl H π index statement idx cols wC tC ch

end G

end Membership.Zk.Compose

end
