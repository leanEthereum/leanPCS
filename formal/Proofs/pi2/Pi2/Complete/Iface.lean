module

public import Pi2.Sound
public import Spec.Pi2.Prover

/-!
# π2's completeness: the parts and how they meet

The honest prover (`Spec.Pi2.proveWith`) runs on the witness of its plan (`Spec.Pi2.Plan.witness`) and the public
reads off its ports (`Spec.Pi2.Plan.reads`), then `Spec.Pi2.streamWith` (`W`, `h`, `q`, `Q`, the fold) and the openings.
Completeness splits in three:

* **The witness** (`WitnessFacts`): whenever π1's recorded graph accepts π1's public input and stream with some claims,
  the plan's witness holds π2's relation (`Holds`: the copy argument balanced at every `γ`, `Pi2.Piop.Satisfies`, with
  the reads' scalars), and the reads are the claims' hashes (every claim hashed, none encoded by the contract).
* **The algebra** (`AlgebraFacts`): at any permutation, a witness holding π2's relation, the honest stream: off a few
  degenerate `α` (`alphaBad`) and, given `α`, a few `t`, the verifier reduces it; off the degenerate `α`, the claims of
  any reduction of it hold on the committed words and name the commitments.
* **The games**: the recursion's experiment traced at a permutation, the frame accepted off those events and the
  openings' refusals, the events' probabilities (`Recursion.Complete`).
-/

@[expose] public section

namespace Pi2.Complete

open Polynomial LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Spec Spec.Pi2 Pi2.Piop Pi2.Sound

/-- **The public scalars of the reads** as the verifier reads them (`readPublic`): the public input's four words, then
each read's. -/
def scalarsOf (spec : VerifierSpec) (publicInput reads : Bytes) : List E :=
  (((readPublic (m := Id) spec.reads (statementWords publicInput)).run' (Chan.init [] reads)).run.map (·.1)).getD []

/-- **The witness's polynomial**: the multilinear extension of its `B` coefficients, `W`'s words
(`Spec.Pi2.streamWith`), read at `t`'s digits (`Pi2.Sound.wPolyOf`). -/
noncomputable def wPoly (m : Nat) (w : Array K) : E[X] :=
  mlePoly m (tableOf (subsetSums m (Membership.coefficients m 0 (Membership.padTo w (2 ^ m)))).toList)

/-- **π2's relation** for a witness of `N` words and the public scalars: the copy argument balanced at every `γ`
(`Pi2.Piop.Satisfies`), `σ` the circuit's. -/
def Holds (c : Circuit) (w : Array K) (scalars : List E) : Prop :=
  w.size = 2 ^ c.logN ∧ Satisfies c (fun i ↦ c.sigma.getD i 0) scalars.toArray (wPoly c.logN w)

/-- **(A) The witness**: at each deployment of a fold and every π1 setup commitment, whenever π1's recorded graph
(what π2's circuit is compiled from) accepts a 32-byte public input and a stream with claims `claims`, the plan's
witness holds π2's relation with the reads' scalars, also with every public term (`Pi2.Sound.SatAll`: the zero
ports' terms too), its reads are the claims' hashes, the contract encodes no claim, and `σ` stays in `2 ^ extBasis`. -/
def WitnessFacts (fold : Fold) : Prop :=
  ∀ d ∈ Security.Recursion.deployments fold, ∀ (s : LeanPcs.Commitment) (publicInput stream : Bytes)
    (claims : List Bytes), publicInput.length = 32 →
    (Spec.Pi1.record d.pi1Shape s).run (Spec.Pi1.contractIv d.pi1Shape Security.Recursion.programIv s) publicInput
        stream = some claims →
    let plan := planAt d.fold d.pi1Shape Security.Recursion.programIv s
    let w := plan.witness (plan.words publicInput stream)
    plan.layout.calls = [] ∧ plan.reads w = (claims.map Frame.claimHash).flatten ∧
      Holds (adapt plan.layout) w (scalarsOf (VerifierSpec.of (adapt plan.layout)) publicInput (plan.reads w)) ∧
      SatAll (adapt plan.layout) (fun i ↦ (adapt plan.layout).sigma.getD i 0)
        (scalarsOf (VerifierSpec.of (adapt plan.layout)) publicInput (plan.reads w))
        (wPoly (adapt plan.layout).logN w) ∧
      ∀ i < 2 ^ (adapt plan.layout).logN, (adapt plan.layout).sigma.getD i 0 < 2 ^ extBasis

/-- **What the reduction draws up to `t`** at a permutation (`reduceAnyWith`'s head): none if the claim is not π2's or
the stream is short. -/
def headOf (π : KeccakState → Id KeccakState) (inst : Instance) (claim stream : Bytes) : Option Head :=
  match publicInputOf claim with
  | none => none
  | some publicInput =>
    let seed := Id.run (keccak256With π (inst.spec.fold.name ++ inst.iv ++ claim))
    let run : ChanM Id Head := do
      let (scalars, hashes, publicRoots) ← readPublic inst.spec.reads (statementWords publicInput)
      let (_, witnessRoot) ← nextRoot
      let witnessOod ← nextScalar
      let alpha ← sampleWith π
      let gamma ← sampleWith π
      let (_, quotientRoot) ← nextRoot
      let quotientOod ← nextScalar
      let t ← sampleWith π
      return ⟨scalars, hashes, publicRoots, witnessRoot, quotientRoot, witnessOod, quotientOod, alpha, gamma, t⟩
    (run.run' (Chan.init seed stream)).run

/-- **The degenerate `α`s** of a circuit: the positions' points `ω_i`, their tags' `ω_(σ(i))` and the public tags'
`ω_(τ_J)` (some `α + x` vanishes there: `h`'s denominators, the public side's). -/
def alphaBad (c : Circuit) : Finset E :=
  ((Finset.range (2 ^ c.logN)).image fun i ↦ kE (point i)) ∪
    ((Finset.range (2 ^ c.logN)).image fun i ↦ kE (point (c.sigma.getD i 0))) ∪
    ((VerifierSpec.of c).portTerms.map fun j ↦ kE (point j.tag)).toFinset

/-- **(B) The algebra**, for an instance of the fold whose circuit is shaped (`Pi2.Sound.Facts`; three hash reads, the
fold's rows, `σ` below `2^36`), 120 bytes of reads, a witness holding π2's relation with the reads' scalars with every
public term (`Pi2.Sound.SatAll`: `Holds` leaves out the zero public terms, whose tags `σ` may still reach), and the
honest stream at a permutation `g`: there are sets of degenerate `t`,
at most `2^28` for each `α` (`tBad`), such that

* off `alphaBad` and `tBad`, the verifier at `g` reduces the honest stream;
* off `alphaBad`, any reduction of it names `W`'s and `Q`'s commitments (their roots' bytes and out-of-domain
  answers), reads the reads' hashes, and its three claims hold on the committed words: `W`'s and `Q`'s
  (`Committed.claimAt`) and the setup's words (`setupWords`, their multilinear extension at the point). -/
def AlgebraFacts (fold : Fold) : Prop :=
  ∃ tBad : Circuit → E → Finset E, (∀ c α, (tBad c α).card ≤ 2 ^ 28) ∧
    ∀ (inst : Instance) (g : KeccakState → KeccakState) (claim reads : Bytes) (w : Array K) (publicInput : Bytes)
      stream wCom qCom head,
      inst.spec.fold = fold → Facts inst → publicInputOf claim = some publicInput →
      inst.spec.reads = [.hash, .hash, .hash] → inst.spec.logRow = foldLogRow fold → reads.length = 120 →
      (∀ i < 2 ^ inst.circuit.logN, inst.circuit.sigma.getD i 0 < 2 ^ extBasis) →
      Holds inst.circuit w (scalarsOf inst.spec publicInput reads) →
      SatAll inst.circuit (fun i ↦ inst.circuit.sigma.getD i 0) (scalarsOf inst.spec publicInput reads)
        (wPoly inst.circuit.logN w) →
      Id.run (streamWith (fun x ↦ pure (g x)) inst claim reads w) = some (stream, wCom, qCom) →
      headOf (fun x ↦ pure (g x)) inst claim stream = some head → head.alpha ∉ alphaBad inst.circuit →
      (head.t ∉ tBad inst.circuit head.alpha →
        ∃ reduced, Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim stream) = some reduced) ∧
      ∀ reduced, Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim stream) = some reduced →
        reduced.witnessRoot = LeanPcs.digestBytes wCom.commitment.root ∧
        reduced.witnessOod = wCom.commitment.oodValue ∧
        reduced.quotientRoot = LeanPcs.digestBytes qCom.commitment.root ∧
        reduced.quotientOod = qCom.commitment.oodValue ∧
        reduced.hashes.flatten = reads.take (40 * reduced.hashes.length) ∧
        reduced.witness.1.length = inst.circuit.witnessShape.n ∧
        reduced.witness.2 = (wCom.claimAt (Membership.toPoint _ reduced.witness.1)).value ∧
        reduced.setup.1.length = inst.circuit.setupShape.n ∧
        reduced.setup.2 =
          multilinearEval ((setupWords inst.circuit).toList.map ofK) reduced.setup.1 ∧
        reduced.quotient.1.length = (stackVars inst.circuit.logN).2.1 ∧
        reduced.quotient.2 = (qCom.claimAt (Membership.toPoint _ reduced.quotient.1)).value

/-- **What the block fold's reduction draws after `t`** at a permutation: `x`, after `P`'s four coefficients (none if
the claim is not π2's or the stream is short). -/
def blockXOf (π : KeccakState → Id KeccakState) (inst : Instance) (claim stream : Bytes) : Option E :=
  match publicInputOf claim with
  | none => none
  | some publicInput =>
    let seed := Id.run (keccak256With π (inst.spec.fold.name ++ inst.iv ++ claim))
    let run : ChanM Id E := do
      let _ ← readPublic inst.spec.reads (statementWords publicInput)
      let _ ← nextRoot
      let _ ← nextScalar
      let _ ← sampleWith π
      let _ ← sampleWith π
      let _ ← nextRoot
      let _ ← nextScalar
      let _ ← sampleWith π
      let _ ← nextScalars 4
      sampleWith π
    (run.run' (Chan.init seed stream)).run

/-- **(B) The algebra on the block fold** (S32): `AlgebraFacts`' statement, for a block-diagonal view, with two more
degenerate events the block fold's solved `σ(t)` adds, which depend on the witness (its polynomial `W` nonzero): `t` with
`W(t) = 0` (then `p₀ = (1 + x) u₀(x)` may vanish at every `x`, `u₀(0) = W(t)`) joins the degenerate `t`s (`tBad c w α`,
at most `2^29`), and the challenge `x` after `P`'s coefficients is degenerate in at most two values (`xBad c w α γ t`:
`x = 1`, or `u₀`'s root). -/
def AlgebraFactsBlock : Prop :=
  ∃ (tBad : Circuit → Array K → E → Finset E) (xBad : Circuit → Array K → E → E → E → Finset E),
    (∀ c w α, (tBad c w α).card ≤ 2 ^ 29) ∧ (∀ c w α γ t, (xBad c w α γ t).card ≤ 2) ∧
    ∀ (inst : Instance) (g : KeccakState → KeccakState) (claim reads : Bytes) (w : Array K) (publicInput : Bytes)
      stream wCom qCom head,
      inst.spec.fold = .block → Facts inst → publicInputOf claim = some publicInput →
      inst.spec.reads = [.hash, .hash, .hash] → inst.spec.logRow = foldLogRow .block →
      inst.spec.blockDiagonal = true → reads.length = 120 →
      (∀ i < 2 ^ inst.circuit.logN, inst.circuit.sigma.getD i 0 < 2 ^ extBasis) →
      Holds inst.circuit w (scalarsOf inst.spec publicInput reads) →
      SatAll inst.circuit (fun i ↦ inst.circuit.sigma.getD i 0) (scalarsOf inst.spec publicInput reads)
        (wPoly inst.circuit.logN w) → wPoly inst.circuit.logN w ≠ 0 →
      Id.run (streamWith (fun x ↦ pure (g x)) inst claim reads w) = some (stream, wCom, qCom) →
      headOf (fun x ↦ pure (g x)) inst claim stream = some head → head.alpha ∉ alphaBad inst.circuit →
      (head.t ∉ tBad inst.circuit w head.alpha →
        (∀ x, blockXOf (fun x ↦ pure (g x)) inst claim stream = some x →
          x ∉ xBad inst.circuit w head.alpha head.gamma head.t) →
        ∃ reduced, Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim stream) = some reduced) ∧
      ∀ reduced, Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim stream) = some reduced →
        reduced.witnessRoot = LeanPcs.digestBytes wCom.commitment.root ∧
        reduced.witnessOod = wCom.commitment.oodValue ∧
        reduced.quotientRoot = LeanPcs.digestBytes qCom.commitment.root ∧
        reduced.quotientOod = qCom.commitment.oodValue ∧
        reduced.hashes.flatten = reads.take (40 * reduced.hashes.length) ∧
        reduced.witness.1.length = inst.circuit.witnessShape.n ∧
        reduced.witness.2 = (wCom.claimAt (Membership.toPoint _ reduced.witness.1)).value ∧
        reduced.setup.1.length = inst.circuit.setupShape.n ∧
        reduced.setup.2 =
          multilinearEval ((setupWords inst.circuit).toList.map ofK) reduced.setup.1 ∧
        reduced.quotient.1.length = (stackVars inst.circuit.logN).2.1 ∧
        reduced.quotient.2 = (qCom.claimAt (Membership.toPoint _ reduced.quotient.1)).value

end Pi2.Complete

end
