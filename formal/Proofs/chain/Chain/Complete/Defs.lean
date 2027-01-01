module

public import Chain.Target
public import PcsUse.Honest
public import Chain.Natural
public import Pi2.Complete.Iface
public import Pi2.Sound.CircuitSound
public import Pi2.Sound.CircuitSetup
public import Pi2.Eval.Sound.Checks
public import PcsUse.Sponge

/-!
# What π2's completeness on π1 takes

`AlgebraClaims`: the claims half of a fold's algebra, from its facts (`algebraClaims_values`, `algebraClaims_block`).
`Pi1Honest` states the facts of π1's deployment and of its honest prover (`Pi1Prover`) that the proof takes.
-/

@[expose] public section

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open Security.Recursion

open Pi2.Complete Pi2.Sound in
/-- **The algebra's claims half, for a fold**: an instance of the fold, shaped (`Facts`, three hash reads, its rows,
`blockCheck`), a witness holding π2's relation with every public term and of nonzero polynomial, the honest stream at a
permutation `g`: off a degenerate `α`, any reduction of it gives `Pi2.Complete.HonestClaims`. From
`AlgebraFacts .values` (`algebraClaims_values`) and `AlgebraFactsBlock` (`algebraClaims_block`). -/
def AlgebraClaims (F : Fold) : Prop :=
  ∀ (inst : Instance) (g : KeccakState → KeccakState) (claim reads : Bytes) (w : Array K) (publicInput : Bytes)
    stream wCom qCom head,
    inst.spec.fold = F → Facts inst → Spec.Pi2.publicInputOf claim = some publicInput →
    inst.spec.reads = [.hash, .hash, .hash] → inst.spec.logRow = foldLogRow F → blockCheck F inst.circuit = true →
    reads.length = 120 → (∀ i < 2 ^ inst.circuit.logN, inst.circuit.sigma.getD i 0 < 2 ^ extBasis) →
    Holds inst.circuit w (scalarsOf inst.spec publicInput reads) →
    SatAll inst.circuit (fun i ↦ inst.circuit.sigma.getD i 0) (scalarsOf inst.spec publicInput reads)
      (wPoly inst.circuit.logN w) → wPoly inst.circuit.logN w ≠ 0 →
    Id.run (streamWith (fun x ↦ pure (g x)) inst claim reads w) = some (stream, wCom, qCom) →
    headOf (fun x ↦ pure (g x)) inst claim stream = some head → head.alpha ∉ alphaBad inst.circuit →
    ∀ reduced, Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim stream) = some reduced →
      HonestClaims inst reads wCom qCom reduced

/-- **D8t's claims half** from its algebra's facts. -/
theorem algebraClaims_values (ha : Pi2.Complete.AlgebraFacts .values) : AlgebraClaims .values := by
  intro inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl _ hrl hs hh hsat _ hstr hhd ha' reduced hv
  obtain ⟨_, -, hA⟩ := ha
  exact (hA inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl hrl hs hh hsat hstr hhd ha').2
    reduced hv

/-- **The block fold's claims half** from its algebra's facts. -/
theorem algebraClaims_block (ha : Pi2.Complete.AlgebraFactsBlock) : AlgebraClaims .block := by
  intro inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl hb hrl hs hh hsat hnz hstr hhd ha'
    reduced hv
  obtain ⟨_, _, -, -, hA⟩ := ha
  exact (hA inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl hb hrl hs hh hsat hnz hstr hhd
    ha').2 reduced hv

end

open Security Security.Pi1 Spec Spec.Pi2
open PcsUse.Honest (FComp embed)

/-- What π1's honest prover gives π2's completeness. -/
structure Pi1Prover (d : Deployment) : Prop where
  /-- The honest prover at Keccak-f[1600] draws coins and calls the permutation forward only. -/
  forward : ∀ root i u, ∃ c : FComp (Option Pi1.Proof), embed c = d.honest Frame.keccakPermutation root i u
  /-- The honest prover at Keccak-f[1600] makes at most `9 · 2^30` calls. -/
  cost : ∀ root i u, (d.honest Frame.keccakPermutation root i u).QueryCostAtMost Rpm.permutationCallCost (9 * 2 ^ 30)

/-- What π1's deployment and honest prover give π2's completeness. -/
structure Pi1Honest (d : Deployment) : Prop extends Pi1Prover d where
  /-- The fixed table's shape is valid at leanPCS's rate. -/
  shape : d.fixedShape.Valid ∧ d.fixedShape.logInvRate = LeanPcs.logInvRate
  /-- Both readings at Keccak-f[1600] are values. -/
  readings : ∀ (r : Reading) root i stream,
    d.claimsWith (n := Rpm.Comp) r Frame.keccakPermutation root i stream =
      pure (Id.run (d.claimsWith r keccakPerm root i stream))

/-- What the target's circuits are at every first-setup root. -/
structure Deployed (T : Target) : Prop where
  facts : ∀ st : Recursion.Setup, Pi2.Sound.Facts (T.instanceAt st)
  fold : ∀ s, (VerifierSpec.of (T.circuitAt s)).fold = T.fold
  reads : ∀ s, (T.circuitAt s).reads = List.replicate 3 .hash
  logRow : ∀ s, (VerifierSpec.of (T.circuitAt s)).logRow = Pi2.Sound.foldLogRow T.fold
  blockDiag : ∀ s, Pi2.Sound.blockCheck T.fold (T.circuitAt s) = true

/-- The plan's witness is not zero at every first-setup root. -/
def WitnessNonzero (T : Target) : Prop :=
  ∀ (s : Spec.LeanPcs.Commitment) (publicInput stream : Bytes),
    let plan := T.planAt s
    Pi2.Complete.wPoly (adapt plan.layout).logN (plan.witness (plan.words publicInput stream)) ≠ 0

end Chain.Complete

end
