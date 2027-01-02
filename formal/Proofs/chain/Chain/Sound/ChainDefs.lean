module

public import Chain.Sound.NeedsSetup
public import Pi2.Sound.ChainDefs

/-!
# The bad answers of π2's Fiat-Shamir chain on a target

This file generalizes the bad answers of `Pi2.Sound.ChainDefs` to a target. The first setup commitment is the honest
commitment of the target's table (`c1Of`, `fixedBad`).
-/

@[expose] public section

namespace Chain.Target

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Sound
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Chain PcsUse.Rate

variable (T : Target)

/-- π2's instance at the first setup commitment, with a default for π2's own setup (the bad sets read the circuit
only). -/
def instOf (c1 : Spec.LeanPcs.Commitment) : Instance := T.instanceAt ⟨c1, default, []⟩

/-- The first setup commitment as the answers `A` give it, which is leanPCS's honest commitment of the target's
table recomputed. -/
def c1Of (A : Bytes → Option Spec.LeanPcs.Digest320) : Option Spec.LeanPcs.Commitment :=
  honestCommitOf A T.shape T.words

/-- Round `j`'s bad answers. The message `m` is a chain message whose `j` previous messages and label `H` gives, `H`
gives the first setup commitment, and with a choice of words among the candidates under the named roots, the
challenges of `a` are in round `j`'s bad set. -/
def BadAt2 (j : ℕ) (H : RateEvals) (m : Bytes) (a : RateAns) : Prop :=
  m.getLast? = some LeanPcs.chainTag ∧ ∃ lab prev, walk H j m.dropLast = some (lab, prev) ∧
    ∃ c1, T.c1Of (LeanPcs.Protocol.Rpm.lookupEval (digests H)) = some c1 ∧
    ∃ P, labelInput T.fold lab = some P ∧
    ∃ ws, List.Forall₂ (· ∈ ·) ws ((chainSpec T.fold).choiceList H (prev.map Prod.fst ++ [m.dropLast])) ∧
      roundBad T.fold badSets (T.instOf c1) (statementWords P)
        (Pi2.Sound.streamOf (prev.map Prod.fst ++ [m.dropLast])) (prev.map fun p ↦ rateOf p.2)
        (wordsAs _ (ws.getD 0 none)) (wordsAs _ (ws.getD 1 none)) j (chalsOf (chalCount j) a)

/-- The chain's bad answers. -/
def chainBad2 : RateBadSet := fun H m a ↦ ∃ j < roundCount T.fold, T.BadAt2 j H m a

/-- A chain hash's answer is bad when its state starts a leaf of the first setup commitment. -/
def fixedBad : RateBadSet := fun _ m a ↦
  m.getLast? = some LeanPcs.chainTag ∧ stateOfA a ∈ leafHeads T.shape T.words

/-- The transcript's bad rate answers. -/
def allBad2 : RateBadSet := fun H m a ↦
  T.chainBad2 H m a ∨ allBad (chainSpec T.fold) (rTriv T.fold) H m a ∨ T.fixedBad H m a

end Chain.Target

end
