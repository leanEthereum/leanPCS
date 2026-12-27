-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from `Security/Membership.lean` (membership
-- v5g's knowledge-soundness statement), for v5p at `2^23` rows and any circuit.
module

public import Security.Membership
public import Security.Contracts
public import Spec.Plain.Circuit

/-!
# v5p's knowledge-soundness statement

In the random-permutation model (`Security/Rpm.lean`), for v5p (`Spec.Plain`) at `2^23` rows and **any circuit** of
membership's gate, given by its padded wiring `σ`: its PIOP contract run in a proof frame (`Security.Frame`), the
circuit's index committed honestly by leanPCS over the permutation (`setup σ`), every sponge call of the game (the
transcript's chain, domain byte `0x02`; leanPCS's trees and the frame's `pcs_statement`, SHAKE256-320) a call of the
permutation. The relation is the circuit's (`Spec.Plain.Satisfies σ`): the extractor returns numbered
cells holding every gate, every copy and the pins at the statement's words.

**Knowledge soundness** (`KnowledgeSoundness σ`): a straight-line extractor reads the statement, the frame and the
queries the setup and the adversary made, and finds satisfying cells whenever the frame is accepted, but with
probability `ksBound Q`, a sum of named terms (membership's, at v5p's sizes: `W` and the index `2^25` words, `T`
`2^28`, `2^25` cells). No running time is asked of the extractor.

The adversary, the frame and the outcome are membership's types (`Security.Membership.Adversary`, `Outcome`); the
statement a frame names is membership's (`statementOf`: its `msg`, its key); so are the bound's sizes that do not
depend on the rows (`Security.Membership.checkCalls`, `listW`, `listT`, `badT`, `badR`, `oodCount`).
-/

@[expose] public section

namespace Plain.Model

open Spec Spec.Field Spec.Keccak Security
open Spec.Membership (Statement)
open Security.Membership (Adversary Outcome statementOf checkCalls listW listT badT badR oodCount)

variable (sigma : Array Nat)

/-! ## v5p in the model -/

/-- **The setup**: the circuit's index committed by leanPCS over the random permutation, and the calls it made. -/
def setup : Rpm.Comp (Option Spec.LeanPcs.Commitment × Rpm.Log) :=
  Frame.honestCommitment Spec.Plain.plainIndexShape (Spec.Plain.plainIndexWords sigma)

/-- **The plain PIOP contract in the model**, at the index commitment `index`: the plain verifier over the random
permutation (`Spec.Plain.plainVerifyFrameWith`), returning `pcs_statement` of its three claims, computed over the
permutation. -/
def piop (index : Spec.LeanPcs.Commitment) (input : Bytes) : Rpm.Comp (Option Bytes) := do
  match ← Spec.Plain.plainVerifyFrameWith Rpm.queryPermutation index input with
  | none => pure none
  | some claims => some <$> Frame.idealPcsStatement claims

/-- **A plain frame accepted**: `Frame.frameAccepts` with the plain PIOP contract at `index`. -/
def accepts (index : Spec.LeanPcs.Commitment) (attempt : Frame.Attempt) : Rpm.Comp Bool :=
  Frame.frameAccepts (piop index) Frame.idealPcsStatement attempt.data attempt.openings

/-- **A deployed index commitment is the circuit's honest one**: leanPCS's commitment with Keccak-f[1600] of the
words the game's setup commits (`plainIndexWords σ`, `2^25` words). The theorems are in the model, where the setup
commits honestly; a deployment's constant `c` is the game's when this holds (an evaluated fact, as membership's
`Security.Contracts.MembershipIndexIsDeployed`). -/
def IndexIsDeployed (c : Spec.LeanPcs.Commitment) : Prop :=
  Security.Contracts.keccakCommitment Spec.Plain.plainIndexShape (Spec.Plain.plainIndexWords sigma) = some c

/-! ## Knowledge soundness -/

/-- **The witness**: the circuit's cells by number (cell `4r + j` role `j` of row `r`). -/
abbrev Cells : Type := Nat → K

/-- **A straight-line extractor**: cells from the statement, the frame's data and the queries of the setup and the
adversary (coins and calls) with their answers, oldest first. -/
abbrev Extractor : Type := Statement → Bytes → Rpm.Log → Cells

/-- **The extractor finds a witness** for a frame: the frame names a resolved claim, and the extracted cells satisfy
the circuit `σ` at its statement's words. -/
def Extracts (extractor : Extractor) (data : Bytes) (log : Rpm.Log) : Prop :=
  ∃ claim, Spec.Frame.resolvedClaim data = some claim ∧
    Spec.Plain.Satisfies sigma (statementOf claim).words (extractor (statementOf claim) data log)

/-- **The knowledge-soundness experiment**: the setup, the adversary given the index commitment (its queries
recorded), then the frame checked (`accepts`). An index with no commitment makes the frame rejected. -/
def knowledgeSoundnessExperiment (adversary : Adversary) : Rpm.Comp Outcome := do
  let (index, setupLog) ← setup sigma
  match index with
  | none => return ⟨default, setupLog, false⟩
  | some index =>
    let (attempt, log) ← Frame.recorded (adversary index)
    let accepted ← accepts index attempt
    return ⟨attempt, setupLog ++ log, accepted⟩

/-- **The adversary breaks knowledge soundness**: the frame is accepted and the extractor finds no witness. -/
def BreaksKnowledgeSoundness (extractor : Extractor) (outcome : Outcome) : Prop :=
  outcome.accepted = true ∧ ¬ Extracts sigma extractor outcome.attempt.data outcome.log

/-! ### The knowledge-soundness bound, term by term -/

/-- **The setup's calls**: the index's honest commitment (leanPCS's `commitCost` at its `2^25` words). -/
def setupCalls : Nat := 5 * 2 ^ 20 + 25

/-- **The game's calls** at `Q` calls of the adversary: the setup's, the adversary's, the frame check's (membership's
`checkCalls`). -/
def gameCalls (Q : Nat) : Nat := setupCalls + Q + checkCalls

/-- **The index's honest opening's calls** (leanPCS's `openCost` at `2^25` words), charged only in the reduction that
extracts the index's words from its commitment. -/
def indexOpenCalls : Nat := 1680704168

/-- **`α`'s bad values**: `E1 = 2 · 2^25 + d + 4 ≤ 3 · 2^25 + 4` (`2^25` cells). -/
def badAlpha : Nat := 3 * 2 ^ 25 + 4

/-- **`s`'s bad values**: the identity's degree `D2 = 4 n' = 2^26`. -/
def badS : Nat := 2 ^ 26

/-- **The bad challenges of one chain message**, each round's bad values times its commitments' words (`t`'s and `r`'s
bad values, `badT` and `badR`, and the words `listW`, `listT`, membership's). -/
def chainCount : Nat := badAlpha * listW + badS * (listW * listT) + badT * (listW * listT) + badR * (listW * listT)

/-- **The chain**: each call's answer is a challenge in its round's bad set, or a coordinate in an out-of-domain
event's, `chainCount + oodCount` of `2^192` (`oodCount` membership's: leanPCS's level-0 lists, `86` at `W`'s `2^25`
words and `58` at `T`'s `2^28`, are membership's). -/
def chainTerm (Q : Nat) : Rat := (gameCalls Q : Rat) * (chainCount + oodCount) / 2 ^ 192

/-- **The chain's states and the roots' words** (`7 |H| + 2` digests of `2^320`). -/
def stateTerm (Q : Nat) : Rat := (gameCalls Q : Rat) * (7 * gameCalls Q + 2) / 2 ^ 320

/-- **The frame's `h40` statement collision** (SHAKE256-320, 320 bits). -/
def frameTerm (Q : Nat) : Rat := (gameCalls Q : Rat) ^ 2 / 2 ^ 320

/-- **The openings' extraction**: leanPCS's at each of the three claims, on the setup's, the adversary's, the PIOP
contract's (`2^9`) and three verifications' calls. -/
def openingsTerm (Q : Nat) : Rat :=
  3 * Security.LeanPcs.extractionBound (setupCalls + Q + (2 ^ 9 + 3 * (2 ^ 15 - 2)))

/-- **The index's words extracted from its honest commitment**: leanPCS's completeness and extraction of an honest
opening at a uniform point, and Schwartz–Zippel at `2^25` words. -/
def indexTerm (Q : Nat) : Rat :=
  Security.LeanPcs.completenessBound Q + Security.LeanPcs.extractionBound (setupCalls + Q + indexOpenCalls) +
    25 / 2 ^ 192

/-- **The permutation's model**: capacity collisions, in the chain's and the frame's games, and the lazy sampling (the
last chain step's rate answer's included). -/
def modelTerm (Q : Nat) : Rat :=
  2 * ((gameCalls Q : Rat) * (2 * gameCalls Q) / 2 ^ 512) + 6 * ((gameCalls Q : Rat) ^ 2 / 2 ^ 508)

/-- **The knowledge-soundness bound** at `Q` calls of `π`, `π⁻¹`, the sum of its terms. -/
def ksBound (Q : Nat) : Rat :=
  chainTerm Q + stateTerm Q + frameTerm Q + openingsTerm Q + indexTerm Q + modelTerm Q

/-- **Knowledge soundness of v5p for the circuit `σ`**, for the extractor `extractor`: an adversary of at most `Q`
calls of `π`, `π⁻¹` on every path, whatever the index commitment, makes a frame accepted from which the extractor
finds no satisfying cells with probability at most `ksBound Q`. -/
def KnowledgeSoundness (extractor : Extractor) : Prop :=
  ∀ (adversary : Adversary) (Q : Nat), (∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment sigma adversary)) (BreaksKnowledgeSoundness sigma extractor) ≤
      ksBound Q

end Plain.Model

end
