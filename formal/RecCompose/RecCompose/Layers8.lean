-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. `Layers7.lean`'s port of `Part1.lean`'s `Pi2Extraction`, `Pi2Layers`,
-- `recKnowledgeSoundness2_of_layers` for π2v8's experiment (`RecStatement/Security8.lean`).
import RecCompose.Pi2V8b
import RecCompose.Part1
import RecCompose.CallsPure8
import RecStatement.Security8

/-!
# π2v8's part: `RecKnowledgeSoundness28`, from π2v8's layers

The concrete experiment of `Pi2V7.lean`'s abstract `Pi2Exp` (`pi2Exp8 D`: `recSoundnessExperiment8`, the contract's
acceptance, `W`'s candidates as stacks, the statement `(input, public scalars)` of π2v8's run, the setup's roots);
`Pi2Extraction8` (π2v8's extraction for a relation), `Pi2Layers8` (π2's layers, with that extraction), and
**`recKnowledgeSoundness2_of_layers8`**: `RecKnowledgeSoundness28 D ε2` (if the contract of π2v8 accepts, π2's extractor
outputs π1's stream on which π1-rec4's graph accepts with the contract's claims) from `Pi2Layers8 D ε2` and that the
accepted proofs declare three π1 claims and carry a stream of the length π2's run reads. **`pi2Extraction8_concrete`**:
`Pi2Extraction8` at `pi2Bound7` from the Fiat–Shamir layer `Pi2FsLayer8` at `pi2Exp8 D` (still an input), the circuit's
facts and the tables' layer.
-/

namespace RecCompose

attribute [local instance high] LeanVM.Protocol.instSampleableTypeE

open RecStatement LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open scoped ENNReal

/-- **π2v8's extraction for a relation `Rel` of `W`'s candidates** (`Pi2Extraction` for π2v8's experiment). -/
def Pi2Extraction8 (D : RecDeployment)
    (Rel : RecSetupRoots → Vector UInt8 32 → RecProof → (ℕ → K) → Prop) (ε2 : ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : RecAdversary) (Q : ℕ), (∀ roots, QueryCostAtMost (A roots) permutationCallCost Q) →
    Pr{let z ← recSoundnessExperiment8 D A}[(acc z) = true ∧
      ¬ ∃ w ∈ outcomeCandidates D z, Rel (rts z) (inp z) (prf z) (witnessOf D (rts z) w)] ≤ ε2 Q

/-- **π2v8's layers** (`Pi2Layers` with `Pi2Extraction8`). -/
structure Pi2Layers8 (D : RecDeployment) (ε2 : ℕ → ℝ≥0∞) where
  rootsAt : List ℕ
  compiled : UniKeccak.SetupRootsK → RecCircuit.Compiled
  compile_ok : ∀ roots,
    RecCircuit.compile (RecCircuit.ofRG (pi1GraphAt roots) rootsAt (D.pi1IvAt roots) Data.hashed) =
      .ok (compiled roots)
  stream_eq : ∀ roots (w : ℕ → K),
    D.pi1Stream w =
      ((compiled roots).streamW (RecCircuit.ofRG (pi1GraphAt roots) rootsAt (D.pi1IvAt roots) Data.hashed) w).toArray
  pub : RecSetupRoots → Vector UInt8 32 → RecProof → ℕ → List Primitives.F192
  extraction : Pi2Extraction8 D (fun roots input proof w ↦
    ((compiled roots.pi1).circuit.toPiop).Satisfies (pub roots input proof) (RecCircuit.emb w)) ε2
  circuit : ∀ (roots : RecSetupRoots) (input : Vector UInt8 32) (proof : RecProof) (w : ℕ → K),
    proof.pi1Claims.length = 3 → proof.stream.size = pi2Bytes8 (Spec8.of (D.circuitAt roots.pi1)).spec7.spec →
    ((compiled roots.pi1).circuit.toPiop).Satisfies (pub roots input proof) (RecCircuit.emb w) →
      Pi1GraphAccepts (pi1GraphAt roots.pi1) (D.pi1IvAt roots.pi1) input (D.pi1Stream w) proof.pi1Claims

/-- **π2v8's part, from π2v8's layers**: `RecKnowledgeSoundness28 D ε2` (the declared claims are proved:
`CallsPure8.declaredClaims8`). -/
theorem recKnowledgeSoundness2_of_layers8 {D : RecDeployment} {ε2 : ℕ → ℝ≥0∞} (L : Pi2Layers8 D ε2) :
    RecKnowledgeSoundness28 D ε2 := by
  have hdecl := declaredClaims8 D
  intro A Q hQ
  refine (prEvent_mono_of_support _ _ _ ?_).trans (L.extraction A Q hQ)
  rintro z hz ⟨hacc, hno⟩
  refine ⟨hacc, fun ⟨w, hw, hrel⟩ ↦ hno ?_⟩
  obtain ⟨s, hs, hsacc⟩ := recExtractFrom2_of_mem D (rts z) (inp z) _ (prf z) w hw
    (L.circuit _ _ _ _ (hdecl A z hz hacc).1 (hdecl A z hz hacc).2 hrel)
  exact ⟨s, hs, hsacc⟩

variable {D : RecDeployment} {hold : RecSetupRoots → Inputs E → Stk → Stk → Prop} {r : ℕ}

set_option maxHeartbeats 2000000 in
/-- **π2v8's extraction, concrete**: the Fiat–Shamir layer (an input) at `pi2Exp8 D`, the circuit's facts and the
tables' layer give `Pi2Extraction8` at `pi2Bound7` for the compiled circuit's relation (the holes zero too). -/
theorem pi2Extraction8_concrete (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r) (T : Pi2Tables8 D C Fa hold)
    (hfs : Pi2FsLayer8 r (pi2Exp8 D) (Pi2Acc8 Fa hold)) :
    Pi2Extraction8 D (fun roots input proof w ↦ (C.G roots).Satisfies
      (Fa.pubOf roots (pi2Scalars8 D roots input proof)) (RecCircuit.emb w)) pi2Bound7 := by
  intro A Q hQ
  have h := pi2Extraction8_sat C Fa T (pi2Exp8 D) hfs A Q hQ
  simp only [pi2Exp8, pi2StmtOf8] at h
  have hmono := prEvent_mono (recSoundnessExperiment8 D A)
    (fun z : RecOutcome2 ↦ (acc z) = true ∧ ¬ ∃ w ∈ outcomeCandidates D z,
      (C.G (rts z)).Satisfies (Fa.pubOf (rts z) (pi2Scalars8 D (rts z) (inp z) (prf z))) (RecCircuit.emb (witnessOf D (rts z) w)))
    (fun z : RecOutcome2 ↦ (acc z) = true ∧ ¬ ∃ w ∈ (outcomeCandidates D z).map stkOf,
      (C.G (rts z)).Satisfies (Fa.pubOf (rts z) (pi2Scalars8 D (rts z) (inp z) (prf z)))
        (RecCircuit.emb (witnessOfStk D (rts z) w)))
  refine (hmono ?_).trans h
  intro z hz
  refine ⟨hz.1, fun ⟨w', hw', hrel⟩ ↦ hz.2 ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  exact ⟨w, hw, hrel⟩

/-- **The circuit's corollary for π2v8** (`Pi2CircuitAccepts`): a witness satisfying the compiled circuit, for the public
limbs of π2v8's statement scalars, holds a π1 stream on which π1-rec4's graph accepts with the declared claims. -/
def Pi2CircuitAccepts8 (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r) : Prop :=
  ∀ (roots : RecSetupRoots) (input : Vector UInt8 32) (proof : RecProof) (w : ℕ → K),
    proof.pi1Claims.length = 3 → proof.stream.size = pi2Bytes8 (Spec8.of (D.circuitAt roots.pi1)).spec7.spec →
    (C.G roots).Satisfies (Fa.pubOf roots (pi2Scalars8 D roots input proof)) (RecCircuit.emb w) →
      Pi1GraphAccepts (pi1GraphAt roots.pi1) (D.pi1IvAt roots.pi1) input (D.pi1Stream w) proof.pi1Claims

/-- **π2v8's layers, assembled**. -/
noncomputable def pi2Layers8_of (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r) (T : Pi2Tables8 D C Fa hold)
    (hfs : Pi2FsLayer8 r (pi2Exp8 D) (Pi2Acc8 Fa hold)) (hcirc : Pi2CircuitAccepts8 C Fa) :
    Pi2Layers8 D pi2Bound7 where
  rootsAt := C.rootsAt
  compiled := C.compiled
  compile_ok := C.compile_ok
  stream_eq := C.stream_eq
  pub roots input proof := Fa.pubOf roots (pi2Scalars8 D roots input proof)
  extraction := pi2Extraction8_concrete C Fa T hfs
  circuit := hcirc

/-- **π2v8's part, end to end from its named inputs**: `RecKnowledgeSoundness28 D pi2Bound7`, from the Fiat–Shamir layer
`Pi2FsLayer8` at `pi2Exp8 D`, the circuit's facts (`Pi2Facts8`), the tables' layer (`Pi2Tables8`) and the circuit's corollary
(`Pi2CircuitAccepts8`). The declared claims are proved (`declaredClaims8`). -/
theorem recKnowledgeSoundness28_final (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r) (T : Pi2Tables8 D C Fa hold)
    (hfs : Pi2FsLayer8 r (pi2Exp8 D) (Pi2Acc8 Fa hold)) (hcirc : Pi2CircuitAccepts8 C Fa) :
    RecKnowledgeSoundness28 D pi2Bound7 :=
  recKnowledgeSoundness2_of_layers8 (pi2Layers8_of C Fa T hfs hcirc)

end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundness2_of_layers8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundness2_of_layers8

/-- info: 'RecCompose.pi2Extraction8_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.pi2Extraction8_concrete

/-- info: 'RecCompose.recKnowledgeSoundness28_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundness28_final
