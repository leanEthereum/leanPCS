-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. `Part1.lean`'s `Pi2Extraction`, `Pi2Layers`,
-- `recKnowledgeSoundness2_of_layers` for π2v7's experiment (`RecStatement/Security7.lean`).
import RecCompose.Pi2V7
import RecCompose.Part1
import RecCompose.CallsPure7
import RecStatement.Security7

/-!
# π2v7's part: `RecKnowledgeSoundness27`, from π2v7's layers

The concrete experiment of `Pi2V7.lean`'s abstract `Pi2Exp` (`pi2Exp7 D`: `recSoundnessExperiment7`, the contract's
acceptance, `W`'s candidates as stacks, the statement `(input, public scalars)` of π2v7's run, the setup's roots);
`Pi2Extraction7` (π2v7's extraction for a relation), `Pi2Layers7` (π2's layers, with that extraction), and
**`recKnowledgeSoundness2_of_layers7`**: `RecKnowledgeSoundness27 D ε2` (if the contract of π2v7 accepts, π2's extractor
outputs π1's stream on which π1-rec4's graph accepts with the contract's claims) from `Pi2Layers7 D ε2` and that the
accepted proofs declare three π1 claims and carry a stream of the length π2's run reads. **`pi2Extraction7_concrete`**:
`Pi2Extraction7` at `pi2Bound7` from the Fiat–Shamir layer `Pi2FsLayer7` at `pi2Exp7 D` (still an input), the circuit's
facts and the tables' layer.
-/

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open scoped ENNReal

/-- **π2v7's public scalars from the calldata and the frame** (`pi2Scalars` for π2v7's run). -/
def pi2Scalars7 (D : RecDeployment) (roots : RecSetupRoots) (input : Vector UInt8 32) (proof : RecProof) :
    List E :=
  match (run7 (Spec7.of (D.circuitAt roots.pi1).circuit) [] input.toList (frameOf proof.pi1Claims)
      proof.stream).result with
  | .ok r => r.scalars
  | .error _ => []

/-- π2v7's statement of an outcome. -/
def pi2StmtOf7 (D : RecDeployment) (z : RecOutcome2) : Pi2St := (inp z, pi2Scalars7 D (rts z) (inp z) (prf z))

/-- **The concrete experiment of π2v7** as `Pi2Exp`. -/
noncomputable def pi2Exp7 (D : RecDeployment) : Pi2Exp where
  Adv := RecAdversary
  Z := RecOutcome2
  cost A Q := ∀ roots, QueryCostAtMost (A roots) permutationCallCost Q
  run := recSoundnessExperiment7 D
  acc z := acc z
  cands z := (outcomeCandidates D z).map stkOf
  stmt := pi2StmtOf7 D
  rts z := rts z

/-- **π2v7's extraction for a relation `Rel` of `W`'s candidates** (`Pi2Extraction` for π2v7's experiment). -/
def Pi2Extraction7 (D : RecDeployment)
    (Rel : RecSetupRoots → Vector UInt8 32 → RecProof → (ℕ → K) → Prop) (ε2 : ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : RecAdversary) (Q : ℕ), (∀ roots, QueryCostAtMost (A roots) permutationCallCost Q) →
    Pr{let z ← recSoundnessExperiment7 D A}[(acc z) = true ∧
      ¬ ∃ w ∈ outcomeCandidates D z, Rel (rts z) (inp z) (prf z) (witnessOf D (rts z) w)] ≤ ε2 Q

/-- **π2v7's layers** (`Pi2Layers` with `Pi2Extraction7`). -/
structure Pi2Layers7 (D : RecDeployment) (ε2 : ℕ → ℝ≥0∞) where
  rootsAt : List ℕ
  compiled : UniKeccak.SetupRootsK → RecCircuit.Compiled
  compile_ok : ∀ roots,
    RecCircuit.compile (RecCircuit.ofRG (pi1GraphAt roots) rootsAt (D.pi1IvAt roots) Data.hashed) =
      .ok (compiled roots)
  stream_eq : ∀ roots (w : ℕ → K),
    D.pi1Stream w =
      ((compiled roots).streamW (RecCircuit.ofRG (pi1GraphAt roots) rootsAt (D.pi1IvAt roots) Data.hashed) w).toArray
  pub : RecSetupRoots → Vector UInt8 32 → RecProof → ℕ → List Primitives.F192
  extraction : Pi2Extraction7 D (fun roots input proof w ↦
    ((compiled roots.pi1).circuit.toPiop).Satisfies (pub roots input proof) (RecCircuit.emb w)) ε2
  circuit : ∀ (roots : RecSetupRoots) (input : Vector UInt8 32) (proof : RecProof) (w : ℕ → K),
    proof.pi1Claims.length = 3 → proof.stream.size = pi2Bytes (Spec.of (D.circuitAt roots.pi1).circuit) →
    ((compiled roots.pi1).circuit.toPiop).Satisfies (pub roots input proof) (RecCircuit.emb w) →
      Pi1GraphAccepts (pi1GraphAt roots.pi1) (D.pi1IvAt roots.pi1) input (D.pi1Stream w) proof.pi1Claims

/-- **π2v7's part, from π2v7's layers**: `RecKnowledgeSoundness27 D ε2` (the declared claims are proved:
`CallsPure7.declaredClaims7`). -/
theorem recKnowledgeSoundness2_of_layers7 {D : RecDeployment} {ε2 : ℕ → ℝ≥0∞} (L : Pi2Layers7 D ε2) :
    RecKnowledgeSoundness27 D ε2 := by
  have hdecl := declaredClaims7 D
  intro A Q hQ
  refine (prEvent_mono_of_support _ _ _ ?_).trans (L.extraction A Q hQ)
  rintro z hz ⟨hacc, hno⟩
  refine ⟨hacc, fun ⟨w, hw, hrel⟩ ↦ hno ?_⟩
  obtain ⟨s, hs, hsacc⟩ := recExtractFrom2_of_mem D (rts z) (inp z) _ (prf z) w hw
    (L.circuit _ _ _ _ (hdecl A z hz hacc).1 (hdecl A z hz hacc).2 hrel)
  exact ⟨s, hs, hsacc⟩

variable {D : RecDeployment} {hold : RecSetupRoots → Inputs E → Stk → Stk → Prop} {r : ℕ}

set_option maxHeartbeats 2000000 in
/-- **π2v7's extraction, concrete**: the Fiat–Shamir layer (an input) at `pi2Exp7 D`, the circuit's facts and the
tables' layer give `Pi2Extraction7` at `pi2Bound7` for the compiled circuit's relation (the holes zero too). -/
theorem pi2Extraction7_concrete (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r) (T : Pi2Tables7 D C Fa hold)
    (hfs : Pi2FsLayer7 r (pi2Exp7 D) (Pi2Acc7 Fa hold)) :
    Pi2Extraction7 D (fun roots input proof w ↦ (C.G roots).Satisfies
      (Fa.pubOf roots (pi2Scalars7 D roots input proof)) (RecCircuit.emb w)) pi2Bound7 := by
  intro A Q hQ
  have h := pi2Extraction7_sat C Fa T (pi2Exp7 D) hfs A Q hQ
  simp only [pi2Exp7, pi2StmtOf7] at h
  have hmono := prEvent_mono (recSoundnessExperiment7 D A)
    (fun z : RecOutcome2 ↦ (acc z) = true ∧ ¬ ∃ w ∈ outcomeCandidates D z,
      (C.G (rts z)).Satisfies (Fa.pubOf (rts z) (pi2Scalars7 D (rts z) (inp z) (prf z))) (RecCircuit.emb (witnessOf D (rts z) w)))
    (fun z : RecOutcome2 ↦ (acc z) = true ∧ ¬ ∃ w ∈ (outcomeCandidates D z).map stkOf,
      (C.G (rts z)).Satisfies (Fa.pubOf (rts z) (pi2Scalars7 D (rts z) (inp z) (prf z)))
        (RecCircuit.emb (witnessOfStk D (rts z) w)))
  refine (hmono ?_).trans h
  intro z hz
  refine ⟨hz.1, fun ⟨w', hw', hrel⟩ ↦ hz.2 ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  exact ⟨w, hw, hrel⟩

/-- **The circuit's corollary for π2v7** (`Pi2CircuitAccepts`): a witness satisfying the compiled circuit, for the public
limbs of π2v7's statement scalars, holds a π1 stream on which π1-rec4's graph accepts with the declared claims. -/
def Pi2CircuitAccepts7 (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r) : Prop :=
  ∀ (roots : RecSetupRoots) (input : Vector UInt8 32) (proof : RecProof) (w : ℕ → K),
    proof.pi1Claims.length = 3 → proof.stream.size = pi2Bytes (Spec.of (D.circuitAt roots.pi1).circuit) →
    (C.G roots).Satisfies (Fa.pubOf roots (pi2Scalars7 D roots input proof)) (RecCircuit.emb w) →
      Pi1GraphAccepts (pi1GraphAt roots.pi1) (D.pi1IvAt roots.pi1) input (D.pi1Stream w) proof.pi1Claims

/-- **π2v7's layers, assembled**. -/
noncomputable def pi2Layers7_of (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r) (T : Pi2Tables7 D C Fa hold)
    (hfs : Pi2FsLayer7 r (pi2Exp7 D) (Pi2Acc7 Fa hold)) (hcirc : Pi2CircuitAccepts7 C Fa) :
    Pi2Layers7 D pi2Bound7 where
  rootsAt := C.rootsAt
  compiled := C.compiled
  compile_ok := C.compile_ok
  stream_eq := C.stream_eq
  pub roots input proof := Fa.pubOf roots (pi2Scalars7 D roots input proof)
  extraction := pi2Extraction7_concrete C Fa T hfs
  circuit := hcirc

/-- **π2v7's part, end to end from its named inputs**: `RecKnowledgeSoundness27 D pi2Bound7`, from the Fiat–Shamir layer
`Pi2FsLayer7` at `pi2Exp7 D`, the circuit's facts (`Pi2Facts7`), the tables' layer (`Pi2Tables7`) and the circuit's corollary
(`Pi2CircuitAccepts7`). The declared claims are proved (`declaredClaims7`). -/
theorem recKnowledgeSoundness27_final (C : Pi2Circuits D) (Fa : Pi2Facts7 D C r) (T : Pi2Tables7 D C Fa hold)
    (hfs : Pi2FsLayer7 r (pi2Exp7 D) (Pi2Acc7 Fa hold)) (hcirc : Pi2CircuitAccepts7 C Fa) :
    RecKnowledgeSoundness27 D pi2Bound7 :=
  recKnowledgeSoundness2_of_layers7 (pi2Layers7_of C Fa T hfs hcirc)

end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundness2_of_layers7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundness2_of_layers7

/-- info: 'RecCompose.pi2Extraction7_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.pi2Extraction7_concrete

/-- info: 'RecCompose.recKnowledgeSoundness27_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundness27_final
