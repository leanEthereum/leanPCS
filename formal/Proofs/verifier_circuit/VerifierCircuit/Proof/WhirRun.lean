module

public import VerifierCircuit.Proof.MerkleSteps
public import Mathlib.Algebra.CharP.Two
public import Spec.Verifier.Whir

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem serializeTokens_back {a : List Token} (ha : ∀ tk ∈ a, tk.side = .back) (b : List Token) :
    serializeTokens (a ++ b) = serializeTokens b ++ serializeTokens a := by
  induction a with
  | nil => simp [serializeTokens]
  | cons t a ih =>
    simp only [serializeTokens, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih fun tk h => ha tk (List.mem_cons_of_mem t h)]
    simp [Token.put, ha t List.mem_cons_self]

set_option warningAsError false in
theorem VerifierProgram.bind_assoc' {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (g : β → VerifierProgram γ) : (p >>= f) >>= g = p >>= fun x => f x >>= g := by sorry  -- STUBBED_PROOF

/-- One non-final level of the stock opening, returning the glued state. -/
def stockStep (logN index : Nat) (level next : LeanVM.Parameters.Whir.Level) (s : WhirState) :
    VerifierProgram WhirState := do
  let (alphas, claim) ← sumcheck s.claim 3 (List.replicate level.fold none)
  let s := { s with claim := claim, alphas := s.alphas ++ alphas }
  let mu := logN - s.alphas.length
  let depth := mu + level.logInvRate
  let lanesOf : List K → List E := fun row ↦
    if index = 0 then row.reverse.map ofK else extRow row
  VerifierProgram.readCommitment (levelHeight mu next) (3 * 2 ^ next.fold)
  let oodPoint ← VerifierProgram.sampleChallenges mu
  let oodValue ← VerifierProgram.readScalar
  VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
  let queries ← sampleQueries depth level.queries
  let lam ← VerifierProgram.sampleChallenge
  let queryWeights := powers lam queries.length
  let words ← VerifierProgram.queryOpenings index queries
  let batched := sumE (List.zipWith (fun row queryWeight ↦
    queryWeight * foldRow (lanesOf row) alphas) words queryWeights)
  pure (glueLevel s lam mu oodPoint oodValue queries queryWeights batched)

set_option warningAsError false in
theorem whirLevels_step (logN laneFolds : Nat) (evaluateBasis : List E → E) (index : Nat)
    (level next : LeanVM.Parameters.Whir.Level) (rest : List LeanVM.Parameters.Whir.Level) (s : WhirState) :
    whirLevels logN laneFolds evaluateBasis index (level :: next :: rest) s =
      stockStep logN index level next s >>= whirLevels logN laneFolds evaluateBasis (index + 1) (next :: rest) := by sorry  -- STUBBED_PROOF

end VerifierCircuit.Proof
