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

theorem VerifierProgram.bind_assoc' {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (g : β → VerifierProgram γ) : (p >>= f) >>= g = p >>= fun x => f x >>= g := by
  change (p.bind f).bind g = p.bind fun x => (f x).bind g
  induction p with
  | ret => rfl
  | fail => rfl
  | read k ih => exact congrArg VerifierProgram.read (funext ih)
  | sample k ih => exact congrArg VerifierProgram.sample (funext ih)
  | grind b k ih => exact congrArg (VerifierProgram.grind b) ih
  | commit h w k ih => exact congrArg (VerifierProgram.commit h w) ih
  | query i ps k ih => exact congrArg (VerifierProgram.query i ps) (funext ih)

/-- One non-final level of the stock opening, returning the glued state. -/
def stockStep (logN index : Nat) (level next : LeanVM.Parameters.Whir.Level) (s : WhirState) :
    VerifierProgram WhirState := do
  let (alphas, claim) ← sumcheck s.claim 3 (List.replicate level.fold none)
  let s := { s with claim := claim, alphas := s.alphas ++ alphas }
  let mu := logN - s.alphas.length
  let depth := mu + level.logInvRate
  VerifierProgram.readCommitment (levelHeight mu next) (3 * 2 ^ next.fold)
  let oodPoint ← VerifierProgram.sampleChallenges mu
  let oodValue ← VerifierProgram.readScalar
  VerifierProgram.grindProofOfWork LeanVM.Parameters.Whir.queryGrindingBits
  let queries ← sampleQueries depth level.queries
  let lam ← VerifierProgram.sampleChallenge
  let queryWeights := powers lam queries.length
  let words ← VerifierProgram.queryOpenings index queries
  let batched := sumE (List.zipWith (fun row queryWeight ↦
    queryWeight * foldRow (lanesOf index level.fold row) alphas) words queryWeights)
  pure (glueLevel s lam mu oodPoint oodValue queries queryWeights batched)

theorem whirLevels_step (logN laneFolds : Nat) (evaluateBasis : List E → E) (index : Nat)
    (level next : LeanVM.Parameters.Whir.Level) (rest : List LeanVM.Parameters.Whir.Level) (s : WhirState) :
    whirLevels logN laneFolds evaluateBasis index (level :: next :: rest) s =
      stockStep logN index level next s >>= whirLevels logN laneFolds evaluateBasis (index + 1) (next :: rest) := by
  rw [whirLevels]
  simp only [stockStep, VerifierProgram.bind_assoc']
  rfl

end VerifierCircuit.Proof
