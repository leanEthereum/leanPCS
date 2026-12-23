-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecStatement.Security
import RecStatement.Data8

/-!
# `RecDeployment.Real8`: `Security.lean`'s `RecDeployment.Real` on the circuit of D8t (`Data8`)

Copy of `RecDeployment.Real` with `Data` replaced by `Data8` (π2v8 at `r = 3`, rows of `2^3`: the Rust's current circuit,
`log_n = 24`, 42 formulas, `pi1Calls = []`, `hashed = [0, 1, 2]`). Everything else (π1's shape, its program IV, the
compiler's setup columns, the Keccak-f block) is `Real`'s.
-/

namespace RecStatement

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- The real deployment at π2v8's D8t circuit (`Real` with `Data8`: the circuit, `pi1Calls`, the digest, the setup root). -/
def RecDeployment.Real8 (D : RecDeployment) : Prop :=
  (∀ roots, (D.pi2 roots).circuit = Data8.circuit) ∧ D.pi1Calls = Data8.pi1Calls ∧
    D.pi1.shape = RecGraphKeccak.Pi1.keccak128 ∧ D.pi1.programIv = UniStatement.programIv ∧
    Id.run ((D.pi2 RecGraphKeccak.Pi1.referenceRootsK).digestWith (m := Id)
      fun x ↦ pure (LeanVM.Semantics.keccakF1600 x)) = Data8.digest ∧
    digestBytes (Id.run ((D.pi2 RecGraphKeccak.Pi1.referenceRootsK).setupTreeWith (m := Id)
      fun x ↦ pure (LeanVM.Semantics.keccakF1600 x))).root = Data8.setupRoot ∧
    D.SetupFromCompiler ∧ D.flock = KeccakFlock.keccakFlockSpec

end RecStatement
