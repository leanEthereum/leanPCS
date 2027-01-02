/-
  LeanPcs.Protocol.Compile.Prog

  The finite type of digests, beside upstream's interactive reading of the verifier language.
-/

module

public import Spec.Prover.Script
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Pi
public import LeanPcs.Field
public import Mathlib.Basic.ENNReal.Inv
public import LeanVM.Protocol.Compile.Prog

/-!
# The interactive reading of the verifier language

The interactive reading of the verifier language, its histories and its doom certificate are
upstream's (`LeanVM.Protocol.Compile.Prog`, with `LeanVM.Protocol.Compile.CertG` and
`LeanVM.Protocol.Compile.esc`). This module gives the digests of `w` words a `Fintype` instance,
the range of the uniform distribution of the random oracle.
-/

open LeanVM.Prover LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Compile.VerifierProgram

@[expose] public section

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable {α β γ : Type}

end
end LeanVM.Protocol.Compile.VerifierProgram

namespace LeanPcs.Protocol.Compile
@[expose] public section

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Digests of `w` words are finite: the uniform distribution of the random oracle ranges over
them. A proof object only: its element list has `2^(64 w)` entries, and compiled code would build
it when the program starts (a closed constant is evaluated at initialization), so it is
`noncomputable`. -/
noncomputable instance instFintypeDigest (w : ℕ) : Fintype (Vector UInt64 w) :=
  Fintype.ofEquiv (Fin w → UInt64)
    { toFun := Vector.ofFn, invFun := fun v i ↦ v[i]
      left_inv := fun _ ↦ funext fun _ ↦ Vector.getElem_ofFn _
      right_inv := fun _ ↦ Vector.ext fun _ _ ↦ Vector.getElem_ofFn _ }

/-! ## The interactive reading -/

-- `Word`, a committed matrix (the row at each position), is the statement's
-- (`Spec/Prover/Script.lean`).

end
end LeanPcs.Protocol.Compile

namespace LeanVM.Protocol.Compile.VerifierProgram

@[expose] public section

open LeanPcs.Protocol.Compile
open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable {α : Type}

end
end LeanVM.Protocol.Compile.VerifierProgram

namespace LeanPcs.Protocol.Compile
@[expose] public section

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

end
end LeanPcs.Protocol.Compile

namespace LeanVM.Protocol.Compile

@[expose] public section

open LeanPcs.Protocol.Compile
open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

end
end LeanVM.Protocol.Compile

namespace LeanPcs.Protocol.Compile
@[expose] public section

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

end
end LeanPcs.Protocol.Compile
