/-
  LeanPcs.Protocol.Compile.Rom.Prover

  The honest prover's proof-of-work search over `Id`.
-/

module

public import LeanPcs.Protocol.Compile.Prover
public import LeanPcs.Protocol.Compile.Rom.Bridge
public import LeanPcs.Protocol.WithHash
import LeanVM.ToMathlib.List
import Common.MonadMorphism
public import LeanVM.Protocol.Compile.Cost
public import Spec.Prover.Run
public import LeanVM.Protocol.Compile.Rom.Prover

/-!
# The proof-of-work search over `Id`

The search (`LeanVM.Prover.searchM`, `Spec/Prover/Run.lean`) tries the nonces `0, 1, …, fuel - 1` in
order, each absorbed into the sponge with tag `4` and permuted, the permutation's fourth lane checked
(`absorbNonce`). Over `Id`, the search returns the first nonce that passes (`searchM_id`,
`findNonceBelow_id`, `findNonce`).
-/

open LeanVM.Protocol.Compile

namespace LeanPcs.Protocol.Compile
open LeanVM.Protocol

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)
open LeanPcs.Protocol.Compile.Rom
open LeanVM.Prover (searchM)
open LeanVM.Prover (findNonceBelow)
open OracleComp OracleSpec

@[expose] public section

/-! ## Over `Id` -/

section Pure

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

theorem searchM_id (bits : ℕ) (sp : Sponge) :
    ∀ (count n : ℕ), searchM (m := Id) F bits sp n count =
      ((List.range' n count).find? fun j ↦ nonceOk F bits sp (LeanVM.Prover.nonceOf j)).map LeanVM.Prover.nonceOf
  | 0, _ => rfl
  | count + 1, n => by
    rw [List.range'_succ, List.find?_cons]
    show (if nonceOk F bits sp (LeanVM.Prover.nonceOf n) then _ else _) = _
    split
    next hp => simp only [hp, Option.map_some]; rfl
    next hp => simp only [hp]; exact searchM_id bits sp count (n + 1)

theorem findNonceBelow_id (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    LeanVM.Prover.findNonceBelow (m := Id) F bits sp fuel = findNonce F bits sp fuel := by
  unfold LeanVM.Prover.findNonceBelow findNonce
  rw [searchM_id, List.range_eq_range']

end Pure

end
end LeanPcs.Protocol.Compile
