module

public import PcsUse.Zk.Transfer
import LeanPcs.Protocol.OpenWithHash
import LeanPcs.Protocol.KeccakHash
public import LeanPcs.Zk.Calls

/-!
# The calls of leanPCS's honest prover in the layout

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanPcs/Pcs/Zk/Calls.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanPcs.Zk`), which this module imports.

Worst-case counts of the permutation calls of the forms with a tree hash of their own
(`LeanPcs.Zk.WithHash`), over any oracles whose tree hash costs the blocks of its SHAKE-padded
message and whose permutation costs one (`HashCost`).

* the pieces: the duplex, a grind, Keccak-256 and SHAKE256-320 over the permutation, a Merkle
  tree, an opening;
* `PCost`: a worst-case budget of a program of the verifier's language for given costs of its
  moves (`Costs`), and the budget of `verifyWhir` (`levelCost` a level);
* the verifier's run (`runH_cost`) and the prover's run (`runFromH_cost`, for a script whose
  committed leaves are short, `WordsLe`) within such a budget;
* the numbers at each valid shape (`ladder_crude`), the commitment and the opening in the layout
  (`zkCommitH_cost`, `proveStopH_cost`, `zkProveStopH_cost'`).

The bounds are generous: heights at most `54`, at most `7` levels, `2^32` scalars on the last
level.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked.Calls

open LeanPcs.Zk.Calls

variable [ZkLayout]

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.WhirProver (Script Tree findNonceBelow grindTries)
open OracleComp OracleSpec

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}

variable {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

/-! ## The pieces -/

end Generic

section Generic2

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

end Generic2

/-! ## A budget for a program -/

namespace PCost

variable {c : Costs} {α β : Type}

end PCost

section Pieces

variable {c : Costs}

end Pieces

/-! ## The verifier's program -/

section Program

variable {c : Costs}

end Program

/-! ## The runs -/

section Runs

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

end Runs

/-! ## The prover's committed leaves -/

namespace WordsLe

variable {L : Nat} {α β : Type}

end WordsLe

namespace OWordsLe

variable {L : Nat} {β : Type} {S : Option (Script β)}

end OWordsLe

section Runs2

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

end Runs2

/-! ## The levels of a valid shape -/

/-! ## The commitment and the opening -/

section Stopped

variable {A B : Type}

end Stopped

section Counts

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {H : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  (hc : HashCost w H F)
include hc

/-- **The commitment in the layout** on `k` masks costs at most `k (5 · 2^54 + 64)` calls. -/
theorem zkCommitH_cost {n : Nat} (logInvRate : Nat) (hv : ZkValid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) :
    ∀ masks : List (Vector K (2 ^ (n + 2))),
      Common.QueryCostAtMost (maskedCommitH H F logInvRate data masks) w
        (masks.length * (2 ^ 54 * 5 + 64))
  | [] => cost_pure _ _
  | masks :: rest => by
    unfold maskedCommitH
    rw [List.length_cons, Nat.succ_mul]
    split
    · exact cost_pure _ _
    · refine cost_bind (a := 2 ^ 54 * 5 + 32) (b := 32 + rest.length * (2 ^ 54 * 5 + 64))
        (commitH_cost hc hv.1 _) (fun r ↦ ?_) (by omega)
      rcases r with _ | committed
      · exact cost_pure _ _
      · refine cost_bind (a := 32) (b := rest.length * (2 ^ 54 * 5 + 64))
          ((oodPointWith_cost hc _ _).mono (by
            have := hv.1.2.1
            unfold LeanPcs.maxVariables at this
            exact this))
          (fun _ ↦ ?_) (by omega)
        split
        · exact cost_pure _ _
        · exact (zkCommitH_cost logInvRate hv data rest).mono (by omega)

/-- **The stopped opening in the layout** costs at most the opening's and the verifier's run's. -/
theorem zkProveStopH_cost' {n logInvRate : Nat} (hv : ZkValid n logInvRate)
    (committed : Prover.Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) (fuel : Nat) :
    Common.QueryCostAtMost (zkProveStopH H F committed p fuel) w
      ((32 + 8 + (1 + 7 * levelCost (proverCosts fuel 192 54 192))) +
        (32 + 8 + (1 + 7 * levelCost (verifierCosts 54 192)))) := by
  unfold zkProveStopH
  split
  · exact cost_pure _ _
  · refine cost_bind (proveStopH_cost hc hv.1 _ _ _) (fun r ↦ ?_) (b := 32 + 8 + (1 + 7 *
      levelCost (verifierCosts 54 192))) le_rfl
    rcases r with _ | proof
    · exact cost_pure _ _
    · refine cost_bind (verifyFoldsH_cost hc hv.1 _ _ _) (fun r ↦ ?_) (b := 0)
        (by omega)
      rcases r with _ | folds
      · exact cost_pure _ _
      · exact cost_pure _ _

end Counts

end LeanPcs.Zk.Masked.Calls

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanPcs.Zk.Masked.Calls
open LeanPcs.WhirProver (grindTries)

end LeanPcs.Zk.Masked

end
