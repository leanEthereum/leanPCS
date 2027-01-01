/-
  LeanPcs.Protocol.Rpm.Generic

  The transfer from the random-permutation model to the two-oracle random-oracle model for any
  adversary querying `π` and `π⁻¹`, followed by any computation over the verifier's calls that
  follows the duplex discipline.
-/

module

public import LeanPcs.Protocol.Rpm.CostBase
public import LeanPcs.Protocol.Rpm.Discipline
public import LeanPcs.Protocol.Rpm.Game
public import LeanPcs.Protocol.Rpm.KitTransfer
public import LeanVM.Protocol.Errors
public import LeanPcs.Protocol.ToVCVio.Rom.Potential
public import LeanPcs.Protocol.WithHash
public import LeanPcs.Protocol.Rpm.RomRelabel
import LeanPcs.Protocol.Rpm.RpmRelabel
import VCVio.EvalDist.Monad.Basic

@[expose] public section

/-!
# The transfer, for any verifier
`runAdversaryThen A V` (`Protocol/WithHash.lean`, its outputs), here `detRun A V` for a
deterministic adversary (`Game.lean`, where `rpmRun_le_det` bounds an adversary with coins by one):
an adversary `A` against the lazily sampled permutation (its queries recorded), then a computation
`V` on its output over the calls `KeccakCalls`, with Keccak-256 the sponge over the same permutation
and Keccak-f[1600] the permutation. If `V` follows the duplex discipline (`DuplexVm`) and makes at
most `QV` permutation calls, then for every event `E` there is an adversary `A'` against the two
independent random oracles, of as many queries as `A`, whose experiment (`romStep`) has `E` with
probability at least that of `detRun A V` less `LeanVM.rpmError (Q + QV)` (`detRun_le_rom`). It is the
transfer for any sponge hash over Keccak-f[1600] (`SpongeKit.detRun_le_rom`, `Rpm/KitTransfer.lean`)
at Keccak-256 (`keccakKit`).
-/

namespace LeanPcs.Protocol.Rpm
open LeanVM.Protocol

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol.Compile
open OracleComp OracleSpec
open scoped ENNReal

variable {α β : Type}

/-! ## The experiment -/

/-- **The experiment is the kit's**, at Keccak-256 (`keccakKit`). -/
theorem detRun_eq (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp LeanVM.KeccakCalls β) : LeanVM.RpmVcv.detRun A V = keccakKit.detRun A V := by
  rw [LeanVM.RpmVcv.detRun, keccakCalls_eq_real]
  rfl

/-- The computation's phase of the random-oracle experiment, from the adversary's output and the
oracles' cache. -/
noncomputable def romStep (V : α → OracleComp LeanVM.KeccakCalls β) (p : α × LeanVM.KeccakCalls.QueryCache) :
    ProbComp (α × β) :=
  (fun r ↦ (p.1, r.1)) <$> (simulateQ LeanVM.KeccakCalls.randomOracle (V p.1)).run p.2

/-! ## The transfer -/

/-- **From the random-permutation model to the two-oracle random-oracle model.** For an adversary
`A` of at most `Q` queries to `π` and `π⁻¹`, and a computation `V` that follows the duplex
discipline with at most `QV` permutation calls, every event of `detRun A V` has probability at
most that of the random-oracle experiment of some adversary `A'` of at most `Q` queries to the two
random oracles, plus `LeanVM.rpmError (Q + QV)`. -/
theorem detRun_le_rom (A : OracleComp (Common.permutationOracleSpec KeccakState) α) (V : α → OracleComp
    LeanVM.KeccakCalls β)
    (hV : ∀ a, DuplexVm (V a) []) {Q QV : ℕ} (hA : A.IsTotalQueryBound Q)
    (hVw : ∀ a, Common.QueryCostAtMost (V a) hashBlocks QV) (E : α × β → Prop) :
    ∃ A' : OracleComp LeanVM.KeccakCalls α, A'.IsTotalQueryBound Q ∧
      Pr{let z ← LeanVM.RpmVcv.detRun A V}[E z] ≤
        Pr{let z ← (simulateQ LeanVM.KeccakCalls.randomOracle A').run ∅ >>= romStep V}[E z] +
          LeanVM.rpmError (Q + QV) := by
  rw [hashBlocks_eq] at hVw
  rw [detRun_eq]
  exact keccakKit.detRun_le_rom keccakKit_laws A V hV hA hVw E

/-- The random-oracle experiment of `romStep` is `romExperiment`'s, without the final cache. -/
theorem romStep_eq (A : OracleComp LeanVM.KeccakCalls α) (V : α → OracleComp LeanVM.KeccakCalls Bool) :
    (simulateQ LeanVM.KeccakCalls.randomOracle A).run ∅ >>= romStep V =
      (fun w ↦ w.1) <$> LeanVM.Protocol.Rom.romExperiment A V := by
  rw [LeanVM.Protocol.Rom.romExperiment_eq, map_bind]
  refine bind_congr fun p ↦ ?_
  simp only [romStep, Functor.map_map]

end LeanPcs.Protocol.Rpm

end
