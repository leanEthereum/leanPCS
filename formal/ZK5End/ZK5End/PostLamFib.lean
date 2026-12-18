-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `PostLam`): the first lane challenge's input is unpredictable on the answer's fibre. The
-- sponge is leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/LeanVmVerifier.lean`'s `duplexInput`).
import ZK5End.PostLamTail
import ZK5End.RankGood

/-!
# The first lane challenge is fresh on the answer's fibre

After `λ` the sponge waits with `c₀`, `c₂` (the first round's scalars), so the first lane challenge's input
`x0` reads `c₀` back as its challenge (`challengeOf_x0`). On the fibre `{r : t_r(z) = o}` `c₀` takes each value on
`1/|E|` of it (`RankFirstMsg`), so an input `x` of the edges is `x0` for at most `|fib|/|E|` masks.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt V5zCore.PlainZkTable V5zCore.PlainZkTable.CoinsAlt
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

theorem challengeOf_duplexInput (y : KeccakState) (a : E) (tg : ℕ) (rest : List (E × ℕ)) :
    challengeOf (duplexInput ⟨y, (a, tg) :: rest⟩) = a := by
  unfold challengeOf duplexInput
  rw [lane_eq' _ 0 (by norm_num), lane_eq' _ 1 (by norm_num), lane_eq' _ 2 (by norm_num)]
  simp [pendingLanes, LeanVM.Parameters.ofLimbs_limb]

end

end V5z.StepWT
