-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins).
import PlainZkTable.CoinsAltRunUnfold

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.Coins

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView

set_option autoImplicit false

/-- **`coinPrefix` in `Id` is its prefix then its tail.** -/
theorem coinPrefixSplit : CoinPrefixSplit := by
  intro F n t point dg
  generalize hN : nonceFuel = N
  unfold coinPrefix coinTail coinPre
  simp only [bind, pure, hN]
  rfl

end V5zCore.PlainZkTable.Coins

/-- info: 'V5zCore.PlainZkTable.Coins.coinPrefixSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.Coins.coinPrefixSplit
