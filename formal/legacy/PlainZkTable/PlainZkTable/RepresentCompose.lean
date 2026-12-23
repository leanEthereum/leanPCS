-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I): `theorem1_of_prefix`, `theorem5_of_prefix` at the honest table game.
import PlainZkTable.RepresentRun
import PlainZkTable.PrefixCompose

/-!
# Theorems 1 and 5 at the honest table game

`theorem1_of_prefix` and `theorem5_of_prefix` (`PrefixCompose.lean`) take `represents` and `queries` of a table game;
for the honest opening's table game `repTGame L rev (qp n)` both are proved (`represents_W`, `represents_T`,
`repGame_queries`). What remains is the prefix views of `repTGame`, its shifts and its bad-coin probability.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics
open OracleComp OracleSpec Common MerkleHide
open scoped ENNReal

noncomputable section

/-- **Theorem 1 at the honest table game**: `Qp = qp 26 < 2^46`; prefix views, shifts and `badProb ≤ εbad` remain. -/
theorem theorem1_rep [SampleableType (Fin wLayout.maskDim → K)]
    (rev : (Fin wLayout.dv → E) → OpenOut → Finset (Fin (nLeaves wLayout)))
    (P : ∀ p, (repTGame wLayout rev (qp wLayout.n)).PrefixView p) {εbad : ℝ≥0∞}
    (shifts : ∀ D D' p, N2W p → wLayout.dataValue D p = wLayout.dataValue D' p → (P p).Shifts D D')
    (hbad : ∀ D p A, N2W p → (repTGame wLayout rev (qp wLayout.n)).badProb (fun q ↦ (P q).bad) D p A ≤ εbad)
    (hpair : PairCoinsW) :
    Theorem1 N2W fun Q ↦ 2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock (qp wLayout.n) Q + 2 * εbad :=
  theorem1_of_prefix _ P (represents_W rev) (repGame_queries wLayout rev) shifts hbad hpair

/-- **Theorem 5 at the honest table game**: `Qp = qp 28 < 2^46`; prefix views, shifts and `badProb ≤ εbad` remain. -/
theorem theorem5_rep [SampleableType (Fin tLayout.maskDim → K)]
    (rev : (Fin tLayout.dv → E) → OpenOut → Finset (Fin (nLeaves tLayout)))
    (P : ∀ p, (repTGame tLayout rev (qp tLayout.n)).PrefixView p) {εbad : ℝ≥0∞}
    (shifts : ∀ D D' p, N2T p → tLayout.dataValue D p = tLayout.dataValue D' p → (P p).Shifts D D')
    (hbad : ∀ D p A, N2T p → (repTGame tLayout rev (qp tLayout.n)).badProb (fun q ↦ (P q).bad) D p A ≤ εbad)
    (hpair : PairCoinsT) :
    Theorem5 N2T fun Q ↦ 2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock (qp tLayout.n) Q + 2 * εbad :=
  theorem5_of_prefix _ P (represents_T rev) (repGame_queries tLayout rev) shifts hbad hpair

end

/-- info: 'V5zCore.PlainZkTable.theorem1_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem1_rep

/-- info: 'V5zCore.PlainZkTable.theorem5_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem5_rep

end V5zCore.PlainZkTable
