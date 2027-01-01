module

public import LeanPcs.Zk.Masked.Step.BadSplit
public import LeanPcs.Zk.Alg.BadCount
public import LeanVM.Protocol.FieldOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Common.FieldLaws
public import LeanPcs.Zk.Step.IdealOpening
public import LeanPcs.Zk.Stop.IdealEvent

/-!
# The events of the ideal opening

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Stop.IdealEvent`'s, which this module imports.

What the bound of the run against the ideal opening is made of, for the opening that stops at the
first fold challenge of level `0` in `K`. A history that stops has the challenges of the opening up
to that challenge, and no position (`StopView`): the challenges the ideal opening draws, read
through the stop.

* **The set that leaves a leaf not hidden** (`LeafOpen`): challenges that no good challenges
  complete, or good challenges that are no more good with a leaf of level `0` added to their
  opened positions, or opened alone.
* **The bound** (`ZkLayoutRare`, a fact on the layout): the ideal opening meets the first set with
  probability at most `goodError` (`idealOpening_not_goodStop_le`), and `LeafOpen` with
  probability at most `goodError` too (`idealOpening_leafOpen_le`). In leanPCS's layout,
  `LeanPcs.Zk.Stop.IdealEvent` proves them from the bad set of `LeanPcs.Zk.Alg.Bad`.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The set -/

/-- Every challenges have a view. -/
theorem StopView.exists (coins : Level0Coins) : ∃ c, StopView coins c := by
  unfold StopView
  split
  · exact ⟨coins, rfl⟩
  · exact ⟨{ coins with queries := [] }, rfl, rfl⟩

/-! ## The bounds of the layout -/

variable (L) in
/-- `ZkLayout.goodError`, as a real number. -/
noncomputable def goodError : ℝ := (L.goodError : ℝ)

/-- `goodError` is nonnegative. -/
theorem goodError_nonneg : 0 ≤ goodError L := by
  unfold goodError; exact_mod_cast L.goodError_nonneg

variable (L) in
/-- **The challenges of a history that stops, that leave a leaf not hidden**: no good challenges
complete them, or some do and, for a leaf of the tree of level `0`, are no more good with the leaf
added to their other opened leaves. -/
def LeafOpen (n logInvRate : Nat) (p : Vector E n) (c : Level0Coins) : Prop :=
  ¬goodStop L n logInvRate p c ∨
    ∃ coins, Completes c coins ∧ L.good n logInvRate p coins ∧
      ∃ leaf < 2 ^ (n - 4 + logInvRate),
        ¬L.good n logInvRate p
          { coins with queries := leaf :: otherRows (n - 4 + logInvRate) leaf coins.queries }

/-- **The challenges of a masked layout are good but rarely**, at every admitted shape, for an
opening at points that hide the data and at most `2^9 - 3` opened positions: no good challenges
complete a view of the challenges of the ideal opening with probability at most `goodError`, and
a view is in `LeafOpen` with probability at most `goodError`. -/
class ZkLayoutRare (L : ZkLayout) : Prop where
  notGoodStop_le : ∀ {n logInvRate : Nat}, L.Valid n logInvRate →
    ∀ p : Vector E n, L.hides p = true →
    ∀ queries : ProbComp (List Nat), (∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) →
    Pr{let b ← idealOpening
        (fun p coins ↦ ∃ c, StopView coins c ∧ ¬goodStop L n logInvRate p c) p
        queries}[b] ≤ ENNReal.ofReal (goodError L)
  leafOpen_le : ∀ {n logInvRate : Nat}, L.Valid n logInvRate →
    ∀ p : Vector E n, L.hides p = true →
    ∀ queries : ProbComp (List Nat), (∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) →
    Pr{let b ← idealOpening
        (fun p coins ↦ ∃ c, StopView coins c ∧ LeafOpen L n logInvRate p c) p
        queries}[b] ≤ ENNReal.ofReal (goodError L)

/-- **No good challenges complete a view of the challenges of the ideal opening** with
probability at most `goodError`. -/
theorem idealOpening_not_goodStop_le [ZkLayoutRare L] {n logInvRate : Nat}
    (hvalid : L.Valid n logInvRate)
    (p : Vector E n) (hp : L.hides p = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening
        (fun p coins ↦ ∃ c, StopView coins c ∧ ¬goodStop L n logInvRate p c) p
        queries}[b] ≤ ENNReal.ofReal (goodError L) :=
  ZkLayoutRare.notGoodStop_le hvalid p hp queries hqueries

/-- **A view of the challenges of the ideal opening leaves a leaf not hidden** with probability
at most `goodError`. -/
theorem idealOpening_leafOpen_le [ZkLayoutRare L] {n logInvRate : Nat}
    (hvalid : L.Valid n logInvRate)
    (p : Vector E n) (hp : L.hides p = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening
        (fun p coins ↦ ∃ c, StopView coins c ∧ LeafOpen L n logInvRate p c) p
        queries}[b] ≤ ENNReal.ofReal (goodError L) :=
  ZkLayoutRare.leafOpen_le hvalid p hp queries hqueries

end LeanPcs.Zk.Masked

end
