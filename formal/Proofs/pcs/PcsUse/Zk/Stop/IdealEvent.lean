module

public import PcsUse.Zk.Step.IdealOpening

/-!
# The events of the ideal opening

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Stop/IdealEvent.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

What the bound of the run against the ideal opening is made of, for the opening that stops at the
first fold challenge of level `0` in `K`. A history that stops has the challenges of the opening up
to that challenge, and no position (`StopView`): the challenges the ideal opening draws, read
through the stop.

* **The set that leaves a leaf not hidden** (`LeafOpen`): challenges that no good challenges
  complete, or good challenges that are no more good with a leaf of level `0` added to their
  opened positions, or opened alone.
* **The bound** (`ZkLayoutRare`, a fact on the layout): the ideal opening meets the first set with
  probability at most `goodError` (`idealOpening_not_goodStop_le`), and `LeafOpen` with
  probability at most `goodError + leafError` (`idealOpening_leafOpen_le`). In leanPCS's layout,
  vendored `Stop/IdealEvent.lean` proves them from the bad set of `LeanVM/Pcs/Zk/Alg/Bad.lean`.
  `idealOpening_view_foldInK_le`: a view has a fold challenge in `K` with probability at most
  `foldError`, in any layout.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The set -/

/-- **The challenges `c` of a history that stops, whose fresh challenges are `coins`**: `coins`
itself if none of its fold challenges is in `K`; otherwise the batching challenge and the fold
challenges of `coins` up to the first in `K`, any after it, and no position. -/
def StopView (coins c : Level0Coins) : Prop :=
  match coins.alphas.findIdx? (fun x ↦ inK x) with
  | none => c = coins
  | some j => c.epsilon = coins.epsilon ∧ c.alphas.take (j + 1) = coins.alphas.take (j + 1) ∧
      c.queries = []

/-- Every challenges have a view. -/
theorem StopView.exists (coins : Level0Coins) : ∃ c, StopView coins c := by
  unfold StopView
  split
  · exact ⟨coins, rfl⟩
  · exact ⟨{ coins with queries := [] }, rfl, rfl, rfl⟩

/-- The positions of `Q` that are leaves of a tree of a height, other than `leaf`. -/
def otherRows (height leaf : Nat) (Q : List Nat) : List Nat :=
  Q.filter fun q ↦ decide (q < 2 ^ height ∧ q ≠ leaf)

/-- Two lists with the same first `k` entries have the same `i`-th entry, for `i < k`. -/
theorem getElem?_eq_of_take_eq {α : Type} {l l' : List α} {k i : Nat}
    (h : l.take k = l'.take k) (hi : i < k) : l[i]? = l'[i]? := by
  rw [← List.getElem?_take_of_lt hi, h, List.getElem?_take_of_lt hi]

/-- **A view of challenges has a fold challenge in `K` exactly when they have one.** -/
theorem StopView.exists_inK_iff {coins c : Level0Coins} (hv : StopView coins c) :
    (∃ x ∈ c.alphas, inK x = true) ↔ ∃ x ∈ coins.alphas, inK x = true := by
  unfold StopView at hv
  split at hv
  · rw [hv]
  · next j hsome =>
    obtain ⟨hj, hjK, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hsome
    have hcj : c.alphas[j]? = some coins.alphas[j] := by
      rw [getElem?_eq_of_take_eq hv.2.1 (Nat.lt_add_one j), List.getElem?_eq_getElem hj]
    exact ⟨fun _ ↦ ⟨_, List.getElem_mem hj, hjK⟩, fun _ ↦ ⟨_, List.mem_of_getElem? hcj, hjK⟩⟩

/-- **A view of the challenges of the ideal opening has a fold challenge in `K`** with
probability at most `foldError`: it has one exactly when the challenges have one. -/
theorem idealOpening_view_foldInK_le {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening
        (fun _ _ coins ↦ ∃ c, StopView coins c ∧ ∃ x ∈ c.alphas, inK x = true) choose
        queries}[b] ≤ ENNReal.ofReal foldError := by
  refine (prEvent_mono (idealDraws choose queries) _ _ fun y h ↦ ?_).trans
    (idealOpening_foldInK_le choose queries)
  obtain ⟨c, hv, hc⟩ := h
  exact hv.exists_inK_iff.mp hc

/-! ## The bounds of the layout -/

/-- `ZkLayout.goodError`, as a real number. -/
noncomputable def goodError : ℝ := (ZkLayout.goodError : ℝ)

/-- `ZkLayout.leafError`, as a real number. -/
noncomputable def leafError : ℝ := (ZkLayout.leafError : ℝ)

theorem goodError_nonneg : 0 ≤ goodError := by
  unfold goodError; exact_mod_cast ZkLayout.goodError_nonneg

theorem leafError_nonneg : 0 ≤ leafError := by
  unfold leafError; exact_mod_cast ZkLayout.leafError_nonneg

/-- **The challenges of a history that stops, that leave a leaf not hidden**: no good challenges
complete them, or some do and, for a leaf of the tree of level `0`, are no more good with that leaf
as their only opened position, or with the leaf added to their other opened leaves. -/
def LeafOpen (n logInvRate : Nat) (p : Vector E n) (z : List E) (c : Level0Coins) : Prop :=
  ¬goodStop n logInvRate p z c ∨
    ∃ coins, Completes c coins ∧ ZkLayout.good n logInvRate p z coins ∧
      ∃ leaf < 2 ^ (n - 4 + logInvRate),
        ¬ZkLayout.good n logInvRate p z { coins with queries := [leaf] } ∨
          ¬ZkLayout.good n logInvRate p z
            { coins with queries := leaf :: otherRows (n - 4 + logInvRate) leaf coins.queries }

/-- **The challenges of a masked layout are good but rarely**, at every admitted shape, for an
opening at points that hide the data and at most `2^9 - 3` opened positions: no good challenges
complete a view of the challenges of the ideal opening with probability at most `goodError`, and
a view is in `LeafOpen` with probability at most `goodError + leafError`. -/
class ZkLayoutRare : Prop where
  notGoodStop_le : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate →
    ∀ choose : List E → Vector E n × E, (∀ z, ZkLayout.hides (choose z).1 = true) →
    ∀ queries : ProbComp (List Nat), (∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) →
    Pr{let b ← idealOpening
        (fun p z coins ↦ ∃ c, StopView coins c ∧ ¬goodStop n logInvRate p z c) choose
        queries}[b] ≤ ENNReal.ofReal goodError
  leafOpen_le : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate →
    ∀ choose : List E → Vector E n × E, (∀ z, ZkLayout.hides (choose z).1 = true) →
    ∀ queries : ProbComp (List Nat), (∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) →
    Pr{let b ← idealOpening
        (fun p z coins ↦ ∃ c, StopView coins c ∧ LeafOpen n logInvRate p z c) choose
        queries}[b] ≤ ENNReal.ofReal (goodError + leafError)

/-- **No good challenges complete a view of the challenges of the ideal opening** with
probability at most `goodError`. -/
theorem idealOpening_not_goodStop_le [ZkLayoutRare] {n logInvRate : Nat}
    (hvalid : ZkLayout.Valid n logInvRate)
    (choose : List E → Vector E n × E) (hchoose : ∀ z, ZkLayout.hides (choose z).1 = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening
        (fun p z coins ↦ ∃ c, StopView coins c ∧ ¬goodStop n logInvRate p z c) choose
        queries}[b] ≤ ENNReal.ofReal goodError :=
  ZkLayoutRare.notGoodStop_le hvalid choose hchoose queries hqueries

/-- **A view of the challenges of the ideal opening leaves a leaf not hidden** with probability
at most `goodError + leafError`. -/
theorem idealOpening_leafOpen_le [ZkLayoutRare] {n logInvRate : Nat}
    (hvalid : ZkLayout.Valid n logInvRate)
    (choose : List E → Vector E n × E) (hchoose : ∀ z, ZkLayout.hides (choose z).1 = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening
        (fun p z coins ↦ ∃ c, StopView coins c ∧ LeafOpen n logInvRate p z c) choose
        queries}[b] ≤ ENNReal.ofReal (goodError + leafError) :=
  ZkLayoutRare.leafOpen_le hvalid choose hchoose queries hqueries

end LeanPcs.Zk.Masked

end
