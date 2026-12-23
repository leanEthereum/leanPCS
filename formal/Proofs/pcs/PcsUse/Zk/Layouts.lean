module

public import PcsUse.Zk.Main
public import Spec.Membership.Layout

/-!
# What the membership proof's two masked layouts must satisfy

The membership proof commits `W` and `T` in masked layouts (`crates/pcs_claim/src/mask.rs`,
`crates/membership/quotient/src/v5z/layout.rs`, `docs/night/mmask.md`) and opens each once with a
plain leanPCS opening. `zeroKnowledge_holds` (`Main.lean`) simulates such an opening from the
claim's value, for any `ZkLayout` with its facts. This module states, as `Prop`s, what a `ZkLayout`
must be and satisfy to stand for `W`'s and for `T`'s layout (`WLayoutReq`, `TLayoutReq`); their
proofs are WP-M3's, from Lemmas 3′ and 6′ of `docs/night/mmask.md`.

* **The layout** (`IsLayoutOf`): the shapes admitted are the deployed one only (`W`: `2^24` data
  words in `2^26`, `T`: the kernel layout's data in `2^28`; rate `1/2`); the table and the point
  are `Spec.Membership.MaskedLayout.embed` and `.embedPoint` there; the value is the table's at the
  point.
* **The algebra** (`ZkLayoutFacts`), field by field, from Lemmas 3′ (`W`) and 6′ (`T`):
  - `layoutEval`: the claim's point reads the data alone (`W`: `h = 1`, `a = 0`; `T`: the kernel
    `N`'s masks vanish under the constants' weights `e_P ⊗ e_B`).
  - `existsHiding`, `existsData`, `hides_of_good`: some point hides the data, and at a hiding
    point the data takes any value; good challenges are at hiding points.
  - `existsOodMask`: stage 3 alone (`ν ⊗ G ⊗ κ`, (N4), (N5′)) sets the out-of-domain answer.
  - `cancel`: the three stages, (N1′), (N3′), (N5′), (K2′) for `T`, given `good`.
  - `moveBlock`: stage 2 with one more query, the unopened leaf, sets `rowBlock` of its row: 17
    words of lanes whose masks are short runs, outside the dense partner groups `D` from which
    stage 2's basis lanes are chosen (`W`: 32 data lanes; `T`: the 21 data lanes at `a = 0` and
    the 6 partner lanes of `S` at `a = 1`).
  - `freeRows`, `firstMessage`: masks of no data give `2^1088` distinct rows at a leaf, and any
    constant coefficient of the first round message, the out-of-domain answer kept.
* **`ZkLayoutM2`**: two planted leaves are equal with probability at most `m2Error = 2^-200`.
* **`ZkLayoutRare`**: the ideal opening's challenges are not `good` with probability at most
  `goodError`, and are in `LeafOpen` with at most `goodError + leafError`: the bad set of
  `docs/night/mmask.md` §3 (`α_0, α_1, α_2 ∉ K`, (N2), (N4) and the separating points'
  distinctness conditions), at most about `2^-122` (`MembershipErrors`).

**`T`'s first sponge block (the plan's Q1).** The proof here, leanPCS's, runs its Merkle hybrid
after the indifferentiability transfer (`RealCloseRom`), in the random-oracle model where a leaf's
digest is `H` of the leaf's whole row. A planted leaf is hit when `H` is asked at the row's bytes,
so what the hybrid needs is `moveBlock` for any 17 words of the row (`ZkLayout.rowBlock`), not for
the first sponge block. The current pruned `T` has 27 such lanes (one of them in the first block):
it fails no hypothesis here, and neither `MASK_EMPTY_GROUPS` (option (a)) nor a hybrid from the
second absorption (option (b)) is needed. The first-block argument of `docs/night/mmask.md` (V5) is
that of the previous Lean's permutation-level hybrid.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

open LeanVM.Parameters

/-- The rate exponent of the membership proof's openings (`docs/ZK_PLAIN_WHIR.md` §1: rate
`1/2`). -/
def membershipLogInvRate : Nat := 1

/-- `W`'s data variables: `2^24` data words in a table of `2^26` (`v5z/layout.rs`). -/
def wDataVars : Nat := 24

/-- `T`'s data variables: a table of `2^28` words (`v5z/layout.rs`, the kernel layout with
partner lanes), its data at most `2^26` words. -/
def tDataVars : Nat := 26

/-- **A `ZkLayout` stands for a deployed masked layout**: it admits that layout's shape only, its
table is the layout's embedding of the data and the masks, and its point the layout's embedding of
the data point. -/
structure IsLayoutOf [ZkLayout] (layout : Spec.Membership.MaskedLayout) (n logInvRate : Nat) :
    Prop where
  valid : ∀ n' logInvRate', ZkLayout.Valid n' logInvRate' ↔ n' = n ∧ logInvRate' = logInvRate
  table : ∀ (data : Vector K (2 ^ n)) (masks : Vector K (2 ^ (n + 2))),
    (ZkLayout.table data masks).toArray = layout.embed data.toArray masks.toArray
  point : ∀ p : Vector E n, (ZkLayout.point p).toList = layout.embedPoint p.toList

/-- **The bad challenges' bounds of a membership layout**: `goodError ≤ 2^-120` and
`leafError ≤ 2^-150` (`docs/night/mmask.md` §3: about `2^-122`, and the leaves' lanes
`2^-156`-type). -/
def MembershipErrors [ZkLayout] : Prop :=
  ZkLayout.goodError ≤ 1 / 2 ^ 120 ∧ ZkLayout.leafError ≤ 1 / 2 ^ 150

/-- **What `W`'s layout must satisfy** (Lemma 3′): a `ZkLayout` of `W`'s deployed layout, with the
facts of the proof and the bad challenges' bounds. -/
def WLayoutReq [ZkLayout] : Prop :=
  IsLayoutOf Spec.Membership.wLayout wDataVars membershipLogInvRate ∧ ZkLayoutFacts ∧
    ZkLayoutM2 ∧ ZkLayoutRare ∧ MembershipErrors

/-- **What `T`'s layout must satisfy** (Lemma 6′, masks at `r = 9`): a `ZkLayout` of `T`'s
deployed layout, with the facts of the proof and the bad challenges' bounds. -/
def TLayoutReq [ZkLayout] : Prop :=
  IsLayoutOf Spec.Membership.tLayout tDataVars membershipLogInvRate ∧ ZkLayoutFacts ∧
    ZkLayoutM2 ∧ ZkLayoutRare ∧ MembershipErrors

set_option exponentiation.threshold 1100 in
/-- **A layout's bound under the membership bounds**: `zkBound Q` is at most
`3 · 2^-120 + (Q + 2^35) / 2^189 + (Q + 2^82)² / 2^508`. -/
theorem zkBound_le_of_errors [ZkLayout] (h : MembershipErrors) (Q : Nat) :
    zkBound Q ≤
      3 / 2 ^ 120 + (((Q : Rat) + 2 ^ 35) / 2 ^ 189 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508) := by
  unfold zkBound
  have h1 := h.1
  have h2 := h.2
  have : (1 : Rat) / 2 ^ 150 ≤ 1 / 2 ^ 120 := by norm_num
  linarith

/-- **One opening of a membership layout is zero knowledge**, given the layout's requirement
(`W`'s or `T`'s): `zeroKnowledge_holds` at the layout. -/
theorem zeroKnowledge_of_req [ZkLayout] (h : WLayoutReq ∨ TLayoutReq) :
    ZeroKnowledge zkSimulator zkBound := by
  have hfacts : ZkLayoutFacts ∧ ZkLayoutM2 ∧ ZkLayoutRare := by
    rcases h with ⟨-, hf, hm, hr, -⟩ | ⟨-, hf, hm, hr, -⟩ <;> exact ⟨hf, hm, hr⟩
  obtain ⟨hf, hm, hr⟩ := hfacts
  exact zeroKnowledge_holds

/-- info: 'LeanPcs.Zk.Masked.zeroKnowledge_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroKnowledge_holds

/-- info: 'LeanPcs.Zk.Masked.zeroKnowledge_of_req' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroKnowledge_of_req

/-- info: 'LeanPcs.Zk.Masked.zkBound_le_of_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zkBound_le_of_errors

end LeanPcs.Zk.Masked

end
