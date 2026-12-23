module

public import PcsUse.Zk.Main
public import Spec.Membership.Layout
public import Spec.Membership.Verifier

/-!
# What the membership proof's two masked layouts must satisfy

The membership proof commits `W` and `T` in masked layouts (`crates/pcs_claim/src/mask.rs`,
`crates/membership/quotient/src/v5z/layout.rs`, `docs/night/mmask.md`) and opens each once with a
plain leanPCS opening. `zeroKnowledge_holds` (`Main.lean`) simulates such an opening from the
claim's value, for any `ZkLayout` with its facts. This module states, as `Prop`s, what a `ZkLayout`
must be and satisfy to stand for `W`'s and for `T`'s layout (`WLayoutReq`, `TLayoutReq`); their
proofs are WP-M3's, from Lemmas 3′ and 6′ of `docs/night/mmask.md`.

* **The layout** (`IsWLayout`, `IsTLayout`): the shape admitted is the deployed one only (`W`:
  `2^24` data words in `2^26`; `T`: `TData`'s `9 · 2^23 + 3` words in `2^28`; rate `1/2`); the table
  is `Spec.Membership.wTable` / `tTable` of the data and of masks read from the uniform table at
  distinct positions (`wMaskLow`, `wMaskHigh`, `tMaskWords`: the words `wDraws` / `tDraws` draw,
  each a uniform word of its own, as the honest prover's `draw` gives them); the point is the
  verifier's (`embedPoint`; `tEmbedPoint`, the copy claim's point with its constants
  `limbCoordinates` and `0`).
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
    constant coefficient of the first round message, the out-of-domain answer kept, at the
    out-of-domain points the layout admits (`oodOk`: all for `W`; for `T` those that read the
    `κ`-masks, `eKap(z₂₀, z₂₁) ≠ 0`, which its good challenges require: `oodOk_of_good`).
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

open Spec.Membership

/-- `W`'s data variables: `2^24` data words, `logRows + 2`, in its table of `2^26` (`wLayout`). -/
def wDataVars : Nat := logRows + 2

/-- `T`'s data variables: its table of `2^28` words is `2^(tDataVars + 2)` (`tLayout`). -/
def tDataVars : Nat := logRows + 4

/-- `T`'s kernel size `m` (`tTable m`, `tLayout = tLayoutOf m`). -/
def tKernel : Nat := logRows + 2

theorem wLayout_tableVars : wLayout.tableVars = wDataVars + 2 := by decide

theorem tLayout_tableVars : tLayout.tableVars = tDataVars + 2 := by decide

/-- `W`'s masks of the `h = 0` half of lane `lane`, read from a table of `2^n` uniform words at the
positions they take in `wTable` (`STREAM_W + lane`'s words). -/
def wMaskLow (n : Nat) (masks : Array K) (lane : Nat) : Array K :=
  Array.ofFn (n := 2 ^ (inLane n - 1)) fun x ↦ masks.getD (lane * 2 ^ inLane n + x.val) 0

/-- `W`'s masks of the `h = 1` half of lane `lane` (`STREAM_W + 64 + lane`'s words), likewise. -/
def wMaskHigh (n : Nat) (masks : Array K) (lane : Nat) : Array K :=
  Array.ofFn (n := 2 ^ (inLane n - 1)) fun x ↦
    masks.getD (lane * 2 ^ inLane n + 2 ^ (inLane n - 1) + x.val) 0

/-- `T`'s masks of chunk `c` of lane `lane` (`tDraws`' stream of `(lane, c)`), read from a table of
uniform words at distinct positions: lane `lane`'s block of `4 · 2^xb` words, chunk `c`'s
`4 · maskChunk m` of them. -/
def tMaskWords (m : Nat) (masks : Array K) (lane c : Nat) : Array K :=
  Array.ofFn (n := 4 * maskChunk m) fun k ↦
    masks.getD (lane * 2 ^ (kernelBits m + 2) + c * (4 * maskChunk m) + k.val) 0

/-- The words of `T`'s data: three columns of three limbs of `8 · 2^xb` words, then `B₁`'s three
limbs (`TData`). -/
def tDataLen : Nat := 9 * 2 ^ (kernelBits tKernel + 3) + 3

/-- `T`'s data (`TData`) from its `tDataLen` words, in the order of `tDataLen`. -/
def tDataOf (words : Array K) : TData :=
  let len := 2 ^ (kernelBits tKernel + 3)
  ⟨Array.ofFn (n := 3) fun col ↦ Array.ofFn (n := 3) fun limb ↦
      Array.ofFn (n := len) fun w ↦ words.getD ((3 * col.val + limb.val) * len + w.val) 0,
    Array.ofFn (n := 3) fun limb ↦ words.getD (9 * len + limb.val) 0⟩

/-- **`T`'s copy claim's point** (`Verifier.lean`'s `copyPoint`) of a data point: its first `xb`
coordinates, the limb coordinates `limbCoordinates` and `0`, then the next `25 − xb`. -/
def tEmbedPoint (q : List E) : List E :=
  let xb := kernelBits tKernel
  q.take xb ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ (q.drop xb).take (25 - xb)

/-- **A `ZkLayout` is `W`'s deployed layout** (`masked_witness`): it admits `W`'s shape only, at
leanPCS's rate; its data are `2^24` words; its table is `wTable` of the data and of the masks read
at their own positions; its point is the witness claim's (`embedPoint`). -/
structure IsWLayout [ZkLayout] : Prop where
  valid : ∀ n logInvRate,
    ZkLayout.Valid n logInvRate ↔ n = wDataVars ∧ logInvRate = Spec.Frame.logInvRate
  dataLen : ZkLayout.dataLen wDataVars = 2 ^ wDataVars
  table : ∀ (data : Vector K (ZkLayout.dataLen wDataVars))
    (masks : Vector K (2 ^ (wDataVars + 2))),
    (ZkLayout.table data masks).toArray = wTable (wDataVars + 2) data.toArray
      (wMaskLow (wDataVars + 2) masks.toArray) (wMaskHigh (wDataVars + 2) masks.toArray)
  point : ∀ p : Vector E wDataVars, (ZkLayout.point p).toList = embedPoint p.toList

/-- **A `ZkLayout` is `T`'s deployed layout** (`data_columns`, `put_b1`, `kernel_masks`): it admits
`T`'s shape only, at leanPCS's rate; its data are `TData`'s `tDataLen` words; its table is `tTable`
of the data and of the masks read at distinct positions; its point is the copy claim's
(`tEmbedPoint`, which reads `25` coordinates of the data point). -/
structure IsTLayout [ZkLayout] : Prop where
  valid : ∀ n logInvRate,
    ZkLayout.Valid n logInvRate ↔ n = tDataVars ∧ logInvRate = Spec.Frame.logInvRate
  dataLen : ZkLayout.dataLen tDataVars = tDataLen
  table : ∀ (data : Vector K (ZkLayout.dataLen tDataVars))
    (masks : Vector K (2 ^ (tDataVars + 2))),
    (ZkLayout.table data masks).toArray =
      tTable tKernel (tDataOf data.toArray) (tMaskWords tKernel masks.toArray)
  point : ∀ p : Vector E tDataVars, (ZkLayout.point p).toList = tEmbedPoint p.toList

/-- **The bad challenges' bounds of a membership layout**: `goodError ≤ 2^-120` and
`leafError ≤ 2^-150` (`docs/night/mmask.md` §3: about `2^-122`, and the leaves' lanes
`2^-156`-type). -/
def MembershipErrors [ZkLayout] : Prop :=
  ZkLayout.goodError ≤ 1 / 2 ^ 120 ∧ ZkLayout.leafError ≤ 1 / 2 ^ 150

/-- **What `W`'s layout must satisfy** (Lemma 3′): a `ZkLayout` of `W`'s deployed layout, with the
facts of the proof and the bad challenges' bounds. -/
def WLayoutReq [ZkLayout] : Prop :=
  IsWLayout ∧ ZkLayoutFacts ∧
    ZkLayoutM2 ∧ ZkLayoutRare ∧ MembershipErrors

/-- **What `T`'s layout must satisfy** (Lemma 6′, masks at `r = 9`): a `ZkLayout` of `T`'s
deployed layout, with the facts of the proof and the bad challenges' bounds. -/
def TLayoutReq [ZkLayout] : Prop :=
  IsTLayout ∧ ZkLayoutFacts ∧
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

/-- info: 'LeanPcs.Zk.Masked.wLayout_tableVars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms wLayout_tableVars

end LeanPcs.Zk.Masked

end
