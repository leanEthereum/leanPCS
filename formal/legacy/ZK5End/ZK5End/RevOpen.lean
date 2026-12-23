-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`): the leaves an opening shows, read off its proof against the committed levels. About
-- leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) proofs and Merkle openings (`Statement/LeanVmVerifier.lean`'s
-- `Opening`, `Statement/Prover/Run.lean`'s `Tree.opening`).
import PcsQuotient5
import MerkleHide
import PlainZkTable.Compose
import WhirView.Path

/-!
# The leaves an opening shows: `revOpen`

A proof's Merkle openings carry a row and its authentication path (`Opening`: `leaf`, `path`), not the row's
position: WHIR samples the positions from the transcript. The opening of the tree `⟨H, word, lv⟩` at `q` is
`⟨word i, pathAt H lv i⟩`, `i = q % 2^H` (`Tree.opening`), its path the siblings of `i`'s ancestors in the levels
`lv`. So the positions are read off the paths against the committed levels:

**`revOpen L lv (c, claim) o`**: on a proof, the leaves `i` whose path `pathAt H lv i` (`H` the table's tree height,
`L.n - laneFold + logInvRate`) is the path of one of the proof's first `q0 n` openings (`n` the claim's coordinates:
WHIR's level-0 query count, the openings of the committed table, `WhirView.runFrom_reach0`), at an admissible `n`
of at most `64` coordinates; nothing on no proof, or at another `n`. Where `lv`'s level-0 digests are distinct these
are exactly the opened positions (`AdaptCutRevOpen`: `rowsAt_revOpen`).
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient

set_option autoImplicit false

noncomputable section

/-- **The authentication path of the leaf `i`** in the levels `lv` of a tree of height `H`: the sibling of `i`'s
ancestor at each level, leaf level first (`Tree.opening`'s path). -/
def pathAt (H : ℕ) (lv : Array (Array Digest)) (i : ℕ) : List Digest :=
  (List.range H).map fun l ↦ (lv.getD l #[]).getD (sibling (i / 2 ^ l)) default

/-- **The height of a layout's committed tree** (`StepWT.height L.n`). -/
def treeH (L : V5zCore.Layout) : ℕ := L.n - PcsQuotient.laneFold + logInvRate

open Classical in
/-- **The leaves an opening shows**, at the committed levels `lv`, the commitment and claim, and the opening's
output: on a proof, the leaves whose path in `lv` is one of its first `q0 n` openings' paths (`n` admissible, at
most `64`); nothing otherwise. -/
def revOpen (L : V5zCore.Layout) :
    Array (Array Digest) → Commitment × Claim → Option Compile.Proof →
      Finset (Fin (V5zCore.PlainZkTable.nLeaves L))
  | _, _, none => ∅
  | lv, (_, claim), some pr =>
    if Whir.Admissible claim.point.length logInvRate ∧ claim.point.length ≤ 64 then
      Finset.univ.filter fun i ↦
        ∃ op ∈ pr.openings.take (WhirView.q0 claim.point.length), op.path = pathAt (treeH L) lv i.val
    else ∅

@[simp] theorem revOpen_none (L : V5zCore.Layout) (lv : Array (Array Digest)) (cc : Commitment × Claim) :
    revOpen L lv cc none = ∅ := rfl

/-- **The level-0 digests of `lv` are distinct** on the `2^H` leaves. -/
def Distinct0 (H : ℕ) (lv : Array (Array Digest)) : Prop :=
  ∀ a b, a < 2 ^ H → b < 2 ^ H → (lv.getD 0 #[]).getD a default = (lv.getD 0 #[]).getD b default → a = b

end

end V5z
