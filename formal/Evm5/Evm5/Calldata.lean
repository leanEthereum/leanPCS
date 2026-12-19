-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- The calldata's layout is `crates/membership/evm/src/v5z.rs`'s (`calldata`) on the previous PCS's 32-byte roots, as
-- `formal/Implementation/Calldata.lean` has today's.
import Evm5.Reduce
import Implementation.Calldata
import PcsQuotient5.Verifier

/-!
# The calldata of a v5c proof, and v5c's chain

`calldata` is `v5z.rs`'s (v5c; no selector, no frame's index: the contract finds the frame of PCS claims by a scan,
which the Lean abstracts as the declared claims): the statement's `64` bytes, the two roots' `32` bytes each
(`W`'s, then `T`'s: the digests their halves name, `rootOfHalves`; a proof whose roots' halves have a top limb has no
calldata, as the Rust's `NotARoot`; the deployed contract on leanPCS has `40`-byte roots, which the Statement's
claims do not yet model), the seven other scalars of the reduction's proof, `24` bytes each (`elementBytes`: the two
out-of-domain answers, `X, C, S`, `next_u`, `next_v`): `296` bytes. What the contract reads is
`Implementation.deployed`: the deployed Keccak-256 and the circuit's commitment in storage.

`chainVals`: the Statement's leaves for a proof (the statement, the challenges of v5c's Keccak-256 chain, the proof's
values); `reduce_eq`: `PcsQuotient5.reduce5` is `claimsAt5` at those challenges.
-/

set_option linter.unusedSectionVars false

namespace Evm5

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Rpm PcsQuotient
  PcsQuotient.Transcript PcsQuotient5 Implementation

/-- The reduction's proof's scalars that are not roots' halves, in the order of the calldata: the two out-of-domain
answers, `X, C, S`, `next_u`, `next_v`. -/
def scalarsOf (p : V5zCore.ReductionProof5) : List E :=
  [p.witness.ood, p.table.ood] ++ List.ofFn p.vals ++ [p.nextU, p.nextV]

/-- **`v5z.rs`'s `calldata`**: the statement, the two roots' bytes, the other scalars (no selector, no frame's
index); `none` for a proof whose roots' halves have a top limb. -/
def calldata (stmt : Statement) (p : V5zCore.ReductionProof5) : Option (List UInt8) := do
  let rw ← rootOfHalves p.witness.root
  let rt ← rootOfHalves p.table.root
  pure ((stmt.y.toList ++ stmt.root.toList) ++
    ([rw, rt].flatMap digestBytes ++ (scalarsOf p).flatMap elementBytes))

/-! ## The chain -/

/-- The chain's states: the seed, then after `W`, `T`, the five values, and an empty squeeze. -/
def states (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) : List Digest :=
  let s0 := keccak256 (label5 index stmt)
  let s1 := stOf s0 [p.witness.root.1, p.witness.root.2, p.witness.ood]
  let s2 := stOf s1 [p.table.root.1, p.table.root.2, p.table.ood]
  let s3 := stOf s2 (List.ofFn p.vals ++ [p.nextU, p.nextV])
  let s4 := stOf s3 []
  [s0, s1, s2, s3, s4]

/-- **The Statement's leaves** for a proof: the statement, the challenges `α, s, t, r` of its chain, its
values. -/
def chainVals (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) : Formula.Vals :=
  let s := states index stmt p
  ⟨stmt, challengeOf (s.getD 1 default), challengeOf (s.getD 2 default), challengeOf (s.getD 3 default),
    challengeOf (s.getD 4 default), p.vals, p.nextU, p.nextV⟩

/-- **v5c's reduction** on a proof whose roots name digests: the commitments, and `claimsAt5` at the chain's
challenges. -/
theorem reduce_eq (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) {rw rt : Digest}
    (hw : rootOfHalves p.witness.root = some rw) (ht : rootOfHalves p.table.root = some rt) :
    reduce5 22 index stmt p =
      (claimsAt5 22 stmt (chainVals index stmt p).α (chainVals index stmt p).s (chainVals index stmt p).t
        (chainVals index stmt p).r p.vals p.nextU p.nextV).map
        fun claims ↦ ⟨⟨⟨rw, p.witness.ood⟩, ⟨rt, p.table.ood⟩⟩, claims⟩ := by
  have hs : Supported 22 := by decide
  simp only [reduce5, reduceWith5, readCommitment, Chain.startWith, Chain.squeezeWith, Chain.absorb,
    hw, ht, Option.map_some, if_neg (not_not.mpr hs), foldl_absorb]
  rfl

theorem calldata_some {stmt : Statement} {p : V5zCore.ReductionProof5} {cd : List UInt8}
    (h : calldata stmt p = some cd) : ∃ rw rt,
      rootOfHalves p.witness.root = some rw ∧ rootOfHalves p.table.root = some rt ∧
      cd = (stmt.y.toList ++ stmt.root.toList) ++
        ([rw, rt].flatMap digestBytes ++ (scalarsOf p).flatMap elementBytes) := by
  unfold calldata at h
  rcases hw : rootOfHalves p.witness.root with _ | rw <;> rw [hw] at h
  · cases h
  rcases ht : rootOfHalves p.table.root with _ | rt <;> rw [ht] at h
  · cases h
  exact ⟨rw, rt, rfl, rfl, (Option.some.inj h).symm⟩

end Evm5
