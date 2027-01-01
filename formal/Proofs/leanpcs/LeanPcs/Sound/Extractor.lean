module

public import LeanPcs.Sound.StackClaim
public import LeanPcs.Sound.Cert
public import LeanPcs.Kit
public import LeanPcs.Protocol.Compile.Rom.Extract

/-!
# leanPCS's commit-time extractor

The straight-line extractor of `Security.LeanPcs.Extraction` (`LeanPCS/Security/LeanPcs.lean`) and the
event outside which it is correct given the static condition (`Static`, `LeanPcs.Sound.Cert`).

## The extractor

From the hash answers known when the commitment is output, a partial function on the hash oracle's
inputs (a message, then the suffix byte of its padding):

1. the word level `0` commits to under the root, read off the answers by a reading `rd`: for
   leanPCS `wordUnder`, the Merkle tree inverted on the SHAKE256-320 answers (the engine's
   `Compile.Rom.extract`);
2. its candidates at level `0`'s threshold (`Candidates … (thr0 shape) W`): level `0` is analysed
   in the unique-decoding regime, so there is at most one (`candidates_subsingleton`);
3. the words of that candidate, if there is one (`extractAt`).

`extractAt` reads the word alone, `extractOn` is the extractor on hash answers, and leanPCS's
extractor (`pcsExtractor`, `LeanPcs.Sound.PcsExtractor`) is `extractOn` at `wordUnder`, on the hash
evaluations of the commit log. `extractAt_of_static`: given the static condition at the word, the
extracted words satisfy the claim.

## The event

On the ordered log of the hash oracle and the permutation (`Rom.Log 5`, the engine's log at
digests of five words), `k` the length of its prefix at the commitment, `RootHit` (iii): a hash
answer after the commitment is the committed root. Outside it and the engine's failure the word
under the root is the same at the commitment and at the end (`extract_of_static`), so the
extractor is correct given the static condition at the end; its probability is
`LeanPcs.Sound.RootHit`'s.
-/

open LeanPCS

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs Spec.Keccak Spec.Field LeanPcs.Protocol LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile Spec.Prover LeanPcs.Protocol.EndToEnd

/-! ## The extractor on a word -/

open Classical in
/-- **The extractor on a word**: the words of the one candidate of `W` at the threshold `A`, if
there is exactly one; `none` otherwise. -/
noncomputable def extractAt (μ R A : ℕ) (W : Word) : Option (Vector K (2 ^ μ)) :=
  if h : ∃ q, Candidates μ R A W = {q} then some h.choose.values else none

/-- The extractor returns the words of the one candidate. -/
theorem extractAt_eq_some {μ R A : ℕ} {W : Word} {q : Column μ}
    (h : Candidates μ R A W = {q}) : extractAt μ R A W = some q.values := by
  unfold extractAt
  split
  next hex =>
    rw [Set.singleton_eq_singleton_iff.mp (hex.choose_spec.symm.trans h)]
  next hne =>
    exact absurd ⟨q, h⟩ hne

/-- **The extractor is correct given the static condition**: at a valid shape, if some candidate
of `W` at level 0's threshold satisfies the claim, it is the only candidate, and the extractor
returns its words, of which the claim holds. -/
theorem extractAt_of_static {shape : Shape} (hv : shape.Valid) {W : Word}
    {claim : PcsClaim shape.n} (hst : Static shape W claim.point.toList claim.value) :
    ∃ words, extractAt shape.n shape.logInvRate (thr0 shape) W = some words ∧
      claim.Holds words := by
  obtain ⟨q, hq, hclaim⟩ := hst
  exact ⟨q.values, extractAt_eq_some ((candidates_subsingleton hv W).eq_singleton_of_mem hq),
    PcsClaim.holds_of_stackClaim hclaim⟩

/-! ## The extractor on hash answers -/

/-- **A reading of the committed word**: the word of a shape under a root, read off hash
answers. -/
abbrev WordReading : Type := (Bytes → Option Digest320) → Shape → Digest320 → Word

variable (rd : WordReading)

/-- **The extractor on hash answers**, for a reading `rd` of the committed word: `extractAt` on
the word under the commitment's root, at level `0`'s threshold. -/
noncomputable def extractOn (shape : Shape) (commitment : Commitment)
    (answers : Bytes → Option Digest320) : Option (Vector K (2 ^ shape.n)) :=
  extractAt shape.n shape.logInvRate (thr0 shape) (rd answers shape commitment.root)

/-- **The word under a root**: the word the Merkle tree of level `0` commits to under the
SHAKE256-320 answers (the engine's `Compile.Rom.extract`), `2^(n - 6 + ν_0)` leaves of `2^6`
words. -/
noncomputable def wordUnder : WordReading := fun answers shape root ↦
  Rom.extract (fun x ↦ answers (x ++ [shakeTag])) root (rootHeight shape) (2 ^ laneBits)

/-! ## The event -/

/-- **(iii) The root is hit**: an entry from position `k` on is a hash answer equal to `root`. -/
def RootHit (root : Digest320) (k : ℕ) (ℓ : Rom.Log 5) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), k ≤ j ∧ ∃ x, ℓ[j] = .inl (x, root)

variable {rd} in
/-- **Correctness of the extractor given the static condition.** On a log `ℓ` without the
engine's failure whose prefix of length `k` holds the answers at the commitment, with no root hit
after `k` (iii), if the static condition holds at the word under the root at the end, the
extractor on the prefix returns words of which the claim holds: the word under the root is stable
from the commitment on, no entry of the root's tree coming after it
(`Compile.Rom.extract_take_eq`). -/
theorem extract_of_static {R : Rom.HashRefs kit} {shape : Shape} (hv : shape.Valid)
    {commitment : Commitment} {claim : PcsClaim shape.n} {ℓ : Rom.Log 5} {k : ℕ}
    (hfail : ¬ Rom.Fail R ℓ) (hroot : ¬ RootHit commitment.root k ℓ)
    (hst : Static shape
      (Rom.extract (kit.hashAt ℓ) commitment.root (rootHeight shape) (2 ^ laneBits))
      claim.point.toList claim.value) :
    ∃ words, extractOn wordUnder shape commitment (Rom.lookL (ℓ.take k)) = some words ∧
      claim.Holds words := by
  have hstab : wordUnder (Rom.lookL (ℓ.take k)) shape commitment.root =
      wordUnder (Rom.lookL ℓ) shape commitment.root := by
    refine Rom.extract_take_eq hfail (fun i hi x hei ↦ ?_) _ _
    by_contra hki
    exact hroot ⟨i, hi, Nat.le_of_not_lt hki, x, hei⟩
  rw [extractOn, hstab]
  exact extractAt_of_static hv hst

end LeanPcs
end

namespace LeanPCS.Spec.LeanPcs

@[expose] public section

/-- A valid shape has fewer than `256` variables. -/
theorem Shape.Valid.n_lt {shape : Shape} (h : shape.Valid) : shape.n < 256 := by
  have := h.2.1
  simp only [maxVariables] at this
  omega

end
end LeanPCS.Spec.LeanPcs

@[expose] public section

end
