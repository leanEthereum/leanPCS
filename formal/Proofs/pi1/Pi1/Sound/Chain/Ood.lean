-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Chain.Core

/-!
# The out-of-domain answer along the transcript

π1's instance of `PcsUse.Ood` (`PcsUse/OodChain.lean`), on rate answers (`rateKit`): a commitment a chain message
names at round `k` (`named`) carries an out-of-domain answer; the words leanPCS's extractor reads under it are the
chain's choices (`survOf`) off three events of the chain's shapes: `collBad` and `oodRootBad` (`oodBad`), and
`lateBad`, a candidate made to fit the answer of a commitment a chain message already names.
-/

@[expose] public section

namespace Pi1.Sound.Chain

open Spec Spec.Field LeanPcs.Protocol LeanPcs Spec.LeanPcs Pi1.Sound.Rate Pi1.Rounds

variable {St : Type} (S : ChainSpec St)

/-- **The commitment a chain message `x` names at round `k`**, if any. -/
noncomputable def named (x : Bytes) (k : ℕ) : Option (Spec.LeanPcs.Shape × Spec.LeanPcs.Commitment) :=
  if x.getLast? = some shakeTag then S.commit k (x.dropLast.drop Spec.Pi1.stateBytes) else none

/-- **The out-of-domain events of a uniform count**: two candidates made to agree, a root found late. -/
abbrev oodBad : RateBadSet := PcsUse.Ood.oodBad rateKit S.shapes

/-- **A candidate made to fit late**: a coordinate of a commitment an earlier chain message names gets its first
answer, and it makes a candidate of a reading of the word under the root fit the commitment's answer. -/
abbrev lateBad : RateBadSet := PcsUse.Ood.lateBad rateKit (named S) (List.range S.rounds.length)

/-- **The chain's shapes**: every round's commitment at one of them; each valid, of at most `L` candidates and `nmax`
variables. -/
def ShapesBound (L nmax : ℕ) : Prop :=
  (∀ k < S.rounds.length, ∀ chunk sh cm, S.commit k chunk = some (sh, cm) → sh ∈ S.shapes) ∧
    ∀ sh ∈ S.shapes, sh.Valid ∧ listMax0 sh ≤ L ∧ sh.n ≤ nmax

/-- A named commitment's shape is one of the chain's. -/
theorem named_shape {L nmax : ℕ} (hsb : ShapesBound S L nmax) (x : Bytes) (k : ℕ) (sh : Spec.LeanPcs.Shape)
    (cm : Spec.LeanPcs.Commitment) (hk : k ∈ List.range S.rounds.length) (h : named S x k = some (sh, cm)) :
    sh.Valid ∧ listMax0 sh ≤ L ∧ sh.n ≤ nmax := by
  unfold named at h
  split_ifs at h
  exact hsb.2 sh (hsb.1 k (List.mem_range.mp hk) _ sh cm h)

/-- A rate birth is a birth of its digest. -/
theorem Born.digest {T : LeanPcs.PermutationTranscript} {m : Bytes} {a : RateAns} {k : ℕ} (hb : Born T m a k) :
    PcsUse.Chain.Born T m a.digest k :=
  ⟨hb.lt, (rate_none_iff _ _).mp hb.before, by rw [answersOf_eq_map, hb.after]; rfl⟩

end Pi1.Sound.Chain

end
