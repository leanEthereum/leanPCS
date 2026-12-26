-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Chain.Ood

/-!
# Counting the out-of-domain events

`PcsUse.Ood`'s counts at rate answers: a digest is `2^768` rate answers (`ncard_digest_eq_le`), so a coordinate is
`2^896`. For a message `m`, off the chain's shapes (`ShapesBound S L nmax`):

* `ncard_oodBad_le`: `collBad` at most `|shapes| · 2 C(L, 2) · 2^896` answers, `oodRootBad` at most `|H| · 2^768`;
* `ncard_lateBad_le`: `lateBad` at most `lateCap`: `2L · 2^896` for each commitment a chain message of `H` names of
  which `m` is a coordinate; and `lateCap` is paid by the potential `latePot` (`lateCap_add_latePot_le`,
  `latePot_cons_le`), each new message raising it by at most `|rounds| · nmax · 2L · 2^896`.
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Sound.Chain

open Spec Spec.Field LeanPcs.Protocol LeanPcs Spec.LeanPcs Pi1.Sound.Rate Pi1.Rounds

export PcsUse.Ood (ncard_mono ncard_or_le ncard_exists_mem_le_sum ncard_exists_mem_le)

/-- **The rate answers of one digest**: `2^768`. -/
theorem ncard_digest_eq_le (r : Digest320) : {a : RateAns | a.digest = r}.ncard ≤ 2 ^ 768 := by
  have hinj : Set.InjOn (fun a : RateAns ↦ a.2) {a | a.digest = r} := by
    intro a ha b hb hab
    have h1 : a.1 = b.1 := pcsKit.digest.symm.injective (by
      show RateAns.digest a = RateAns.digest b
      rw [show a.digest = r from ha, show b.digest = r from hb])
    exact Prod.ext h1 hab
  refine (Set.ncard_le_ncard_of_injOn _ (Set.mapsTo_univ _ _) hinj (Set.toFinite _)).trans (le_of_eq ?_)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_kRest320]

variable {St : Type} (S : ChainSpec St) {L nmax : ℕ} (hsb : ShapesBound S L nmax)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
include hsb in
/-- **`oodBad`'s answers of a message.** -/
theorem ncard_oodBad_le (H : RateEvals) (m : Bytes) :
    {a | oodBad S H m a}.ncard ≤ S.shapes.length * (2 * L.choose 2 * 2 ^ 896) + H.length * 2 ^ 768 := by
  have h := PcsUse.Ood.ncard_oodBad_le rateKit ncard_digest_eq_le S.shapes (L := L)
    (fun sh hsh ↦ ⟨(hsb.2 sh hsh).1, (hsb.2 sh hsh).2.1⟩) H m
  rwa [← pow_add] at h

/-! ## `lateBad` -/

/-- **`lateBad`'s count of a message**: `Lw` for each commitment a chain message of `H` names of which the message is
a coordinate. -/
noncomputable def lateCap (Lw : ℕ) (H : RateEvals) (m : Bytes) : ℕ :=
  PcsUse.Ood.lateCap (named S) (List.range S.rounds.length) Lw (H.map Prod.fst) m

/-- `Lw` for each commitment a message of `xs` names and each of its coordinates not in `keys`. -/
noncomputable def potSum (Lw : ℕ) (xs keys : List Bytes) : ℕ :=
  PcsUse.Ood.potSum (named S) (List.range S.rounds.length) Lw xs keys

/-- **The potential**: `Lw` for each commitment a message of `keys` names and each of its coordinates not in `keys`. -/
noncomputable def latePot (Lw : ℕ) (keys : List Bytes) : ℕ := potSum S Lw keys keys

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
include hsb in
/-- **`lateBad`'s answers of a message**, at most `lateCap`. -/
theorem ncard_lateBad_le (H : RateEvals) (m : Bytes) :
    {a | lateBad S H m a}.ncard ≤ lateCap S (2 * L * 2 ^ 896) H m := by
  have h := PcsUse.Ood.ncard_lateBad_le rateKit (named S) (List.range S.rounds.length) (named_shape S hsb)
    ncard_digest_eq_le H m
  rwa [← pow_add] at h

include hsb in
/-- **A fresh message's `lateCap` is paid by the potential**, up to `|rounds| · Lw · nmax`. -/
theorem lateCap_add_latePot_le (Lw : ℕ) (H : RateEvals) {m : Bytes} (hm : m ∉ H.map Prod.fst) :
    lateCap S Lw H m + latePot S Lw (m :: H.map Prod.fst) ≤
      latePot S Lw (H.map Prod.fst) + S.rounds.length * (Lw * nmax) := by
  have h := PcsUse.Ood.lateCap_add_latePot_le (named S) _ (named_shape S hsb) Lw hm
  rwa [List.length_range] at h

include hsb in
/-- **Any message raises the potential by at most `|rounds| · Lw · nmax`.** -/
theorem latePot_cons_le (Lw : ℕ) (m : Bytes) (keys : List Bytes) :
    latePot S Lw (m :: keys) ≤ latePot S Lw keys + S.rounds.length * (Lw * nmax) := by
  have h := PcsUse.Ood.latePot_cons_le (named S) _ (named_shape S hsb) Lw m keys
  rwa [List.length_range] at h

end Pi1.Sound.Chain

end
