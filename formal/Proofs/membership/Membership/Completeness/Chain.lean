-- New here, after Membership.Soundness.{ChainBad,ChainWords,ChainBound}: the honest chain's degenerate challenges as
-- fresh answers of the transcript.
module

public import Membership.Completeness.BadS
public import Membership.Soundness.ChainBound

/-!
# The honest chain's degenerate challenges are fresh bad answers

`PcsUse.fresh_le` bounds the chance that a message gets its first answer in a bad set. **`cBad`**: an answer `d` to a
message `m` is bad, given the evaluations `H` before it, when

* `badA`: its challenge is a degenerate `α` (`alphaBadC`);
* `badS`: the message's first 32 bytes are the state of an earlier Keccak-256 answer (`prevOf`) whose challenge `α`
  makes `d`'s challenge a degenerate `s` (`SBad`);
* `badT`: the same, `d`'s challenge `1 + s` for the earlier answer's challenge `s`;
* `stateBad`, `PcsUse.keccakBad`: a state used before it was drawn, a Keccak-256 collision.

**`card_cBad_le`**: at most `2^154 + (2 |H| + 1) · 2^64` answers. **`hit_bad`**: a degenerate challenge of the honest
chain in the transcript (`HitA`: `α`; `HitV`: the verifier's challenges refused on the prover's stream) is a capacity
collision or a fresh bad answer of the transcript.
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Membership.Completeness

open Spec Spec.Membership Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Field
open PcsUse (Evals BadSet FreshBad answersOf)
open Spec.LeanPcs (Digest320)
open LeanPcs (PermutationTranscript)
open Membership.Soundness (pend)
open PcsUse.Chain (KRun stateOf chalOf prevOf Born stateBad born_of_answer born_before prevOf_eq not_bad_of_born)

/-! ## The bad answers -/

/-- A degenerate `α`. -/
def badA : BadSet := fun _ _ d ↦ chalOf d ∈ alphaBadC

/-- A degenerate `s` for the `α` of the answer whose state the message starts with. -/
def badS : BadSet := fun H m d ↦ ∃ p, prevOf H (m.take 32) = some p ∧ SBad (chalOf p.2) (chalOf d)

/-- `t = 1 + s` for the `s` of the answer whose state the message starts with. -/
def badT : BadSet := fun H m d ↦ ∃ p, prevOf H (m.take 32) = some p ∧ chalOf d = 1 + chalOf p.2

/-- **The honest chain's bad answers.** -/
def cBad : BadSet := fun H m d ↦
  badA H m d ∨ badS H m d ∨ badT H m d ∨ stateBad H m d ∨ PcsUse.keccakBad H m d

open Classical in
/-- **At most `2^154 + (2 |H| + 1) · 2^64` bad answers.** -/
theorem card_cBad_le (H : Evals) (m : Bytes) :
    Fintype.card {d // cBad H m d} ≤ 2 ^ 154 + (2 * H.length + 1) * 2 ^ 64 := by
  have e : Finset.univ.filter (cBad H m) = Finset.univ.filter fun d ↦
      badA H m d ∨ badS H m d ∨ badT H m d ∨ stateBad H m d ∨ PcsUse.keccakBad H m d :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  have hA : (Finset.univ.filter (badA H m)).card ≤ (2 ^ 24 + 6) * 2 ^ 128 := by
    have h := Membership.Soundness.card_chalOf_mem_le (fun e ↦ e ∈ alphaBadC)
    have h2 : (Finset.univ.filter fun e : E ↦ e ∈ alphaBadC).card ≤ 2 ^ 24 + 6 :=
      (Finset.card_le_card fun e he ↦ (Finset.mem_filter.mp he).2).trans card_alphaBadC_le
    convert h.trans (Nat.mul_le_mul_right _ (by convert h2)) using 3
    exact Iff.rfl
  have hS : (Finset.univ.filter (badS H m)).card ≤ (5 * 2 ^ 23 + 12) * 2 ^ 128 := by
    rcases hp : prevOf H (m.take 32) with _ | p
    · rw [PcsUse.Chain.card_filter_false fun d ⟨q, hq, _⟩ ↦ by rw [hp] at hq; cases hq]
      exact Nat.zero_le _
    · have e' : Finset.univ.filter (badS H m) = Finset.univ.filter fun d ↦ SBad (chalOf p.2) (chalOf d) :=
        Finset.filter_congr fun d _ ↦ ⟨fun ⟨q, hq, h⟩ ↦ by rw [hp] at hq; cases hq; exact h,
          fun h ↦ ⟨p, hp, h⟩⟩
      rw [e']
      exact (Membership.Soundness.card_chalOf_mem_le _).trans (Nat.mul_le_mul_right _ (card_sBad_le _))
  have hT : (Finset.univ.filter (badT H m)).card ≤ 1 * 2 ^ 128 := by
    rcases hp : prevOf H (m.take 32) with _ | p
    · rw [PcsUse.Chain.card_filter_false fun d ⟨q, hq, _⟩ ↦ by rw [hp] at hq; cases hq]
      exact Nat.zero_le _
    · have e' : Finset.univ.filter (badT H m) = Finset.univ.filter fun d ↦ chalOf d = 1 + chalOf p.2 :=
        Finset.filter_congr fun d _ ↦ ⟨fun ⟨q, hq, h⟩ ↦ by rw [hp] at hq; cases hq; exact h,
          fun h ↦ ⟨p, hp, h⟩⟩
      rw [e']
      have h := Membership.Soundness.card_chalOf_mem_le (fun e ↦ e = 1 + chalOf p.2)
      have h1 : (Finset.univ.filter fun e : E ↦ e = 1 + chalOf p.2).card ≤ 1 :=
        Finset.card_le_one.mpr fun x hx y hy ↦ (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      convert h.trans (Nat.mul_le_mul_right _ (by convert h1))
  have hst := PcsUse.Chain.card_stateBad_le H m
  have hk := PcsUse.card_keccakBad_le H m
  rw [Fintype.card_subtype] at hk
  refine (PcsUse.Chain.card_filter_or _ _).trans ?_
  refine (add_le_add hA ((PcsUse.Chain.card_filter_or _ _).trans (add_le_add hS
    ((PcsUse.Chain.card_filter_or _ _).trans (add_le_add hT
      ((PcsUse.Chain.card_filter_or _ _).trans (add_le_add hst hk))))))).trans ?_
  nlinarith

/-! ## Births off the bad answers -/

/-- `cBad` holds `stateBad`. -/
theorem cBad_of_state : ∀ H m d, stateBad H m d → cBad H m d :=
  fun _ _ _ h ↦ Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- `cBad` holds `keccakBad`. -/
theorem cBad_of_keccak : ∀ H m d, PcsUse.keccakBad H m d → cBad H m d :=
  fun _ _ _ h ↦ Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ## The honest chain's degenerate challenges -/

/-- **A degenerate first challenge in the transcript**: a Keccak-256 run whose challenge is in `alphaBadC`. -/
def HitA (T : LeanPcs.PermutationTranscript) : Prop := ∃ x d, KRun T x d ∧ chalOf d ∈ alphaBadC

/-- **The verifier refusing the honest stream in the transcript**: the prover's chain (`d0, dα, ds`) and the
verifier's (`d0', dα', ds', dt', dr'`) on the same label and scalars, the stream's `next_u, next_v` the prover's
`σ_u(s), σ_v(s)`, and the reduction refusing the verifier's challenges. -/
def HitV (T : LeanPcs.PermutationTranscript) : Prop :=
  ∃ (lab : Bytes) (ws ts : List E) (x c sum : E) (d0 dα ds d0' dα' ds' dt' dr' : Digest320) (words : List K),
    KRun T lab d0 ∧ KRun T (stateOf d0 ++ pend ws) dα ∧ KRun T (stateOf dα ++ pend ts) ds ∧
    KRun T lab d0' ∧ KRun T (stateOf d0' ++ pend ws) dα' ∧ KRun T (stateOf dα' ++ pend ts) ds' ∧
    KRun T (stateOf ds' ++ pend [x, c, sum, sigmaUE.eval (chalOf ds), sigmaVE.eval (chalOf ds)]) dt' ∧
    KRun T (stateOf dt') dr' ∧ ws.length = 3 ∧ ts.length = 3 ∧
    claimsAt logRows words (chalOf dα') (chalOf ds') (chalOf dt') (chalOf dr') x c sum (sigmaUE.eval (chalOf ds))
      (sigmaVE.eval (chalOf ds)) = none

theorem HitA.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') (hA : HitA T) : HitA T' :=
  let ⟨x, d, hr, hb⟩ := hA
  ⟨x, d, hr.mono h, hb⟩

theorem HitV.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') (hV : HitV T) : HitV T' :=
  let ⟨lab, ws, ts, x, c, sum, d0, dα, ds, d0', dα', ds', dt', dr', words, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11⟩ := hV
  ⟨lab, ws, ts, x, c, sum, d0, dα, ds, d0', dα', ds', dt', dr', words, h1.mono h, h2.mono h, h3.mono h, h4.mono h,
    h5.mono h, h6.mono h, h7.mono h, h8.mono h, h9, h10, h11⟩

/-- **A degenerate challenge of the honest chain is a capacity collision or a fresh bad answer.** -/
theorem hit_bad {T : LeanPcs.PermutationTranscript} (h : HitA T ∨ HitV T) : PcsUse.CapBad T ∨ FreshBad cBad T := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hc, hf⟩ := hno
  have ans : ∀ {y : Bytes} {d : Digest320}, KRun T y d → answersOf T (y ++ [LeanPcs.keccakTag]) = some d :=
    fun ⟨t, htr, he⟩ ↦ he ▸ PcsUse.answersOf_of_run hc hf htr
  have hitA : ∀ {y : Bytes} {d : Digest320}, KRun T y d → chalOf d ∈ alphaBadC → False := fun hr hb ↦ by
    obtain ⟨k, b⟩ := born_of_answer hf (ans hr)
    exact not_bad_of_born hf b (Or.inl hb)
  rcases h with ⟨x, d, hr, hb⟩ | ⟨lab, ws, ts, x, c, sum, d0, dα, ds, d0', dα', ds', dt', dr', words, h0, hα, hs, h0',
    hα', hs', ht', hr', hws, hts, hcl⟩
  · exact hitA hr hb
  have e0 : d0' = d0 := Option.some.inj ((ans h0').symm.trans (ans h0))
  subst e0
  have eα : dα' = dα := Option.some.inj ((ans hα').symm.trans (ans hα))
  subst eα
  have es : ds' = ds := Option.some.inj ((ans hs').symm.trans (ans hs))
  subst es
  have l3 : ∀ (d : Digest320) (xs : List E), xs.length = 3 → 32 ≤ (stateOf d ++ pend xs).length :=
    fun d xs h ↦ by rw [Membership.Soundness.length_msg, h]; omega
  rcases claimsAt_none words hcl with hb | hS | hT
  · exact hitA hα' hb
  · obtain ⟨kα, bα⟩ := born_of_answer hf (ans hα')
    obtain ⟨ks, bs⟩ := born_of_answer hf (ans hs')
    have o1 : kα < ks := born_before hf cBad_of_state bα bs (l3 _ _ hts) (Membership.Soundness.take_msg _ _)
    have hm : (stateOf dα' ++ pend ts ++ [LeanPcs.keccakTag]).take 32 = stateOf dα' := by
      rw [Membership.Soundness.take_tagged (l3 _ _ hts), Membership.Soundness.take_msg]
    have hp := prevOf_eq hf cBad_of_keccak bα o1
    rw [← hm] at hp
    exact not_bad_of_born hf bs (Or.inr (Or.inl ⟨_, hp, hS⟩))
  · obtain ⟨ks, bs⟩ := born_of_answer hf (ans hs')
    obtain ⟨kt, bt⟩ := born_of_answer hf (ans ht')
    have l5 : 32 ≤ (stateOf ds' ++ pend [x, c, sum, sigmaUE.eval (chalOf ds'), sigmaVE.eval (chalOf ds')]).length := by
      rw [Membership.Soundness.length_msg]; simp
    have o2 : ks < kt := born_before hf cBad_of_state bs bt l5 (Membership.Soundness.take_msg _ _)
    have hm : (stateOf ds' ++ pend [x, c, sum, sigmaUE.eval (chalOf ds'), sigmaVE.eval (chalOf ds')] ++
        [LeanPcs.keccakTag]).take 32 = stateOf ds' := by
      rw [Membership.Soundness.take_tagged l5, Membership.Soundness.take_msg]
    have hp := prevOf_eq hf cBad_of_keccak bs o2
    rw [← hm] at hp
    exact not_bad_of_born hf bt (Or.inr (Or.inr (Or.inl ⟨_, hp, hT⟩)))

end Membership.Completeness

end
