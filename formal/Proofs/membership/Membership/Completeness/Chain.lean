-- New here, after Membership.Soundness.{ChainBad,ChainWords,ChainBound}: the honest chain's degenerate challenges as
-- fresh answers of the transcript.
module

public import Membership.Completeness.BadS
public import Membership.Soundness.Runs
public import PcsUse.ShakeChain

/-!
# The honest chain's degenerate challenges are fresh bad answers

The chain's every hash is one SHAKE256-320 evaluation of the transcript (`PcsUse.ShakeChain.SRun`), its 40-byte digest
the state and its last 24 bytes the challenge. `PcsUse.fresh_le` bounds the chance that a message gets its first
answer in a bad set. **`cBad`**: an answer `d` to a message `m` is bad, given the evaluations `H` before it, when

* `badA`: its challenge is a degenerate `α` (`alphaBadC`);
* `badS`: the message's first 40 bytes are the state of an earlier SHAKE256-320 answer (`prevOf`) whose challenge `α`
  makes `d`'s challenge a degenerate `s` (`SBad`);
* `badT`: the same, `d`'s challenge `1 + s` for the earlier answer's challenge `s`;
* `stateBad`: a state used before it was drawn, or an answer repeated.

**`card_cBad_le`**: at most `2^154 + 2 |H| + 1` answers. **`hit_bad`**: a degenerate challenge of the honest chain in
the transcript (`HitA`: `α`; `HitV`: the verifier's challenges refused on the prover's stream) is a capacity collision
or a fresh bad answer of the transcript.
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Membership.Completeness

open Spec Spec.Membership Spec.Field LeanPcs.Protocol LeanPcs.Field
open PcsUse (Evals BadSet FreshBad answersOf)
open Spec.LeanPcs (Digest320)
open LeanPcs (PermutationTranscript)
open Membership.Soundness (pend length_pend)
open PcsUse.ShakeChain (SRun stateOf chalOf prevOf stateBad born_before prevOf_eq length_stateOf)
open PcsUse.Chain (born_of_answer not_bad_of_born)

/-! ## The chain's messages -/

/-- A chain message is `40 + 32 · |xs|` bytes long. -/
theorem length_msg (d : Digest320) (xs : List E) : (stateOf d ++ pend xs).length = 40 + 32 * xs.length := by
  rw [List.length_append, length_stateOf, length_pend]

/-- The first `40` bytes of a chain message are the state. -/
theorem take_msg (d : Digest320) (xs : List E) : (stateOf d ++ pend xs).take 40 = stateOf d :=
  List.take_left' (length_stateOf d)

/-- A chain message, tagged, starts with its state. -/
theorem take_msg_tagged (d : Digest320) (xs : List E) :
    (stateOf d ++ pend xs ++ [LeanPcs.shakeTag]).take 40 = stateOf d := by
  rw [List.take_append_of_le_length (by rw [length_msg]; omega), take_msg]

/-! ## The bad answers -/

open Classical in
/-- **The answers of challenges in a set**: `2^128` a challenge. -/
theorem card_chalOf_mem_le (S : E → Prop) :
    (Finset.univ.filter fun d : Digest320 ↦ S (chalOf d)).card ≤ (Finset.univ.filter S).card * 2 ^ 128 := by
  calc _ ≤ ((Finset.univ.filter S).biUnion fun e ↦ Finset.univ.filter fun d : Digest320 ↦ chalOf d = e).card :=
        Finset.card_le_card fun d hd ↦ Finset.mem_biUnion.mpr ⟨chalOf d,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    _ ≤ ∑ e ∈ Finset.univ.filter S, (Finset.univ.filter fun d : Digest320 ↦ chalOf d = e).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ Finset.univ.filter S, 2 ^ 128 := Finset.sum_le_sum fun e _ ↦ PcsUse.ShakeChain.card_chalOf_eq_le e
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- A degenerate `α`. -/
def badA : BadSet := fun _ _ d ↦ chalOf d ∈ alphaBadC

/-- A degenerate `s` for the `α` of the answer whose state the message starts with. -/
def badS : BadSet := fun H m d ↦ ∃ p, prevOf H (m.take 40) = some p ∧ SBad (chalOf p.2) (chalOf d)

/-- `t = 1 + s` for the `s` of the answer whose state the message starts with. -/
def badT : BadSet := fun H m d ↦ ∃ p, prevOf H (m.take 40) = some p ∧ chalOf d = 1 + chalOf p.2

/-- **The honest chain's bad answers.** -/
def cBad : BadSet := fun H m d ↦ badA H m d ∨ badS H m d ∨ badT H m d ∨ stateBad H m d

open Classical in
/-- **At most `2^154 + 2 |H| + 1` bad answers**: `(2^24 + 6) + (5 · 2^23 + 12) + 1` challenges, `2^128` answers
each, and `stateBad`'s. -/
theorem card_cBad_le (H : Evals) (m : Bytes) :
    Fintype.card {d // cBad H m d} ≤ 2 ^ 154 + (2 * H.length + 1) := by
  have e : Finset.univ.filter (cBad H m) = Finset.univ.filter fun d ↦
      badA H m d ∨ badS H m d ∨ badT H m d ∨ stateBad H m d :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  have hA : (Finset.univ.filter (badA H m)).card ≤ (2 ^ 24 + 6) * 2 ^ 128 := by
    have h := card_chalOf_mem_le (fun e ↦ e ∈ alphaBadC)
    have h2 : (Finset.univ.filter fun e : E ↦ e ∈ alphaBadC).card ≤ 2 ^ 24 + 6 :=
      (Finset.card_le_card fun e he ↦ (Finset.mem_filter.mp he).2).trans card_alphaBadC_le
    convert h.trans (Nat.mul_le_mul_right _ (by convert h2)) using 3
    exact Iff.rfl
  have hS : (Finset.univ.filter (badS H m)).card ≤ (5 * 2 ^ 23 + 12) * 2 ^ 128 := by
    rcases hp : prevOf H (m.take 40) with _ | p
    · rw [PcsUse.Chain.card_filter_false fun d ⟨q, hq, _⟩ ↦ by rw [hp] at hq; cases hq]
      exact Nat.zero_le _
    · have e' : Finset.univ.filter (badS H m) = Finset.univ.filter fun d ↦ SBad (chalOf p.2) (chalOf d) :=
        Finset.filter_congr fun d _ ↦ ⟨fun ⟨q, hq, h⟩ ↦ by rw [hp] at hq; cases hq; exact h,
          fun h ↦ ⟨p, hp, h⟩⟩
      rw [e']
      exact (card_chalOf_mem_le _).trans (Nat.mul_le_mul_right _ (card_sBad_le _))
  have hT : (Finset.univ.filter (badT H m)).card ≤ 1 * 2 ^ 128 := by
    rcases hp : prevOf H (m.take 40) with _ | p
    · rw [PcsUse.Chain.card_filter_false fun d ⟨q, hq, _⟩ ↦ by rw [hp] at hq; cases hq]
      exact Nat.zero_le _
    · have e' : Finset.univ.filter (badT H m) = Finset.univ.filter fun d ↦ chalOf d = 1 + chalOf p.2 :=
        Finset.filter_congr fun d _ ↦ ⟨fun ⟨q, hq, h⟩ ↦ by rw [hp] at hq; cases hq; exact h,
          fun h ↦ ⟨p, hp, h⟩⟩
      rw [e']
      have h := card_chalOf_mem_le (fun e ↦ e = 1 + chalOf p.2)
      have h1 : (Finset.univ.filter fun e : E ↦ e = 1 + chalOf p.2).card ≤ 1 :=
        Finset.card_le_one.mpr fun x hx y hy ↦ (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      convert h.trans (Nat.mul_le_mul_right _ (by convert h1))
  have hst := PcsUse.ShakeChain.card_stateBad_le H m
  refine (PcsUse.Chain.card_filter_or _ _).trans ?_
  refine (add_le_add hA ((PcsUse.Chain.card_filter_or _ _).trans (add_le_add hS
    ((PcsUse.Chain.card_filter_or _ _).trans (add_le_add hT hst))))).trans ?_
  nlinarith

/-- `cBad` holds `stateBad`. -/
theorem cBad_of_state : ∀ H m d, stateBad H m d → cBad H m d :=
  fun _ _ _ h ↦ Or.inr (Or.inr (Or.inr h))

/-! ## The honest chain's degenerate challenges -/

/-- **A degenerate first challenge in the transcript**: a SHAKE256-320 run whose challenge is in `alphaBadC`. -/
def HitA (T : LeanPcs.PermutationTranscript) : Prop := ∃ x d, SRun T x d ∧ chalOf d ∈ alphaBadC

/-- **The verifier refusing the honest stream in the transcript**: the prover's chain (`d0, dα, ds`) and the
verifier's (`d0', dα', ds', dt', dr'`) on the same label and scalars, the stream's `next_u, next_v` the prover's
`σ_u(s), σ_v(s)`, and the reduction refusing the verifier's challenges. -/
def HitV (T : LeanPcs.PermutationTranscript) : Prop :=
  ∃ (lab : Bytes) (ws ts : List E) (x c sum : E) (d0 dα ds d0' dα' ds' dt' dr' : Digest320) (words : List K),
    SRun T lab d0 ∧ SRun T (stateOf d0 ++ pend ws) dα ∧ SRun T (stateOf dα ++ pend ts) ds ∧
    SRun T lab d0' ∧ SRun T (stateOf d0' ++ pend ws) dα' ∧ SRun T (stateOf dα' ++ pend ts) ds' ∧
    SRun T (stateOf ds' ++ pend [x, c, sum, sigmaUE.eval (chalOf ds), sigmaVE.eval (chalOf ds)]) dt' ∧
    SRun T (stateOf dt') dr' ∧ ws.length = 3 ∧ ts.length = 3 ∧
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
  have ans : ∀ {y : Bytes} {d : Digest320}, SRun T y d → answersOf T (y ++ [LeanPcs.shakeTag]) = some d :=
    fun ⟨t, htr, he⟩ ↦ he ▸ PcsUse.answersOf_of_run hc hf htr
  have hitA : ∀ {y : Bytes} {d : Digest320}, SRun T y d → chalOf d ∈ alphaBadC → False := fun hr hb ↦ by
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
  have l3 : ∀ (d : Digest320) (xs : List E), xs.length = 3 → 40 ≤ (stateOf d ++ pend xs).length :=
    fun d xs h ↦ by rw [length_msg, h]; omega
  rcases claimsAt_none words hcl with hb | hS | hT
  · exact hitA hα' hb
  · obtain ⟨kα, bα⟩ := born_of_answer hf (ans hα')
    obtain ⟨ks, bs⟩ := born_of_answer hf (ans hs')
    have o1 : kα < ks := born_before hf cBad_of_state bα bs (l3 _ _ hts) (take_msg _ _)
    have hp := prevOf_eq hf cBad_of_state bα o1
    rw [← take_msg_tagged dα' ts] at hp
    exact not_bad_of_born hf bs (Or.inr (Or.inl ⟨_, hp, hS⟩))
  · obtain ⟨ks, bs⟩ := born_of_answer hf (ans hs')
    obtain ⟨kt, bt⟩ := born_of_answer hf (ans ht')
    have l5 : 40 ≤ (stateOf ds' ++ pend [x, c, sum, sigmaUE.eval (chalOf ds'), sigmaVE.eval (chalOf ds')]).length := by
      rw [length_msg]; simp
    have o2 : ks < kt := born_before hf cBad_of_state bs bt l5 (take_msg _ _)
    have hp := prevOf_eq hf cBad_of_state bs o2
    rw [← take_msg_tagged ds' [x, c, sum, sigmaUE.eval (chalOf ds'), sigmaVE.eval (chalOf ds')]] at hp
    exact not_bad_of_born hf bt (Or.inr (Or.inr (Or.inl ⟨_, hp, hT⟩)))

end Membership.Completeness

end
