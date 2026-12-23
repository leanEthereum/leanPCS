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

set_option linter.unusedSectionVars false

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Membership.Completeness

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Evals BadSet FreshBad answersOf)
open LeanPcs (Digest320)
open LeanVM (PermutationTranscript)
open Membership.Soundness (KRun stateOf chalOf prevOf Born stateBad pend)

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
    · rw [Membership.Soundness.card_filter_false fun d ⟨q, hq, _⟩ ↦ by rw [hp] at hq; cases hq]
      exact Nat.zero_le _
    · have e' : Finset.univ.filter (badS H m) = Finset.univ.filter fun d ↦ SBad (chalOf p.2) (chalOf d) :=
        Finset.filter_congr fun d _ ↦ ⟨fun ⟨q, hq, h⟩ ↦ by rw [hp] at hq; cases hq; exact h,
          fun h ↦ ⟨p, hp, h⟩⟩
      rw [e']
      exact (Membership.Soundness.card_chalOf_mem_le _).trans (Nat.mul_le_mul_right _ (card_sBad_le _))
  have hT : (Finset.univ.filter (badT H m)).card ≤ 1 * 2 ^ 128 := by
    rcases hp : prevOf H (m.take 32) with _ | p
    · rw [Membership.Soundness.card_filter_false fun d ⟨q, hq, _⟩ ↦ by rw [hp] at hq; cases hq]
      exact Nat.zero_le _
    · have e' : Finset.univ.filter (badT H m) = Finset.univ.filter fun d ↦ chalOf d = 1 + chalOf p.2 :=
        Finset.filter_congr fun d _ ↦ ⟨fun ⟨q, hq, h⟩ ↦ by rw [hp] at hq; cases hq; exact h,
          fun h ↦ ⟨p, hp, h⟩⟩
      rw [e']
      have h := Membership.Soundness.card_chalOf_mem_le (fun e ↦ e = 1 + chalOf p.2)
      have h1 : (Finset.univ.filter fun e : E ↦ e = 1 + chalOf p.2).card ≤ 1 :=
        Finset.card_le_one.mpr fun x hx y hy ↦ (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      convert h.trans (Nat.mul_le_mul_right _ (by convert h1))
  have hst := Membership.Soundness.card_stateBad_le H m
  have hk := PcsUse.card_keccakBad_le H m
  rw [Fintype.card_subtype] at hk
  refine (Membership.Soundness.card_filter_or _ _).trans ?_
  refine (add_le_add hA ((Membership.Soundness.card_filter_or _ _).trans (add_le_add hS
    ((Membership.Soundness.card_filter_or _ _).trans (add_le_add hT
      ((Membership.Soundness.card_filter_or _ _).trans (add_le_add hst hk))))))).trans ?_
  nlinarith

/-! ## Births off the bad answers -/

section Born

variable {T : PermutationTranscript} (hf : ¬ FreshBad cBad T)
include hf

theorem not_keccak' : ¬ FreshBad PcsUse.keccakBad T :=
  fun h ↦ hf (Membership.Soundness.freshBad_mono (fun _ _ _ h' ↦ Or.inr (Or.inr (Or.inr (Or.inr h')))) h)

theorem born_of_answer' {m : Bytes} {d : Digest320} (h : answersOf T m = some d) : ∃ k, Born T m d k := by
  obtain ⟨k, hk, h0, h1⟩ := PcsUse.exists_birth_nil (by rw [h]; simp : answersOf T m ≠ none)
  obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp h1
  have := (PcsUse.answersOf_take_end hf hd').symm.trans h
  cases this
  exact ⟨k, hk, h0, hd'⟩

theorem Born.answer' {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) : answersOf T m = some d :=
  PcsUse.answersOf_take_end hf hb.after

theorem Born.mem' {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) {j : ℕ} (hj : k < j) :
    (m, d) ∈ LeanPcs.pcsEvaluations (T.take j) :=
  PcsUse.lookupEval_mem (PcsUse.answersOf_take_le hf hb.after j hj)

/-- **A bad answer at a birth is a bad answer of the transcript.** -/
theorem not_bad_of_born' {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) :
    ¬ cBad (LeanPcs.pcsEvaluations (T.take k)) m d :=
  fun hB ↦ hf ⟨k, hb.lt, m, d, hb.after, Or.inl ⟨hb.before, hB⟩⟩

/-- **A chain message is born after the message whose state it starts with.** -/
theorem born_before' {xp xn : Bytes} {dp dn : Digest320} {kp kn : ℕ}
    (hp : Born T (xp ++ [LeanPcs.keccakTag]) dp kp) (hn : Born T (xn ++ [LeanPcs.keccakTag]) dn kn)
    (hxn : 32 ≤ xn.length) (hs : xn.take 32 = stateOf dp) : kp < kn := by
  by_contra hle
  push Not at hle
  apply not_bad_of_born' hf hp
  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
  have htake : (xn ++ [LeanPcs.keccakTag]).take 32 = stateOf dp := by
    rw [List.take_append_of_le_length hxn, hs]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl ⟨_, Born.mem' hf hn hlt, htake⟩
  · subst heq
    have e := PcsUse.eq_of_born_same hp.lt hn.before (by rw [hn.after]; simp) hp.before (by rw [hp.after]; simp)
    exact Or.inr (e ▸ htake)

/-- **The message a state finds** is the one whose answer it is. -/
theorem prevOf_eq' {xp : Bytes} {dp : Digest320} {kp : ℕ} (hp : Born T (xp ++ [LeanPcs.keccakTag]) dp kp)
    {j : ℕ} (hj : kp < j) :
    prevOf (LeanPcs.pcsEvaluations (T.take j)) (stateOf dp) = some (xp ++ [LeanPcs.keccakTag], dp) := by
  have hmem := Born.mem' hf hp hj
  unfold prevOf
  rcases hq : List.find? (fun p ↦ p.1.getLast? == some LeanPcs.keccakTag && stateOf p.2 == stateOf dp)
    (LeanPcs.pcsEvaluations (T.take j)) with _ | q
  · rw [List.find?_eq_none] at hq
    exact (hq _ hmem (by simp)).elim
  · have hP := List.find?_some hq
    have hqm := List.mem_of_find?_eq_some hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hP
    have hqT : answersOf T q.1 = some q.2 :=
      PcsUse.answersOf_take_end hf (PcsUse.answersOf_of_mem (fun h ↦ hf (Membership.Soundness.freshBad_of_take h)) hqm)
    have h1 : q.1 = xp ++ [LeanPcs.keccakTag] :=
      PcsUse.keccak_inj (not_keccak' hf) (PcsUse.lookupEval_mem hqT) (PcsUse.lookupEval_mem (Born.answer' hf hp))
        hP.1 (by simp [PcsUse.IsKeccakMsg]) (KeccakHash.digestBytes_injective hP.2)
    have h2 : q.2 = dp := by
      have := hqT.symm.trans (h1 ▸ Born.answer' hf hp)
      exact Option.some.inj this
    rw [hq]
    exact congrArg some (Prod.ext h1 h2)

end Born

/-! ## The honest chain's degenerate challenges -/

/-- **A degenerate first challenge in the transcript**: a Keccak-256 run whose challenge is in `alphaBadC`. -/
def HitA (T : PermutationTranscript) : Prop := ∃ x d, KRun T x d ∧ chalOf d ∈ alphaBadC

/-- **The verifier refusing the honest stream in the transcript**: the prover's chain (`d0, dα, ds`) and the
verifier's (`d0', dα', ds', dt', dr'`) on the same label and scalars, the stream's `next_u, next_v` the prover's
`σ_u(s), σ_v(s)`, and the reduction refusing the verifier's challenges. -/
def HitV (T : PermutationTranscript) : Prop :=
  ∃ (lab : Bytes) (ws ts : List E) (x c sum : E) (d0 dα ds d0' dα' ds' dt' dr' : Digest320) (words : List K),
    KRun T lab d0 ∧ KRun T (stateOf d0 ++ pend ws) dα ∧ KRun T (stateOf dα ++ pend ts) ds ∧
    KRun T lab d0' ∧ KRun T (stateOf d0' ++ pend ws) dα' ∧ KRun T (stateOf dα' ++ pend ts) ds' ∧
    KRun T (stateOf ds' ++ pend [x, c, sum, sigmaUE.eval (chalOf ds), sigmaVE.eval (chalOf ds)]) dt' ∧
    KRun T (stateOf dt') dr' ∧ ws.length = 3 ∧ ts.length = 3 ∧
    claimsAt logRows words (chalOf dα') (chalOf ds') (chalOf dt') (chalOf dr') x c sum (sigmaUE.eval (chalOf ds))
      (sigmaVE.eval (chalOf ds)) = none

theorem HitA.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') (hA : HitA T) : HitA T' :=
  let ⟨x, d, hr, hb⟩ := hA
  ⟨x, d, hr.mono h, hb⟩

theorem HitV.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') (hV : HitV T) : HitV T' :=
  let ⟨lab, ws, ts, x, c, sum, d0, dα, ds, d0', dα', ds', dt', dr', words, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11⟩ := hV
  ⟨lab, ws, ts, x, c, sum, d0, dα, ds, d0', dα', ds', dt', dr', words, h1.mono h, h2.mono h, h3.mono h, h4.mono h,
    h5.mono h, h6.mono h, h7.mono h, h8.mono h, h9, h10, h11⟩

/-- **A degenerate challenge of the honest chain is a capacity collision or a fresh bad answer.** -/
theorem hit_bad {T : PermutationTranscript} (h : HitA T ∨ HitV T) : PcsUse.CapBad T ∨ FreshBad cBad T := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hc, hf⟩ := hno
  have ans : ∀ {y : Bytes} {d : Digest320}, KRun T y d → answersOf T (y ++ [LeanPcs.keccakTag]) = some d :=
    fun ⟨t, htr, he⟩ ↦ he ▸ PcsUse.answersOf_of_run hc hf htr
  have hitA : ∀ {y : Bytes} {d : Digest320}, KRun T y d → chalOf d ∈ alphaBadC → False := fun hr hb ↦ by
    obtain ⟨k, b⟩ := born_of_answer' hf (ans hr)
    exact not_bad_of_born' hf b (Or.inl hb)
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
  · obtain ⟨kα, bα⟩ := born_of_answer' hf (ans hα')
    obtain ⟨ks, bs⟩ := born_of_answer' hf (ans hs')
    have o1 : kα < ks := born_before' hf bα bs (l3 _ _ hts) (Membership.Soundness.take_msg _ _)
    have hm : (stateOf dα' ++ pend ts ++ [LeanPcs.keccakTag]).take 32 = stateOf dα' := by
      rw [Membership.Soundness.take_tagged (l3 _ _ hts), Membership.Soundness.take_msg]
    have hp := prevOf_eq' hf bα o1
    rw [← hm] at hp
    exact not_bad_of_born' hf bs (Or.inr (Or.inl ⟨_, hp, hS⟩))
  · obtain ⟨ks, bs⟩ := born_of_answer' hf (ans hs')
    obtain ⟨kt, bt⟩ := born_of_answer' hf (ans ht')
    have l5 : 32 ≤ (stateOf ds' ++ pend [x, c, sum, sigmaUE.eval (chalOf ds'), sigmaVE.eval (chalOf ds')]).length := by
      rw [Membership.Soundness.length_msg]; simp
    have o2 : ks < kt := born_before' hf bs bt l5 (Membership.Soundness.take_msg _ _)
    have hm : (stateOf ds' ++ pend [x, c, sum, sigmaUE.eval (chalOf ds'), sigmaVE.eval (chalOf ds')] ++
        [LeanPcs.keccakTag]).take 32 = stateOf ds' := by
      rw [Membership.Soundness.take_tagged l5, Membership.Soundness.take_msg]
    have hp := prevOf_eq' hf bs o2
    rw [← hm] at hp
    exact not_bad_of_born' hf bt (Or.inr (Or.inr (Or.inl ⟨_, hp, hT⟩)))

end Membership.Completeness

/-- info: 'Membership.Completeness.card_cBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.card_cBad_le

/-- info: 'Membership.Completeness.hit_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.hit_bad

end
