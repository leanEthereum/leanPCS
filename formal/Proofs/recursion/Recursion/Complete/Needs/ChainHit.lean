module

public import Recursion.Complete.Needs.ChainBad
import Pi2.Sound.ChainMain
public import Pi2.Sound.CommitFacts
import PcsUse.Prefix

/-!
# π2's honest chain: its degenerate challenges are bad answers

A transcript that π1's setup commitment's record starts (`Tc`, with its facts `Pi2.Sound.CommitFacts`), and in it

* **`HitA`**: a label's answer `d0`, then the answer `e` to `d0`'s state and a 160-byte segment (the reads, `W`'s
  root), whose challenge is a degenerate `α` of the circuit at π1's setup commitment;
* **`HitT`**: an answer `dα` (`α, γ`'s), then the answer to `dα`'s state and a 40-byte segment (`Q`'s root), whose
  challenge is a degenerate `t` at `dα`'s `α`.

**`hit_bad`**: each is a capacity collision or a fresh bad answer (`rBad`). Born after the setup's record, the message
finds π1's setup commitment among the answers (`CommitFacts`), and for `t` its `α` in the state it starts with; born
inside it, it begins a leaf of π1's setup commitment (a chain message is no other hash's message,
`CommitFacts`), so the state it starts with does (`leafB` at that state's birth).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanPcs.Protocol LeanPcs.Field LeanVM.Parameters LeanVM.Protocol
open PcsUse (Evals BadSet FreshBad answersOf)
open Spec.LeanPcs (Digest320)
open LeanVM (PermutationTranscript)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf stateBad length_stateOf)
open PcsUse.Chain (Born)
open PcsUse.Chain (born_of_answer not_bad_of_born)

variable (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)

/-- **A degenerate `α`**: the label's answer, then the answer to its state and a 160-byte segment, its challenge in
`alphaBad c`. -/
def HitA (T : LeanVM.PermutationTranscript) (c : Circuit) : Prop :=
  ∃ lab d0 seg e, ChainRun T lab d0 ∧ ChainRun T (stateOf d0 ++ seg) e ∧ seg.length = 160 ∧
    chalOf e ∈ Pi2.Complete.alphaBad c

/-- **A degenerate `t`**: `α, γ`'s answer, then the answer to its state and a 40-byte segment, its challenge in
`tBad c α` at its `α`. -/
def HitT (T : LeanVM.PermutationTranscript) (c : Circuit) : Prop :=
  ∃ xα dα seg dt, ChainRun T xα dα ∧ ChainRun T (stateOf dα ++ seg) dt ∧ seg.length = 40 ∧
    chalOf dt ∈ Pi2.Complete.Alg.tBad c (chalOf dα)

theorem HitA.mono {T T' : LeanVM.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : Circuit} (hA : HitA T c) : HitA T'
    c :=
  let ⟨lab, d0, seg, e, h0, h1, hl, hb⟩ := hA
  ⟨lab, d0, seg, e, h0.mono h, h1.mono h, hl, hb⟩

/-- A state-bad answer is bad. -/
theorem rBad_stateBad (H : Evals) (m : Bytes) (e : Digest320) (h : stateBad H m e) : rBad d program H m e :=
  Or.inr (Or.inr (Or.inr h))

/-- The first `40` bytes of a tagged message are its state. -/
theorem take_state_tagged (s seg : Bytes) (hs : s.length = 40) :
    (s ++ seg ++ [LeanPcs.chainTag]).take 40 = s := by
  rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

section Hit

variable {d program} {T Tc : LeanVM.PermutationTranscript} {c1 : Spec.LeanPcs.Commitment}
  (hfacts : Pi2.Sound.CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) c1 Tc)
  (hpre : Tc <+: T) (hc : ¬ PcsUse.CapBad T) (hf : ¬ FreshBad (rBad d program) T)
include hfacts hpre hc hf

/-- **After the setup's record**, the answers give π1's setup commitment. -/
theorem c1At_of_born {k : ℕ} (hk : Tc.length ≤ k) :
    c1At d program (LeanPcs.pcsEvaluations (T.take k)) = some c1 := by
  have hpk : Tc <+: T.take k := by
    rw [List.prefix_iff_eq_take] at hpre ⊢
    rw [List.take_take, Nat.min_eq_left hk]
    exact hpre
  exact hfacts.1 (T.take k) (rBad d program) hpk (PcsUse.not_capBad_take hc k) (PcsUse.not_freshBad_take hf k)

omit hf in
/-- **Born inside the setup's record**, a chain message of at least 40 bytes begins a leaf. -/
theorem leaf_of_born {x : Bytes} {e : Digest320} {k : ℕ} (hb : Born T (x ++ [LeanPcs.chainTag]) e k)
    (hk : k < Tc.length) (hx : 40 ≤ x.length) :
    x.take 40 ∈ Pi2.Sound.leafHeads (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) := by
  have hcTc : ¬ PcsUse.CapBad Tc := Pi2.Sound.capBad_prefix' hpre hc
  have heq : T.take (k + 1) = Tc.take (k + 1) := by
    rw [List.prefix_iff_eq_take] at hpre
    rw [hpre, List.take_take, Nat.min_eq_left (by omega)]
  have hmem : (x ++ [LeanPcs.chainTag], e) ∈ LeanPcs.pcsEvaluations (Tc.take (k + 1)) := by
    rw [← heq]
    exact PcsUse.lookupEval_mem hb.after
  have := hfacts.2 hcTc (k + 1) _ e hmem (by simp) (by simp; omega)
  rwa [List.take_append_of_le_length hx] at this

/-- **A degenerate challenge of the honest chain is a capacity collision or a fresh bad answer.** -/
theorem hit_false (h : HitA T (Security.Recursion.circuitAt d c1) ∨ HitT T (Security.Recursion.circuitAt d c1)) :
    False := by
  have ans : ∀ {y : Bytes} {e : Digest320}, ChainRun T y e → answersOf T (y ++ [LeanPcs.chainTag]) = some e :=
    fun ⟨t, htr, he⟩ ↦ he ▸ PcsUse.answersOf_of_run hc hf htr
  -- A state beginning a leaf is a bad answer at its birth.
  have leafAt : ∀ {y : Bytes} {e : Digest320}, ChainRun T y e →
      stateOf e ∈ Pi2.Sound.leafHeads (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) →
      False := fun hr hl ↦ by
    obtain ⟨k, b⟩ := born_of_answer hf (ans hr)
    exact not_bad_of_born hf b (Or.inr (Or.inr (Or.inl hl)))
  rcases h with ⟨lab, d0, seg, e, h0, h1, hl, hb⟩ | ⟨xα, dα, seg, dt, hα, ht, hl, hb⟩
  · obtain ⟨k, b⟩ := born_of_answer hf (ans h1)
    have hx : 40 ≤ (stateOf d0 ++ seg).length := by rw [List.length_append, length_stateOf]; omega
    rcases Nat.lt_or_ge k Tc.length with hk | hk
    · have := leaf_of_born hfacts hpre hc b hk hx
      rw [List.take_left' (length_stateOf d0)] at this
      exact leafAt h0 this
    · exact not_bad_of_born hf b (Or.inl ⟨c1, c1At_of_born hfacts hpre hc hf hk, hb⟩)
  · obtain ⟨kt, bt⟩ := born_of_answer hf (ans ht)
    have hx : 40 ≤ (stateOf dα ++ seg).length := by rw [List.length_append, length_stateOf]; omega
    rcases Nat.lt_or_ge kt Tc.length with hk | hk
    · have := leaf_of_born hfacts hpre hc bt hk hx
      rw [List.take_left' (length_stateOf dα)] at this
      exact leafAt hα this
    · refine not_bad_of_born hf bt (Or.inr (Or.inl ⟨c1, c1At_of_born hfacts hpre hc hf hk, ?_⟩))
      show chalOf dt ∈ Pi2.Complete.Alg.tBad _ (chalOfState ((stateOf dα ++ seg ++ [LeanPcs.chainTag]).take 40))
      rw [take_state_tagged _ _ (length_stateOf dα)]
      exact hb

end Hit

/-- **A degenerate challenge of the honest chain is a capacity collision or a fresh bad answer.** -/
theorem hit_bad {T Tc : LeanVM.PermutationTranscript} {c1 : Spec.LeanPcs.Commitment}
    (hfacts : Pi2.Sound.CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) c1 Tc)
    (hpre : Tc <+: T)
    (h : HitA T (Security.Recursion.circuitAt d c1) ∨ HitT T (Security.Recursion.circuitAt d c1)) :
    PcsUse.CapBad T ∨ FreshBad (rBad d program) T := by
  by_contra hno
  rw [not_or] at hno
  exact hit_false hfacts hpre hno.1 hno.2 h

end Recursion.Complete

end
