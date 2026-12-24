module

public import Recursion.Complete.Needs.ChainBad

/-!
# π2's honest chain: its degenerate challenges are bad answers

A transcript that π1's setup commitment's record starts (`Tc`, with its facts `Pi2.Sound.CommitFacts`), and in it

* **`HitA`**: a label's answer `d0`, then the answer `e` to `d0`'s state and a 184-byte segment (the reads, `W`'s
  root and answer), whose challenge is a degenerate `α` of the circuit at π1's setup commitment;
* **`HitT`**: the answer `dγ` to a state alone (`γ`'s message), then the answer to `dγ`'s state and a 64-byte segment
  (`Q`'s root and answer), whose challenge is a degenerate `t` at the first state's `α`.

**`hit_bad`**: each is a capacity collision or a fresh bad answer (`rBad`). Born after the setup's record, the message
finds π1's setup commitment among the answers (`CommitFacts`), and for `t` the `γ`-message whose state it starts with
(`prevOf_eq`); born inside it, it begins a leaf of π1's setup commitment (it is no out-of-domain input), so the state it
starts with does (`leafB` at that state's birth).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Evals BadSet FreshBad answersOf)
open LeanPcs (Digest320)
open LeanVM (PermutationTranscript)
open Membership.Soundness (KRun stateOf chalOf prevOf Born stateBad length_stateOf)

variable (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)

/-- **A degenerate `α`**: the label's answer, then the answer to its state and a 184-byte segment, its challenge in
`alphaBad c`. -/
def HitA (T : PermutationTranscript) (c : Circuit) : Prop :=
  ∃ lab d0 seg e, KRun T lab d0 ∧ KRun T (stateOf d0 ++ seg) e ∧ seg.length = 184 ∧
    chalOf e ∈ Pi2.Complete.alphaBad c

/-- **A degenerate `t`**: `γ`'s answer to a state alone, then the answer to `γ`'s state and a 64-byte segment, its
challenge in `tBad c α` at the first state's `α`. -/
def HitT (T : PermutationTranscript) (c : Circuit) : Prop :=
  ∃ dα dγ seg dt, KRun T (stateOf dα) dγ ∧ KRun T (stateOf dγ ++ seg) dt ∧ seg.length = 64 ∧
    chalOf dt ∈ Pi2.Complete.Alg.tBad c (chalOf dα)

theorem HitA.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : Circuit} (hA : HitA T c) : HitA T' c :=
  let ⟨lab, d0, seg, e, h0, h1, hl, hb⟩ := hA
  ⟨lab, d0, seg, e, h0.mono h, h1.mono h, hl, hb⟩

theorem HitT.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : Circuit} (hT : HitT T c) : HitT T' c :=
  let ⟨dα, dγ, seg, dt, h0, h1, hl, hb⟩ := hT
  ⟨dα, dγ, seg, dt, h0.mono h, h1.mono h, hl, hb⟩

theorem rBad_stateBad (H : Evals) (m : Bytes) (e : Digest320) (h : stateBad H m e) : rBad d program H m e :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem rBad_keccakBad (H : Evals) (m : Bytes) (e : Digest320) (h : PcsUse.keccakBad H m e) : rBad d program H m e :=
  Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem take_state_tagged (s seg : Bytes) (hs : s.length = 32) :
    (s ++ seg ++ [LeanPcs.keccakTag]).take 32 = s := by
  rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

section Hit

variable {d program} {T Tc : PermutationTranscript} {c1 : LeanPcs.Commitment}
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

/-- **Born inside the setup's record**, a message of more than 55 bytes begins a leaf. -/
theorem leaf_of_born {x : Bytes} {e : Digest320} {k : ℕ} (hb : Born T (x ++ [LeanPcs.keccakTag]) e k)
    (hk : k < Tc.length) (hx : 32 ≤ x.length) (h55 : x.length ≠ 54) :
    x.take 32 ∈ Pi2.Sound.leafHeads (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) := by
  have hcTc : ¬ PcsUse.CapBad Tc := Pi2.Sound.capBad_prefix' hpre hc
  have heq : T.take (k + 1) = Tc.take (k + 1) := by
    rw [List.prefix_iff_eq_take] at hpre
    rw [hpre, List.take_take, Nat.min_eq_left (by omega)]
  have hmem : (x ++ [LeanPcs.keccakTag], e) ∈ LeanPcs.pcsEvaluations (Tc.take (k + 1)) := by
    rw [← heq]
    exact PcsUse.lookupEval_mem hb.after
  rcases hfacts.2 hcTc (k + 1) _ e hmem (by simp) with h | h
  · simp at h; omega
  · have := h (by simp; omega)
    rwa [List.take_append_of_le_length hx] at this

/-- **A degenerate challenge of the honest chain is a capacity collision or a fresh bad answer.** -/
theorem hit_false (h : HitA T (Security.Recursion.circuitAt d c1) ∨ HitT T (Security.Recursion.circuitAt d c1)) :
    False := by
  have hS := rBad_stateBad d program
  have hK := rBad_keccakBad d program
  have ans : ∀ {y : Bytes} {e : Digest320}, KRun T y e → answersOf T (y ++ [LeanPcs.keccakTag]) = some e :=
    fun ⟨t, htr, he⟩ ↦ he ▸ PcsUse.answersOf_of_run hc hf htr
  -- A state beginning a leaf is a bad answer at its birth.
  have leafAt : ∀ {y : Bytes} {e : Digest320}, KRun T y e →
      stateOf e ∈ Pi2.Sound.leafHeads (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) →
      False := fun hr hl ↦ by
    obtain ⟨k, b⟩ := born_of_answer hf (ans hr)
    exact not_bad_of_born hf b (Or.inr (Or.inr (Or.inl hl)))
  rcases h with ⟨lab, d0, seg, e, h0, h1, hl, hb⟩ | ⟨dα, dγ, seg, dt, hγ, ht, hl, hb⟩
  · obtain ⟨k, b⟩ := born_of_answer hf (ans h1)
    have hx : 32 ≤ (stateOf d0 ++ seg).length := by rw [List.length_append, length_stateOf]; omega
    rcases Nat.lt_or_ge k Tc.length with hk | hk
    · have := leaf_of_born hfacts hpre hc hf b hk hx (by rw [List.length_append, length_stateOf, hl]; omega)
      rw [List.take_left' (length_stateOf d0)] at this
      exact leafAt h0 this
    · exact not_bad_of_born hf b (Or.inl ⟨c1, c1At_of_born hfacts hpre hc hf hk, hb⟩)
  · obtain ⟨kγ, bγ⟩ := born_of_answer hf (ans hγ)
    obtain ⟨kt, bt⟩ := born_of_answer hf (ans ht)
    have hx : 32 ≤ (stateOf dγ ++ seg).length := by rw [List.length_append, length_stateOf]; omega
    rcases Nat.lt_or_ge kt Tc.length with hk | hk
    · have := leaf_of_born hfacts hpre hc hf bt hk hx (by rw [List.length_append, length_stateOf, hl]; omega)
      rw [List.take_left' (length_stateOf dγ)] at this
      exact leafAt hγ this
    · have hγ' : Born T (stateOf dα ++ [LeanPcs.keccakTag]) dγ kγ := bγ
      have o : kγ < kt := born_before hS hf hγ' bt hx (List.take_left' (length_stateOf dγ))
      have hp := prevOf_eq hK hf hγ' o
      have hm : (stateOf dγ ++ seg ++ [LeanPcs.keccakTag]).take 32 = stateOf dγ :=
        take_state_tagged _ _ (length_stateOf dγ)
      rw [← hm] at hp
      refine not_bad_of_born hf bt (Or.inr (Or.inl ⟨_, c1, hp, c1At_of_born hfacts hpre hc hf hk, ?_⟩))
      have hα : (stateOf dα ++ [LeanPcs.keccakTag]).take 32 = stateOf dα := List.take_left' (length_stateOf dα)
      show chalOf dt ∈ Pi2.Complete.Alg.tBad _ (chalOfState ((stateOf dα ++ [LeanPcs.keccakTag]).take 32))
      rw [hα]
      exact hb

end Hit

/-- **A degenerate challenge of the honest chain is a capacity collision or a fresh bad answer.** -/
theorem hit_bad {T Tc : PermutationTranscript} {c1 : LeanPcs.Commitment}
    (hfacts : Pi2.Sound.CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) c1 Tc)
    (hpre : Tc <+: T)
    (h : HitA T (Security.Recursion.circuitAt d c1) ∨ HitT T (Security.Recursion.circuitAt d c1)) :
    PcsUse.CapBad T ∨ FreshBad (rBad d program) T := by
  by_contra hno
  rw [not_or] at hno
  exact hit_false hfacts hpre hno.1 hno.2 h

end Recursion.Complete

/-- info: 'Recursion.Complete.hit_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.hit_bad

end
