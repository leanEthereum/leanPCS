module

public import Recursion.Complete.Needs.ChainHit
public import Recursion.Complete.Needs.ChainBlockBad

/-!
# π2's honest chain at the block fold: its degenerate challenges are bad answers

In a transcript that π1's setup commitment's record starts, with `W`'s honest commitment of a witness read off its
answers (`WFacts`), the chain's `α`-message (a state, the reads, `W`'s commitment), `γ`'s and

* **`HitTB`**: `t`'s (`γ`'s state and a 64-byte segment), its challenge a degenerate `t` at the witness and `α`;
* **`HitXB`**: then `x`'s (`t`'s state and a 96-byte segment), its challenge a degenerate `x` at the witness, `α`, `γ`
  and `t`.

**`hit_bad_block`**: such a hit, or D8t's `HitA`, is a capacity collision or a fresh bad answer (`rBadB`). Born after
the setup's record, the message finds the chain before it (`prevOf_eq`), π1's setup commitment, and `W`'s root at byte
`152` of the `α`-message, born before it; the root is then known (`named_known`), so is its tree (`rootOf_known`), and
the witness under it is the honest one (`wAt_eq`). Born inside the record, it begins a leaf of π1's setup commitment
(`leaf_of_born`), as at D8t.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Evals BadSet FreshBad answersOf stableBad chunk40)
open LeanPcs (Digest320)
open LeanVM (PermutationTranscript)
open Membership.Soundness (KRun stateOf chalOf prevOf Born stateBad length_stateOf freshBad_mono)
open Pi2.Complete.Alg (comBytes tBadBlock xBadBlock)

/-- **`W`'s honest commitment of a witness, read off a transcript's answers.** -/
def WFacts (T : PermutationTranscript) (c : Circuit) (wc : LeanPcs.Commitment) (w : Array K) : Prop :=
  w.size = 2 ^ c.logN ∧ ∀ A, Pi2.Sound.Answers A T →
    Pi2.Sound.honestCommitOf A c.witnessShape (stackOf c.witnessShape.n (wWordsOf c w)) = some wc

theorem WFacts.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : Circuit} {wc : LeanPcs.Commitment}
    {w : Array K} (hw : WFacts T c wc w) : WFacts T' c wc w :=
  ⟨hw.1, fun A hA ↦ hw.2 A (hA.anti h)⟩

/-- **A degenerate `t` at the block fold.** -/
def HitTB (T : PermutationTranscript) (c : Circuit) : Prop :=
  ∃ (s0 reads : Bytes) (wc : LeanPcs.Commitment) (w : Array K) (dα dγ : Digest320) (seg : Bytes) (dt : Digest320),
    s0.length = 32 ∧ reads.length = 120 ∧ WFacts T c wc w ∧ KRun T (s0 ++ (reads ++ comBytes wc)) dα ∧
    KRun T (stateOf dα ++ []) dγ ∧ KRun T (stateOf dγ ++ seg) dt ∧ seg.length = 64 ∧
    chalOf dt ∈ tBadBlock c w (chalOf dα)

/-- **A degenerate `x` at the block fold.** -/
def HitXB (T : PermutationTranscript) (c : Circuit) : Prop :=
  ∃ (s0 reads : Bytes) (wc : LeanPcs.Commitment) (w : Array K) (dα dγ : Digest320) (seg : Bytes) (dt : Digest320)
    (seg2 : Bytes) (dx : Digest320),
    s0.length = 32 ∧ reads.length = 120 ∧ WFacts T c wc w ∧ KRun T (s0 ++ (reads ++ comBytes wc)) dα ∧
    KRun T (stateOf dα ++ []) dγ ∧ KRun T (stateOf dγ ++ seg) dt ∧ seg.length = 64 ∧
    KRun T (stateOf dt ++ seg2) dx ∧ seg2.length = 96 ∧
    chalOf dx ∈ xBadBlock c w (chalOf dα) (chalOf dγ) (chalOf dt)

theorem HitTB.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : Circuit} (hT : HitTB T c) :
    HitTB T' c :=
  let ⟨s0, reads, wc, w, dα, dγ, seg, dt, h0, hr, hw, h1, h2, h3, hl, hb⟩ := hT
  ⟨s0, reads, wc, w, dα, dγ, seg, dt, h0, hr, hw.mono h, h1.mono h, h2.mono h, h3.mono h, hl, hb⟩

theorem HitXB.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : Circuit} (hX : HitXB T c) :
    HitXB T' c :=
  let ⟨s0, reads, wc, w, dα, dγ, seg, dt, seg2, dx, h0, hr, hw, h1, h2, h3, hl, h4, hl2, hb⟩ := hX
  ⟨s0, reads, wc, w, dα, dγ, seg, dt, seg2, dx, h0, hr, hw.mono h, h1.mono h, h2.mono h, h3.mono h, hl, h4.mono h,
    hl2, hb⟩

theorem honestCommitOf_root {A : Bytes → Option Digest320} {shape : LeanPcs.Shape}
    {words : Vector K (2 ^ shape.n)} {c : LeanPcs.Commitment} (h : Pi2.Sound.honestCommitOf A shape words = some c) :
    ∃ hgt word, Pi2.Sound.treeOf shape words = some (hgt, word) ∧ Pi2.Sound.rootOf A hgt word = some c.root := by
  simp only [Pi2.Sound.honestCommitOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨hgt, word⟩, htr, root, hr, pt, -, e⟩ := h
  obtain rfl := (Option.some.inj e)
  exact ⟨hgt, word, htr, hr⟩

theorem rootOfMsg_alpha (s0 reads : Bytes) (h0 : s0.length = 32) (hr : reads.length = 120)
    (wc : LeanPcs.Commitment) : RootOfMsg (s0 ++ (reads ++ comBytes wc) ++ [LeanPcs.keccakTag]) wc.root := by
  unfold RootOfMsg chunk40 comBytes
  rw [merkle_digestBytes]
  have e : s0 ++ (reads ++ (LeanPcs.digestBytes wc.root ++ Pi1.scalarBytes wc.oodValue)) ++ [LeanPcs.keccakTag] =
      (s0 ++ reads) ++ (LeanPcs.digestBytes wc.root ++ (Pi1.scalarBytes wc.oodValue ++ [LeanPcs.keccakTag])) := by
    simp
  rw [e, List.drop_left' (by simp [h0, hr]), List.take_left' (LeanPcs.digestBytes_length _)]

section Hit

variable {d : Spec.Recursion.Deployment} {program : Spec.KeccakVm.Program} {T Tc : PermutationTranscript}
  {c1 : LeanPcs.Commitment}
  (hfacts : Pi2.Sound.CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) c1 Tc)
  (hpre : Tc <+: T) (hc : ¬ PcsUse.CapBad T) (hf : ¬ FreshBad (rBadB d program) T)
  (h16 : minLogStack ≤ (Security.Recursion.circuitAt d c1).logN)
  (h36 : (Security.Recursion.circuitAt d c1).logN ≤ extBasis)
  (hv : (Security.Recursion.circuitAt d c1).witnessShape.Valid)
include hfacts hpre hc hf h16 h36 hv

theorem not_rBad : ¬ FreshBad (rBad d program) T := fun h ↦ hf (freshBad_mono (fun _ _ _ h' ↦ Or.inl h') h)

theorem not_stable : ¬ FreshBad stableBad T :=
  fun h ↦ hf (freshBad_mono (fun _ _ _ h' ↦ Or.inr (Or.inr (Or.inr (Or.inl h')))) h)

theorem not_named : ¬ FreshBad namedBad T :=
  fun h ↦ hf (freshBad_mono (fun _ _ _ h' ↦ Or.inr (Or.inr (Or.inr (Or.inr h')))) h)

/-- **After the `α`-message's birth, the witness under its root is the honest one.** -/
theorem wAt_of_born {s0 reads : Bytes} {wc : LeanPcs.Commitment} {w : Array K} {dα : Digest320} {kα k : ℕ}
    (h0 : s0.length = 32) (hr : reads.length = 120) (hw : WFacts T (Security.Recursion.circuitAt d c1) wc w)
    (bα : Born T (s0 ++ (reads ++ comBytes wc) ++ [LeanPcs.keccakTag]) dα kα) (hk : kα < k) (hkT : k ≤ T.length) :
    wAt (Security.Recursion.circuitAt d c1) (LeanVM.RpmVcv.lookupEval (LeanPcs.pcsEvaluations (T.take k))) wc.root =
      w := by
  have hR := not_rBad hfacts hpre hc hf h16 h36 hv
  have hS := not_stable hfacts hpre hc hf h16 h36 hv
  have hN := not_named hfacts hpre hc hf h16 h36 hv
  have hA : Pi2.Sound.Answers (answersOf T) T := fun _ t hr' ↦ PcsUse.answersOf_of_run hc hf hr'
  obtain ⟨hgt, word, htr, hroot⟩ := honestCommitOf_root (hw.2 _ hA)
  have hy : answersOf (T.take k) (s0 ++ (reads ++ comBytes wc) ++ [LeanPcs.keccakTag]) ≠ none := by
    rw [PcsUse.answersOf_take_le hR bα.after k hk]
    simp
  have hknown := named_known hS hN hkT hy (rootOfMsg_alpha s0 reads h0 hr wc)
  exact wAt_eq h16 h36 hv (shakeInj_take hS k) ⟨hw.1, hgt, word, htr, rootOf_known hS hkT hroot hknown⟩

/-- **A degenerate challenge of the block fold's honest chain is a capacity collision or a fresh bad answer.** -/
theorem hit_false_block (h : HitA T (Security.Recursion.circuitAt d c1) ∨
    HitTB T (Security.Recursion.circuitAt d c1) ∨
    HitXB T (Security.Recursion.circuitAt d c1)) : False := by
  have hR := not_rBad hfacts hpre hc hf h16 h36 hv
  have hS := rBad_stateBad d program
  have hK := rBad_keccakBad d program
  have hS' : ∀ H m e, stateBad H m e → rBadB d program H m e := fun H m e h ↦ Or.inl (hS H m e h)
  have hK' : ∀ H m e, PcsUse.keccakBad H m e → rBadB d program H m e := fun H m e h ↦ Or.inl (hK H m e h)
  have ans : ∀ {y : Bytes} {e : Digest320}, KRun T y e → answersOf T (y ++ [LeanPcs.keccakTag]) = some e :=
    fun ⟨t, htr, he⟩ ↦ he ▸ PcsUse.answersOf_of_run hc hf htr
  have leafAt : ∀ {y : Bytes} {e : Digest320}, KRun T y e →
      stateOf e ∈ Pi2.Sound.leafHeads (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) →
      False := fun hr hl ↦ by
    obtain ⟨k, b⟩ := born_of_answer hf (ans hr)
    exact not_bad_of_born hf b (Or.inl (Or.inr (Or.inr (Or.inl hl))))
  -- a message after a state, born inside the setup's record, makes that state begin a leaf
  have inside : ∀ {dp : Digest320} {y seg : Bytes} {e : Digest320} {k : ℕ}, KRun T y dp →
      Born T (stateOf dp ++ seg ++ [LeanPcs.keccakTag]) e k → k < Tc.length → seg.length ≠ 22 → False :=
    fun {dp} {_} {seg} {_} {_} hp b hk hl ↦ by
      have hx : 32 ≤ (stateOf dp ++ seg).length := by rw [List.length_append, length_stateOf]; omega
      have := leaf_of_born hfacts hpre hc hR b hk hx (by rw [List.length_append, length_stateOf]; omega)
      rw [List.take_left' (length_stateOf _)] at this
      exact leafAt hp this
  rcases h with hA | ⟨s0, reads, wc, w, dα, dγ, seg, dt, h0, hr, hw, kα, kγ, kt, hl, hb⟩ |
      ⟨s0, reads, wc, w, dα, dγ, seg, dt, seg2, dx, h0, hr, hw, kα, kγ, kt, hl, kx, hl2, hb⟩
  · exact hit_false hfacts hpre hc hR (Or.inl hA)
  · obtain ⟨ka, bα⟩ := born_of_answer hf (ans kα)
    obtain ⟨kg, bγ⟩ := born_of_answer hf (ans kγ)
    obtain ⟨k, bt⟩ := born_of_answer hf (ans kt)
    rcases Nat.lt_or_ge k Tc.length with hk | hk
    · exact inside kγ bt hk (by omega)
    have bγ' : Born T (stateOf dα ++ [] ++ [LeanPcs.keccakTag]) dγ kg := bγ
    have o1 : ka < kg := born_before hS' hf bα bγ' (by simp [length_stateOf])
      (by simp [length_stateOf])
    have o2 : kg < k := born_before hS' hf bγ' bt (by simp [length_stateOf]) (List.take_left' (length_stateOf dγ))
    have hp := prevOf_eq hK' hf bγ' o2
    rw [← take_state_tagged (stateOf dγ) seg (length_stateOf dγ)] at hp
    have hq := prevOf_eq hK' hf bα (o1.trans o2)
    have hq' : (stateOf dα ++ [] ++ [LeanPcs.keccakTag]).take 32 = stateOf dα := by
      simp [List.take_left' (length_stateOf dα)]
    rw [← hq'] at hq
    have hwk := wAt_of_born hfacts hpre hc hf h16 h36 hv h0 hr hw bα (o1.trans o2) bt.lt.le
    refine not_bad_of_born hf bt (Or.inr (Or.inl ⟨_, _, wc.root, c1, hp, hq, rootOfMsg_alpha s0 reads h0 hr wc,
      c1At_of_born hfacts hpre hc hR hk, ?_⟩))
    rw [hwk, hq', ← chalOf_eq_state]
    exact hb
  · obtain ⟨ka, bα⟩ := born_of_answer hf (ans kα)
    obtain ⟨kg, bγ⟩ := born_of_answer hf (ans kγ)
    obtain ⟨k3, bt⟩ := born_of_answer hf (ans kt)
    obtain ⟨k, bx⟩ := born_of_answer hf (ans kx)
    rcases Nat.lt_or_ge k Tc.length with hk | hk
    · exact inside kt bx hk (by omega)
    have bγ' : Born T (stateOf dα ++ [] ++ [LeanPcs.keccakTag]) dγ kg := bγ
    have o1 : ka < kg := born_before hS' hf bα bγ' (by simp [length_stateOf])
      (by simp [length_stateOf])
    have o2 : kg < k3 := born_before hS' hf bγ' bt (by simp [length_stateOf]) (List.take_left' (length_stateOf dγ))
    have o3 : k3 < k := born_before hS' hf bt bx (by simp [length_stateOf]) (List.take_left' (length_stateOf dt))
    have hp := prevOf_eq hK' hf bt o3
    rw [← take_state_tagged (stateOf dt) seg2 (length_stateOf dt)] at hp
    have hq := prevOf_eq hK' hf bγ' (o2.trans o3)
    have hpt : (stateOf dγ ++ seg ++ [LeanPcs.keccakTag]).take 32 = stateOf dγ :=
      take_state_tagged (stateOf dγ) seg (length_stateOf dγ)
    rw [← hpt] at hq
    have hs := prevOf_eq hK' hf bα ((o1.trans o2).trans o3)
    have hq' : (stateOf dα ++ [] ++ [LeanPcs.keccakTag]).take 32 = stateOf dα := by
      simp [List.take_left' (length_stateOf dα)]
    rw [← hq'] at hs
    have hwk := wAt_of_born hfacts hpre hc hf h16 h36 hv h0 hr hw bα ((o1.trans o2).trans o3) bx.lt.le
    refine not_bad_of_born hf bx (Or.inr (Or.inr (Or.inl ⟨_, _, _, wc.root, c1, hp, hq, hs,
      rootOfMsg_alpha s0 reads h0 hr wc, c1At_of_born hfacts hpre hc hR hk, ?_⟩)))
    rw [hwk, hq', hpt, take_state_tagged (stateOf dt) seg2 (length_stateOf dt), ← chalOf_eq_state,
      ← chalOf_eq_state, ← chalOf_eq_state]
    exact hb

end Hit

/-- **A degenerate challenge of the block fold's honest chain is a capacity collision or a fresh bad answer.** -/
theorem hit_bad_block {d : Spec.Recursion.Deployment} {program : Spec.KeccakVm.Program} {T Tc : PermutationTranscript}
    {c1 : LeanPcs.Commitment}
    (hfacts : Pi2.Sound.CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) c1 Tc)
    (hpre : Tc <+: T) (h16 : minLogStack ≤ (Security.Recursion.circuitAt d c1).logN)
    (h36 : (Security.Recursion.circuitAt d c1).logN ≤ extBasis)
    (hv : (Security.Recursion.circuitAt d c1).witnessShape.Valid)
    (h : HitA T (Security.Recursion.circuitAt d c1) ∨ HitTB T (Security.Recursion.circuitAt d c1) ∨
      HitXB T (Security.Recursion.circuitAt d c1)) :
    PcsUse.CapBad T ∨ FreshBad (rBadB d program) T := by
  by_contra hno
  rw [not_or] at hno
  exact hit_false_block hfacts hpre hno.1 hno.2 h16 h36 hv h

end Recursion.Complete

/-- info: 'Recursion.Complete.hit_bad_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.hit_bad_block

end
