module

public import Recursion.Complete.Needs.ChainBad
public import Recursion.Complete.Needs.TreeKnown
public import Pi2.Complete.Algebra.BlockFacts

/-!
# π2's honest chain at the block fold: its bad answers

The block fold's degenerate `t` and `x` (`Pi2.Complete.Alg.tBadBlock`, `xBadBlock`) depend on the witness, which the
evaluations give back: the `α`-message names `W`'s root at byte `152` (`RootOfMsg`), and the witness is the one whose
honest tree has that root (`wAt`, unique off SHAKE256-320 collisions: `wAt_eq`). **`rBadB`**: D8t's bad answers
(`rBad`), and

* `tBB`: a degenerate `t` at the witness and `α` the chain before the message gives (`γ`'s message, then `α`'s);
* `xBB`: a degenerate `x` at the witness, `α`, `γ` and `t` the chain before the message gives;
* `PcsUse.stableBad`, `namedBad`: an earlier answer or a node's child named before it, a root named before its tree.

**`card_rBadB_le`**: at most `2^159 + (3 |H| + 2) · 2^64` answers, the degenerate `α`s at most `2^26`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Evals BadSet FreshBad answersOf stableBad chunk40)
open LeanPcs (Digest320)
open LeanVM (PermutationTranscript)
open PcsUse.Chain (stateOf chalOf prevOf stateBad card_filter_or card_filter_false)
open Pi2.Complete.Alg (tBadBlock xBadBlock)

/-! ## The witness under a root -/

open Classical in
/-- **The witness under a root** at the answers `A`: one whose honest tree has that root, if any. -/
noncomputable def wAt (c : Circuit) (A : Bytes → Option Digest320) (r : Digest320) : Array K :=
  if h : ∃ w, UnderRoot c A r w then Classical.choose h else #[]

/-- Under a root answered without collisions, `wAt` gives the witness. -/
theorem wAt_eq {c : Circuit} (h16 : minLogStack ≤ c.logN) (h36 : c.logN ≤ extBasis) (hv : c.witnessShape.Valid)
    {A : Bytes → Option Digest320} (hA : ShakeInj A) {r : Digest320} {w : Array K} (h : UnderRoot c A r w) :
    wAt c A r = w := by
  have hex : ∃ w, UnderRoot c A r w := ⟨w, h⟩
  unfold wAt
  simp only [hex, ↓reduceDIte]
  exact underRoot_unique h16 h36 hv hA (Classical.choose_spec hex) h

/-- **A message names a root at byte `152`.** -/
def RootOfMsg (x : Bytes) (r : Digest320) : Prop := chunk40 152 x = Compile.Merkle.digestBytes r

theorem rootOfMsg_eq {x : Bytes} {r : Digest320} (h : RootOfMsg x r) : r = LeanPcs.digestOfBytes (chunk40 152 x) := by
  rw [h, merkle_digestBytes, LeanPcs.digestOfBytes_digestBytes]

/-! ## The bad answers -/

attribute [local irreducible] Security.Recursion.circuitAt Spec.Pi1.setupWords Pi2.Sound.leafHeads
  Pi2.Complete.alphaBad Pi2.Complete.Alg.tBad tBadBlock xBadBlock c1At wAt

variable (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)

/-- **A degenerate `t` at the block fold**: at the `α` and the witness of the `γ`-message's and the `α`-message's
answers before it. -/
def tBB : BadSet := fun H m e ↦
  ∃ p q r c1, prevOf H (m.take 32) = some p ∧ prevOf H (p.1.take 32) = some q ∧ RootOfMsg q.1 r ∧
    c1At d program H = some c1 ∧
    chalOf e ∈ tBadBlock (Security.Recursion.circuitAt d c1)
      (wAt (Security.Recursion.circuitAt d c1) (LeanVM.RpmVcv.lookupEval H) r) (chalOfState (p.1.take 32))

/-- **A degenerate `x` at the block fold**: at the `α`, `γ`, `t` and the witness of the chain's answers before it. -/
def xBB : BadSet := fun H m e ↦
  ∃ p q s r c1, prevOf H (m.take 32) = some p ∧ prevOf H (p.1.take 32) = some q ∧
    prevOf H (q.1.take 32) = some s ∧
    RootOfMsg s.1 r ∧ c1At d program H = some c1 ∧
    chalOf e ∈ xBadBlock (Security.Recursion.circuitAt d c1)
      (wAt (Security.Recursion.circuitAt d c1) (LeanVM.RpmVcv.lookupEval H) r) (chalOfState (q.1.take 32))
      (chalOfState (p.1.take 32)) (chalOfState (m.take 32))

/-- **The honest chain's bad answers at the block fold.** -/
def rBadB : BadSet := fun H m e ↦
  rBad d program H m e ∨ tBB d program H m e ∨ xBB d program H m e ∨ stableBad H m e ∨ namedBad H m e

/-! ## Their number -/

open Classical in
theorem card_tBB_le (H : Evals) (m : Bytes) : (Finset.univ.filter (tBB d program H m)).card ≤ 2 ^ 29 * 2 ^ 128 := by
  rcases hp : prevOf H (m.take 32) with _ | p
  · rw [card_filter_false fun e ⟨_, _, _, _, hp', _⟩ ↦ by rw [hp] at hp'; cases hp']
    exact Nat.zero_le _
  rcases hq : prevOf H (p.1.take 32) with _ | q
  · rw [card_filter_false fun e ⟨p', _, _, _, hp', hq', _⟩ ↦ by
      rw [hp] at hp'; obtain rfl := Option.some.inj hp'; rw [hq] at hq'; cases hq']
    exact Nat.zero_le _
  rcases hc : c1At d program H with _ | c1
  · rw [card_filter_false fun e ⟨_, _, _, _, _, _, _, hc', _⟩ ↦ by rw [hc] at hc'; cases hc']
    exact Nat.zero_le _
  set c := Security.Recursion.circuitAt d c1
  refine (Finset.card_le_card (t := Finset.univ.filter fun e ↦ chalOf e ∈ tBadBlock c
    (wAt c (LeanVM.RpmVcv.lookupEval H) (LeanPcs.digestOfBytes (chunk40 152 q.1))) (chalOfState (p.1.take 32)))
    fun e he ↦ ?_).trans ((card_chal_mem_le _).trans (Nat.mul_le_mul_right _ (Pi2.Complete.Alg.card_tBadBlock _ _ _)))
  obtain ⟨p', q', r', c', hp', hq', hr', hc', hb⟩ := (Finset.mem_filter.mp he).2
  rw [hp] at hp'; obtain rfl := Option.some.inj hp'
  rw [hq] at hq'; obtain rfl := Option.some.inj hq'
  rw [hc] at hc'; obtain rfl := Option.some.inj hc'
  rw [rootOfMsg_eq hr'] at hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

open Classical in
theorem card_xBB_le (H : Evals) (m : Bytes) : (Finset.univ.filter (xBB d program H m)).card ≤ 2 * 2 ^ 128 := by
  rcases hp : prevOf H (m.take 32) with _ | p
  · rw [card_filter_false fun e ⟨_, _, _, _, _, hp', _⟩ ↦ by rw [hp] at hp'; cases hp']
    exact Nat.zero_le _
  rcases hq : prevOf H (p.1.take 32) with _ | q
  · rw [card_filter_false fun e ⟨p', _, _, _, _, hp', hq', _⟩ ↦ by
      rw [hp] at hp'; obtain rfl := Option.some.inj hp'; rw [hq] at hq'; cases hq']
    exact Nat.zero_le _
  rcases hs : prevOf H (q.1.take 32) with _ | s
  · rw [card_filter_false fun e ⟨p', q', _, _, _, hp', hq', hs', _⟩ ↦ by
      rw [hp] at hp'; obtain rfl := Option.some.inj hp'; rw [hq] at hq'; obtain rfl := Option.some.inj hq'
      rw [hs] at hs'; cases hs']
    exact Nat.zero_le _
  rcases hc : c1At d program H with _ | c1
  · rw [card_filter_false fun e ⟨_, _, _, _, _, _, _, _, _, hc', _⟩ ↦ by rw [hc] at hc'; cases hc']
    exact Nat.zero_le _
  set c := Security.Recursion.circuitAt d c1
  refine (Finset.card_le_card (t := Finset.univ.filter fun e ↦ chalOf e ∈ xBadBlock c
    (wAt c (LeanVM.RpmVcv.lookupEval H) (LeanPcs.digestOfBytes (chunk40 152 s.1))) (chalOfState (q.1.take 32))
      (chalOfState (p.1.take 32)) (chalOfState (m.take 32)))
    fun e he ↦ ?_).trans ((card_chal_mem_le _).trans
      (Nat.mul_le_mul_right _ (Pi2.Complete.Alg.card_xBadBlock _ _ _ _ _)))
  obtain ⟨p', q', s', r', c', hp', hq', hs', hr', hc', hb⟩ := (Finset.mem_filter.mp he).2
  rw [hp] at hp'; obtain rfl := Option.some.inj hp'
  rw [hq] at hq'; obtain rfl := Option.some.inj hq'
  rw [hs] at hs'; obtain rfl := Option.some.inj hs'
  rw [hc] at hc'; obtain rfl := Option.some.inj hc'
  rw [rootOfMsg_eq hr'] at hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

open Classical in
/-- **At most `2^159 + (3 |H| + 2) · 2^64` bad answers**, the degenerate `α`s at most `2^26`. -/
theorem card_rBadB_le (hA : ∀ s, (Pi2.Complete.alphaBad (Security.Recursion.circuitAt d s)).card ≤ 2 ^ 26)
    (H : Evals) (m : Bytes) :
    Fintype.card {e // rBadB d program H m e} ≤ 2 ^ 159 + (3 * H.length + 2) * 2 ^ 64 := by
  have e : Finset.univ.filter (rBadB d program H m) = Finset.univ.filter fun e ↦
      rBad d program H m e ∨ tBB d program H m e ∨ xBB d program H m e ∨ stableBad H m e ∨ namedBad H m e :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  have h0 := card_rBad_le d program hA H m
  rw [Fintype.card_subtype] at h0
  have hs := PcsUse.card_stableBad_le H m
  rw [Fintype.card_subtype] at hs
  have h4 := (card_filter_or (stableBad H m) (namedBad H m)).trans (add_le_add hs (card_namedBad_le H m))
  have h3 := (card_filter_or (xBB d program H m) _).trans (add_le_add (card_xBB_le d program H m) h4)
  have h2 := (card_filter_or (tBB d program H m) _).trans (add_le_add (card_tBB_le d program H m) h3)
  have h1 := (card_filter_or (rBad d program H m) _).trans (add_le_add h0 h2)
  refine h1.trans ?_
  have : 4 * H.length ≤ (H.length + 1) * 2 ^ 64 := by nlinarith
  nlinarith

end Recursion.Complete

/-- info: 'Recursion.Complete.card_rBadB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.card_rBadB_le

/-- info: 'Recursion.Complete.wAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.wAt_eq

end
