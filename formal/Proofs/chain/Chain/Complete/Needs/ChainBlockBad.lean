module

public import Chain.Complete.Needs.ChainBad
public import Chain.Complete.Needs.TreeKnown
public import Pi2.Complete.Algebra.BlockFacts
public import Chain.Complete.Needs.WordsUnique

/-!
# π2's honest chain at the block fold and a target, its bad answers

The `α`-message names `W`'s root at byte `160` (`RootOfMsg`), and the witness is the one whose honest tree has that root
(`wAt`, unique off SHAKE256-320 collisions: `wAt_eq`). There are at most `2^159 + 6 |H| + 1` bad answers at the block
fold (`card_rBadB_le`).
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Chain.Complete

section

open Spec Spec.Pi2 LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
open PcsUse (Evals BadSet FreshBad answersOf stableBad chunk40)
open Spec.LeanPcs (Digest320 ValidSize)
open LeanVM (PermutationTranscript)
open PcsUse.TranscriptChain (stateOf chalOf prevOf stateBad)
open PcsUse.Chain (card_filter_or card_filter_false)
open Pi2.Complete.Alg (tBadBlock xBadBlock)

/-! ## The witness under a root -/

open Classical in
/-- **The witness under a root** at the answers `A`: one whose honest tree has that root, if any. -/
noncomputable def wAt (c : Circuit) (A : Bytes → Option Digest320) (r : Digest320) : Array K :=
  if h : ∃ w, UnderRoot c A r w then Classical.choose h else #[]

/-- Under a root answered without collisions, `wAt` gives the witness. -/
theorem wAt_eq {c : Circuit} (h16 : minLogStack ≤ c.logN) (h36 : c.logN ≤ extBasis) (hv : ValidSize c.witnessShape)
    {A : Bytes → Option Digest320} (hA : ShakeInj A) {r : Digest320} {w : Array K} (h : UnderRoot c A r w) :
    wAt c A r = w := by
  have hex : ∃ w, UnderRoot c A r w := ⟨w, h⟩
  unfold wAt
  simp only [hex, ↓reduceDIte]
  exact underRoot_unique h16 h36 hv hA (Classical.choose_spec hex) h

/-- **A message names a root at byte `160`.** -/
def RootOfMsg (x : Bytes) (r : Digest320) : Prop := chunk40 160 x = Compile.Merkle.digestBytes r

theorem rootOfMsg_eq {x : Bytes} {r : Digest320} (h : RootOfMsg x r) : r = Spec.LeanPcs.digestOfBytes (chunk40 160 x) :=
    by
  rw [h, merkle_digestBytes, LeanPcs.digestOfBytes_digestBytes]

/-! ## The bad answers -/

end

open Spec Spec.Pi2 LeanVM.Parameters LeanPcs.Protocol
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open PcsUse (Evals BadSet FreshBad answersOf stableBad chunk40)
open Spec.LeanPcs (Digest320)
open LeanVM (PermutationTranscript)
open PcsUse.TranscriptChain (stateOf chalOf prevOf stateBad)
open PcsUse.Chain (card_filter_or card_filter_false)
open Pi2.Complete.Alg (tBadBlock xBadBlock)

attribute [local irreducible] Chain.Target.circuitAt Pi2.Sound.leafHeads Pi2.Complete.alphaBad
  Pi2.Complete.Alg.tBad tBadBlock xBadBlock c1At wAt

variable (T : Target)

/-- A degenerate `t` at the block fold, at the witness of the `α`-message before it and at the `α` of the state that
the message starts with. -/
def tBB : BadSet := fun H m e ↦
  ∃ p r c1, prevOf H (m.take 40) = some p ∧ RootOfMsg p.1 r ∧ c1At T H = some c1 ∧
    chalOf e ∈ tBadBlock (T.circuitAt c1)
      (wAt (T.circuitAt c1) (LeanPcs.Protocol.Rpm.lookupEval H) r) (chalOfState (m.take 40))

/-- A degenerate `x` at the block fold, at the witness, `α` and `t` of the chain's answers before it. -/
def xBB : BadSet := fun H m e ↦
  ∃ p q r c1, prevOf H (m.take 40) = some p ∧ prevOf H (p.1.take 40) = some q ∧ RootOfMsg q.1 r ∧
    c1At T H = some c1 ∧
    chalOf e ∈ xBadBlock (T.circuitAt c1)
      (wAt (T.circuitAt c1) (LeanPcs.Protocol.Rpm.lookupEval H) r) (chalOfState (p.1.take 40)) 0
      (chalOfState (m.take 40))

/-- The honest chain's bad answers at the block fold. -/
def rBadB : BadSet := fun H m e ↦
  rBad T H m e ∨ tBB T H m e ∨ xBB T H m e ∨ stableBad H m e ∨ namedBad H m e

/-! ## Their number -/

open Classical in
theorem card_tBB_le (H : Evals) (m : Bytes) : (Finset.univ.filter (tBB T H m)).card ≤ 2 ^ 29 * 2 ^ 128 := by
  rcases hp : prevOf H (m.take 40) with _ | p
  · rw [card_filter_false fun e ⟨_, _, _, hp', _⟩ ↦ by rw [hp] at hp'; cases hp']
    exact Nat.zero_le _
  rcases hc : c1At T H with _ | c1
  · rw [card_filter_false fun e ⟨_, _, _, _, _, hc', _⟩ ↦ by rw [hc] at hc'; cases hc']
    exact Nat.zero_le _
  set c := T.circuitAt c1
  refine (Finset.card_le_card (t := Finset.univ.filter fun e ↦ chalOf e ∈ tBadBlock c
    (wAt c (LeanPcs.Protocol.Rpm.lookupEval H) (Spec.LeanPcs.digestOfBytes (chunk40 160 p.1)))
      (chalOfState (m.take 40)))
    fun e he ↦ ?_).trans ((card_chal_mem_le _).trans (Nat.mul_le_mul_right _ (Pi2.Complete.Alg.card_tBadBlock _ _ _)))
  obtain ⟨p', r', c', hp', hr', hc', hb⟩ := (Finset.mem_filter.mp he).2
  rw [hp] at hp'; obtain rfl := Option.some.inj hp'
  rw [hc] at hc'; obtain rfl := Option.some.inj hc'
  rw [rootOfMsg_eq hr'] at hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

open Classical in
theorem card_xBB_le (H : Evals) (m : Bytes) : (Finset.univ.filter (xBB T H m)).card ≤ 2 * 2 ^ 128 := by
  rcases hp : prevOf H (m.take 40) with _ | p
  · rw [card_filter_false fun e ⟨_, _, _, _, hp', _⟩ ↦ by rw [hp] at hp'; cases hp']
    exact Nat.zero_le _
  rcases hq : prevOf H (p.1.take 40) with _ | q
  · rw [card_filter_false fun e ⟨p', _, _, _, hp', hq', _⟩ ↦ by
      rw [hp] at hp'; obtain rfl := Option.some.inj hp'; rw [hq] at hq'; cases hq']
    exact Nat.zero_le _
  rcases hc : c1At T H with _ | c1
  · rw [card_filter_false fun e ⟨_, _, _, _, _, _, _, hc', _⟩ ↦ by rw [hc] at hc'; cases hc']
    exact Nat.zero_le _
  set c := T.circuitAt c1
  refine (Finset.card_le_card (t := Finset.univ.filter fun e ↦ chalOf e ∈ xBadBlock c
    (wAt c (LeanPcs.Protocol.Rpm.lookupEval H) (Spec.LeanPcs.digestOfBytes (chunk40 160 q.1))) (chalOfState (p.1.take
      40)) 0 (chalOfState (m.take 40)))
    fun e he ↦ ?_).trans ((card_chal_mem_le _).trans
      (Nat.mul_le_mul_right _ (Pi2.Complete.Alg.card_xBadBlock _ _ _ _ _)))
  obtain ⟨p', q', r', c', hp', hq', hr', hc', hb⟩ := (Finset.mem_filter.mp he).2
  rw [hp] at hp'; obtain rfl := Option.some.inj hp'
  rw [hq] at hq'; obtain rfl := Option.some.inj hq'
  rw [hc] at hc'; obtain rfl := Option.some.inj hc'
  rw [rootOfMsg_eq hr'] at hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

open Classical in
/-- There are at most `2^159 + 6 |H| + 1` bad answers and at most `2^26` degenerate `α`s. -/
theorem card_rBadB_le (hA : ∀ s, (Pi2.Complete.alphaBad (T.circuitAt s)).card ≤ 2 ^ 26)
    (H : Evals) (m : Bytes) :
    Fintype.card {e // rBadB T H m e} ≤ 2 ^ 159 + (6 * H.length + 1) := by
  have e : Finset.univ.filter (rBadB T H m) = Finset.univ.filter fun e ↦
      rBad T H m e ∨ tBB T H m e ∨ xBB T H m e ∨ stableBad H m e ∨ namedBad H m e :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  have h0 := card_rBad_le T hA H m
  rw [Fintype.card_subtype] at h0
  have hs := PcsUse.card_stableBad_le H m
  rw [Fintype.card_subtype] at hs
  have h4 := (card_filter_or (stableBad H m) (namedBad H m)).trans (add_le_add hs (card_namedBad_le H m))
  have h3 := (card_filter_or (xBB T H m) _).trans (add_le_add (card_xBB_le T H m) h4)
  have h2 := (card_filter_or (tBB T H m) _).trans (add_le_add (card_tBB_le T H m) h3)
  have h1 := (card_filter_or (rBad T H m) _).trans (add_le_add h0 h2)
  refine h1.trans ?_
  nlinarith

end Chain.Complete

end
