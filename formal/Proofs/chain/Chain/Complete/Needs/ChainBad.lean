module

public import Chain.Complete.Needs.Staged
public import Pi2.Complete.Algebra
public import Pi2.Sound.CommitFacts
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Chain
public import PcsUse.TranscriptChain

/-!
# π2's honest chain at a target, its bad answers

A 40-byte state's challenge is its last 24 bytes (`chalOfState`), and the answers of the challenges in a set are `2^128`
a challenge (`card_chal_mem_le`). There are at most `2^157 + 2 |H| + 1` bad answers (`card_rBad_le`).
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Chain.Complete

section

open Spec Spec.Pi2 LeanVM.Parameters LeanPcs.Protocol
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open PcsUse (Evals BadSet FreshBad answersOf)
open Spec.LeanPcs (Digest320)
open LeanVM (PermutationTranscript)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf prevOf stateBad)
open PcsUse.Chain (Born)

/-! ## The bad answers -/

/-- The challenge of a 40-byte state: its last 24 bytes (`chalOf` of an answer is that of its state). -/
def chalOfState (s : Bytes) : E := elementOfBytes (s.drop 16)

/-- A digest's challenge is that of its state. -/
theorem chalOf_eq_state (d : Digest320) : chalOf d = chalOfState (stateOf d) := rfl

/-! ## Their number -/

/-- **The answers of challenges in a set**: `2^128` a challenge. -/
theorem card_chal_mem_le (S : Finset E) :
    (Finset.univ.filter fun e : Digest320 ↦ chalOf e ∈ S).card ≤ S.card * 2 ^ 128 := by
  classical
  calc _ ≤ (S.biUnion fun x ↦ Finset.univ.filter fun e : Digest320 ↦ chalOf e = x).card :=
        Finset.card_le_card fun e he ↦ Finset.mem_biUnion.mpr
          ⟨chalOf e, (Finset.mem_filter.mp he).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    _ ≤ ∑ x ∈ S, (Finset.univ.filter fun e : Digest320 ↦ chalOf e = x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, 2 ^ 128 := Finset.sum_le_sum fun x _ ↦ by
          convert PcsUse.TranscriptChain.card_chalOf_eq_le x using 2
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end

open Spec Spec.Pi2 LeanVM.Parameters LeanPcs.Protocol
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open PcsUse (Evals BadSet FreshBad answersOf)
open Spec.LeanPcs (Digest320)
open LeanVM (PermutationTranscript)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf prevOf stateBad)
open PcsUse.Chain (Born)

/-! ## The bad answers -/

attribute [local irreducible] Chain.Target.circuitAt Pi2.Sound.leafHeads
  Pi2.Complete.alphaBad Pi2.Complete.Alg.tBad

variable (T : Target)

/-- The first setup's root as the evaluations give it. It is leanPCS's honest commitment of the first table,
recomputed from their answers (`Pi2.Sound.honestCommitOf`). -/
def c1At (H : Evals) : Option Spec.LeanPcs.Commitment :=
  Pi2.Sound.honestCommitOf (LeanPcs.Protocol.Rpm.lookupEval H) T.shape T.words

attribute [local irreducible] c1At

/-- A degenerate `α` at the circuit of the first setup's root that the evaluations give. -/
def alphaB : BadSet := fun H _ e ↦
  ∃ c1, c1At T H = some c1 ∧ chalOf e ∈ Pi2.Complete.alphaBad (T.circuitAt c1)

/-- A degenerate `t` at the `α` of the state that the message starts with. -/
def tB : BadSet := fun H m e ↦
  ∃ c1, c1At T H = some c1 ∧
    chalOf e ∈ Pi2.Complete.Alg.tBad (T.circuitAt c1) (chalOfState (m.take 40))

/-- A state that begins a leaf of the first setup's root. -/
def leafB : BadSet := fun _ _ e ↦
  stateOf e ∈ Pi2.Sound.leafHeads T.shape T.words

/-- The honest chain's bad answers. -/
def rBad : BadSet := fun H m e ↦
  alphaB T H m e ∨ tB T H m e ∨ leafB T H m e ∨ stateBad H m e

/-! ## Their number -/

open Classical in
theorem card_alphaB_le (hA : ∀ s, (Pi2.Complete.alphaBad (T.circuitAt s)).card ≤ 2 ^ 26)
    (H : Evals) (m : Bytes) : (Finset.univ.filter (alphaB T H m)).card ≤ 2 ^ 26 * 2 ^ 128 := by
  rcases hc : c1At T H with _ | c1
  · rw [PcsUse.Chain.card_filter_false fun e ⟨c, hc', _⟩ ↦ by rw [hc] at hc'; cases hc']
    exact Nat.zero_le _
  · have e' : Finset.univ.filter (alphaB T H m) = Finset.univ.filter fun e ↦
        chalOf e ∈ Pi2.Complete.alphaBad (T.circuitAt c1) :=
      Finset.filter_congr fun e _ ↦ ⟨fun ⟨c, hc', h⟩ ↦ by rw [hc] at hc'; cases hc'; exact h,
        fun h ↦ ⟨c1, hc, h⟩⟩
    rw [e']
    have h := (card_chal_mem_le (Pi2.Complete.alphaBad (T.circuitAt c1))).trans
      (Nat.mul_le_mul_right (2 ^ 128) (hA c1))
    convert h using 2

open Classical in
theorem card_tB_le (H : Evals) (m : Bytes) : (Finset.univ.filter (tB T H m)).card ≤ 2 ^ 28 * 2 ^ 128 := by
  rcases hc : c1At T H with _ | c1
  · rw [PcsUse.Chain.card_filter_false fun e ⟨c, hc', _⟩ ↦ by rw [hc] at hc'; cases hc']
    exact Nat.zero_le _
  have e' : Finset.univ.filter (tB T H m) = Finset.univ.filter fun e ↦
      chalOf e ∈ Pi2.Complete.Alg.tBad (T.circuitAt c1) (chalOfState (m.take 40)) :=
    Finset.filter_congr fun e _ ↦ ⟨fun ⟨c, hc', h⟩ ↦ by
      rw [hc] at hc'
      obtain rfl := Option.some.inj hc'
      exact h, fun h ↦ ⟨c1, hc, h⟩⟩
  rw [e']
  have h := (card_chal_mem_le
    (Pi2.Complete.Alg.tBad (T.circuitAt c1) (chalOfState (m.take 40)))).trans
      (Nat.mul_le_mul_right (2 ^ 128) (Pi2.Complete.Alg.card_tBad _ _))
  convert h using 2

open Classical in
theorem card_leafB_le (H : Evals) (m : Bytes) : (Finset.univ.filter (leafB T H m)).card ≤ 2 ^ 64 := by
  set L := Pi2.Sound.leafHeads T.shape T.words with hL
  calc (Finset.univ.filter (leafB T H m)).card
        ≤ (Finset.univ.filter fun e : Digest320 ↦ ∃ s ∈ {s | s ∈ L}, stateOf e = s).card :=
        PcsUse.Chain.card_filter_mono (p := leafB T H m) fun e he ↦ ⟨stateOf e, he, rfl⟩
    _ ≤ L.length * 1 := by
          have hset : {s | s ∈ L} = (L.toFinset : Set Bytes) := by
            ext s
            simp
          refine PcsUse.Chain.card_exists_le _ L.finite_toSet ?_ _ fun s ↦ by
            convert PcsUse.TranscriptChain.card_stateOf_eq_le s
          rw [hset, Set.ncard_coe_finset]
          exact List.toFinset_card_le _
    _ ≤ 2 ^ 64 := by rw [Nat.mul_one]; exact Pi2.Sound.length_leafHeads_le _ _

open Classical in
/-- There are at most `2^157 + 2 |H| + 1` bad answers and at most `2^26` degenerate `α`s. -/
theorem card_rBad_le (hA : ∀ s, (Pi2.Complete.alphaBad (T.circuitAt s)).card ≤ 2 ^ 26)
    (H : Evals) (m : Bytes) :
    Fintype.card {e // rBad T H m e} ≤ 2 ^ 157 + (2 * H.length + 1) := by
  have e : Finset.univ.filter (rBad T H m) = Finset.univ.filter fun e ↦
      alphaB T H m e ∨ tB T H m e ∨ leafB T H m e ∨ stateBad H m e :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  have h4 := PcsUse.TranscriptChain.card_stateBad_le H m
  have h3 := (PcsUse.Chain.card_filter_or (leafB T H m) _).trans
    (add_le_add (card_leafB_le T H m) h4)
  have h2 := (PcsUse.Chain.card_filter_or (tB T H m) _).trans (add_le_add (card_tB_le T H m) h3)
  have h1 := (PcsUse.Chain.card_filter_or (alphaB T H m) _).trans
    (add_le_add (card_alphaB_le T hA H m) h2)
  refine h1.trans ?_
  nlinarith

end Chain.Complete

end
