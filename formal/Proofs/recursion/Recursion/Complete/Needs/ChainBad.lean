module

public import Recursion.Complete.Needs.Staged
public import Pi2.Complete.Algebra
public import Pi2.Sound.CommitFacts
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Chain

/-!
# π2's honest chain: its bad answers

`PcsUse.fresh_le` bounds the chance that a message gets its first answer in a bad set. **`rBad`**: an answer `e` to a
message `m`, given the evaluations `H` before it, is bad when

* `alphaB`: its challenge is a degenerate `α` (`Pi2.Complete.alphaBad`) of π2's circuit at π1's setup commitment read
  off `H` (`c1At`: leanPCS's honest commitment of π1's setup words, recomputed from `H`'s answers);
* `tB`: `m` starts with the state of an earlier Keccak-256 answer to a message (`prevOf`: the `γ`-message, whose first
  `32` bytes are `α`'s state), and its challenge is a degenerate `t` (`Pi2.Complete.Alg.tBad`) at that `α`, at the
  circuit `H` gives;
* `leafB`: its state begins a leaf of π1's setup commitment (fixed by the program);
* `stateBad`, `PcsUse.keccakBad`: a state used before it was drawn, a Keccak-256 collision.

**`card_rBad_le`**: at most `2^157 + (2 |H| + 1) · 2^64` answers, given that the degenerate `α`s are at most `2^26`
at every π1 setup commitment. A transcript's births off the bad answers are `PcsUse.Chain`'s (`born_before`,
`prevOf_eq`), as `rBad` holds `stateBad` and `keccakBad`.
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Recursion.Complete

open Spec Spec.Pi2 Spec.Field Spec.LeanIsa LeanPcs.Protocol
open PcsUse (Evals BadSet FreshBad answersOf)
open Spec.LeanPcs (Digest320)
open LeanPcs (PermutationTranscript)
open PcsUse.Chain (KRun stateOf chalOf prevOf Born stateBad)

/-! ## The bad answers -/

/-- The challenge of a 32-byte state: its last 24 bytes (`chalOf` of an answer is that of its state). -/
def chalOfState (s : Bytes) : E := elementOfBytes (s.drop 8)

/-- A digest's challenge is that of its state. -/
theorem chalOf_eq_state (d : Digest320) : chalOf d = chalOfState (stateOf d) := rfl

attribute [local irreducible] Security.Recursion.circuitAt Spec.Pi1.setupWords Pi2.Sound.leafHeads
  Pi2.Complete.alphaBad Pi2.Complete.Alg.tBad

variable (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)

/-- **π1's setup commitment, as evaluations give it**: leanPCS's honest commitment of π1's setup words, recomputed
from their answers (`Pi2.Sound.honestCommitOf`). -/
def c1At (H : Evals) : Option Spec.LeanPcs.Commitment :=
  Pi2.Sound.honestCommitOf (LeanPcs.Protocol.Rpm.lookupEval H) (Spec.Pi1.setupShape d.pi1Shape)
    (Spec.Pi1.setupWords program d.pi1Shape)

attribute [local irreducible] c1At

/-- **A degenerate `α`** at the circuit of π1's setup commitment the evaluations give. -/
def alphaB : BadSet := fun H _ e ↦
  ∃ c1, c1At d program H = some c1 ∧ chalOf e ∈ Pi2.Complete.alphaBad (Security.Recursion.circuitAt d c1)

/-- **A degenerate `t`** at the `α` whose state starts the earlier message whose answer's state the message starts
with. -/
def tB : BadSet := fun H m e ↦
  ∃ p c1, prevOf H (m.take 32) = some p ∧ c1At d program H = some c1 ∧
    chalOf e ∈ Pi2.Complete.Alg.tBad (Security.Recursion.circuitAt d c1) (chalOfState (p.1.take 32))

/-- **A state beginning a leaf** of π1's setup commitment. -/
def leafB : BadSet := fun _ _ e ↦
  stateOf e ∈ Pi2.Sound.leafHeads (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape)

/-- **The honest chain's bad answers.** -/
def rBad : BadSet := fun H m e ↦
  alphaB d program H m e ∨ tB d program H m e ∨ leafB d program H m e ∨ stateBad H m e ∨ PcsUse.keccakBad H m e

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
          convert PcsUse.Chain.card_chalOf_eq_le x using 2
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

open Classical in
theorem card_alphaB_le (hA : ∀ s, (Pi2.Complete.alphaBad (Security.Recursion.circuitAt d s)).card ≤ 2 ^ 26)
    (H : Evals) (m : Bytes) : (Finset.univ.filter (alphaB d program H m)).card ≤ 2 ^ 26 * 2 ^ 128 := by
  rcases hc : c1At d program H with _ | c1
  · rw [PcsUse.Chain.card_filter_false fun e ⟨c, hc', _⟩ ↦ by rw [hc] at hc'; cases hc']
    exact Nat.zero_le _
  · have e' : Finset.univ.filter (alphaB d program H m) = Finset.univ.filter fun e ↦
        chalOf e ∈ Pi2.Complete.alphaBad (Security.Recursion.circuitAt d c1) :=
      Finset.filter_congr fun e _ ↦ ⟨fun ⟨c, hc', h⟩ ↦ by rw [hc] at hc'; cases hc'; exact h,
        fun h ↦ ⟨c1, hc, h⟩⟩
    rw [e']
    have h := (card_chal_mem_le (Pi2.Complete.alphaBad (Security.Recursion.circuitAt d c1))).trans
      (Nat.mul_le_mul_right (2 ^ 128) (hA c1))
    convert h using 2

open Classical in
theorem card_tB_le (H : Evals) (m : Bytes) : (Finset.univ.filter (tB d program H m)).card ≤ 2 ^ 28 * 2 ^ 128 := by
  rcases hp : prevOf H (m.take 32) with _ | p
  · rw [PcsUse.Chain.card_filter_false fun e ⟨q, _, hq, _⟩ ↦ by rw [hp] at hq; cases hq]
    exact Nat.zero_le _
  rcases hc : c1At d program H with _ | c1
  · rw [PcsUse.Chain.card_filter_false fun e ⟨_, c, _, hc', _⟩ ↦ by rw [hc] at hc'; cases hc']
    exact Nat.zero_le _
  have e' : Finset.univ.filter (tB d program H m) = Finset.univ.filter fun e ↦
      chalOf e ∈ Pi2.Complete.Alg.tBad (Security.Recursion.circuitAt d c1) (chalOfState (p.1.take 32)) :=
    Finset.filter_congr fun e _ ↦ ⟨fun ⟨q, c, hq, hc', h⟩ ↦ by
      rw [hp] at hq; rw [hc] at hc'
      obtain rfl := Option.some.inj hq
      obtain rfl := Option.some.inj hc'
      exact h, fun h ↦ ⟨p, c1, hp, hc, h⟩⟩
  rw [e']
  have h := (card_chal_mem_le
    (Pi2.Complete.Alg.tBad (Security.Recursion.circuitAt d c1) (chalOfState (p.1.take 32)))).trans
      (Nat.mul_le_mul_right (2 ^ 128) (Pi2.Complete.Alg.card_tBad _ _))
  convert h using 2

open Classical in
theorem card_leafB_le (H : Evals) (m : Bytes) : (Finset.univ.filter (leafB d program H m)).card ≤ 2 ^ 64 * 2 ^ 64 := by
  set L := Pi2.Sound.leafHeads (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) with hL
  calc (Finset.univ.filter (leafB d program H m)).card
        ≤ (Finset.univ.filter fun e : Digest320 ↦ ∃ s ∈ {s | s ∈ L}, stateOf e = s).card :=
        PcsUse.Chain.card_filter_mono (p := leafB d program H m) fun e he ↦ ⟨stateOf e, he, rfl⟩
    _ ≤ L.length * 2 ^ 64 := by
          have hset : {s | s ∈ L} = (L.toFinset : Set Bytes) := by
            ext s
            simp
          refine PcsUse.Chain.card_exists_le _ L.finite_toSet ?_ _ fun s ↦ by
            convert PcsUse.Chain.card_stateOf_eq_le s
          rw [hset, Set.ncard_coe_finset]
          exact List.toFinset_card_le _
    _ ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ (Pi2.Sound.length_leafHeads_le _ _)

open Classical in
/-- **At most `2^157 + (2 |H| + 1) · 2^64` bad answers**, the degenerate `α`s at most `2^26`. -/
theorem card_rBad_le (hA : ∀ s, (Pi2.Complete.alphaBad (Security.Recursion.circuitAt d s)).card ≤ 2 ^ 26)
    (H : Evals) (m : Bytes) :
    Fintype.card {e // rBad d program H m e} ≤ 2 ^ 157 + (2 * H.length + 1) * 2 ^ 64 := by
  have e : Finset.univ.filter (rBad d program H m) = Finset.univ.filter fun e ↦
      alphaB d program H m e ∨ tB d program H m e ∨ leafB d program H m e ∨ stateBad H m e ∨
        PcsUse.keccakBad H m e :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  have hst := PcsUse.Chain.card_stateBad_le H m
  have hk := PcsUse.card_keccakBad_le H m
  rw [Fintype.card_subtype] at hk
  have h4 := (PcsUse.Chain.card_filter_or (stateBad H m) (PcsUse.keccakBad H m)).trans (add_le_add hst hk)
  have h3 := (PcsUse.Chain.card_filter_or (leafB d program H m) _).trans
    (add_le_add (card_leafB_le d program H m) h4)
  have h2 := (PcsUse.Chain.card_filter_or (tB d program H m) _).trans (add_le_add (card_tB_le d program H m) h3)
  have h1 := (PcsUse.Chain.card_filter_or (alphaB d program H m) _).trans
    (add_le_add (card_alphaB_le d program hA H m) h2)
  refine h1.trans ?_
  nlinarith

end Recursion.Complete

end
