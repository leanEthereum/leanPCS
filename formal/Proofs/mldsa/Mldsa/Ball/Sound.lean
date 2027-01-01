-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ball.Select
public import Mldsa.Ball.Steps
import LeanPcs.Field

/-!
# The SampleInBall circuit computes FIPS 204's SampleInBall

For every 1088-bit stream `s` (the first block of `SHAKE256(c̃)`) and every choice of the steps' free bits `jb`
(`ballC_sound`): if the circuit's constraints hold (`Sat s jb`: the register's bit 8 is `1` at the end and each step's
repacked `j` is `selected[t]`), FIPS 204's SampleInBall on the stream's first 136 bytes finishes
(`sampleInBall s = some c`) and the circuit's `c` is `enc ∘ c` at every position.

No free choice changes `c`: `i_8 = 1` forces 60 accepted bytes (so no `selected[t]` is left `0`, and none is selected
twice, `Mldsa.Ball.Select`), and `pack` is injective on 8 bits (`K.ofBits_injOn` through `gPackFrom_bitF`), so `jb t`
spells the `t`-th accepted byte.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Ball

open Spec.Field Mldsa.Bits

/-- FIPS's picks are the scan's, all 60 of them, when the scan accepts 60 bytes. -/
theorem picks_of_scan (s : Nat → Bool) (h60 : ((streamBytes s).foldl scanStep []).length = 60) :
    picks 60 196 (streamBytes s) = some ((streamBytes s).foldl scanStep []) := by
  have hsc := scan_picks (streamBytes s) [] 60 rfl
  simp only [List.length_nil, Nat.add_zero, List.nil_append] at hsc
  cases hp : picks 60 196 (streamBytes s) with
  | none => have := hsc.2 hp; omega
  | some js => rw [hsc.1 js hp]

/-- There are 60 picks, and the `t`-th is at most `196 + t`. -/
theorem picks_facts {s : Nat → Bool} {js : List Nat} (h : picks 60 196 (streamBytes s) = some js) :
    js.length = 60 ∧ ∀ t < 60, js.getD t 0 ≤ 196 + t := by
  have hl := picks_length h
  refine ⟨hl, fun t ht ↦ ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact picks_le h t (by omega)

/-- **Soundness**: constraints that hold give FIPS 204's SampleInBall, finishing within the block, and the circuit's
`c` is its `c` as `K` values. -/
theorem ballC_sound (s : Nat → Bool) (jb : Nat → Nat → Bool) (h : Sat s jb) :
    ∃ c, sampleInBall s = some c ∧ ∀ k, ballC s jb k = enc (c k) := by
  obtain ⟨hlen, hi, -, hsel⟩ := selPhase_inv s
  have h60 : ((streamBytes s).foldl scanStep []).length = 60 := by
    have h8 := h.1
    rw [hi 8 (by omega), bit8' _ hlen] at h8
    have := of_decide_eq_true ((bitF_inj (b := true)).1 h8)
    omega
  have hp := picks_of_scan s h60
  obtain ⟨-, hle⟩ := picks_facts hp
  have hjb : ∀ t < 60, bitsFrom (jb t) 0 8 = ((streamBytes s).foldl scanStep []).getD t 0 := fun t ht ↦ by
    have hpk := h.2 t ht
    rw [hsel t, ite_eq_left (show t < ((streamBytes s).foldl scanStep []).length by omega),
      gPackFrom_bitF _ 0 8 le_rfl] at hpk
    have := bitsFrom_lt (jb t) 0 8
    have := hle t ht
    exact K.ofBits_injOn (show _ < 2 ^ 64 by omega) (show _ < 2 ^ 64 by omega) hpk
  refine ⟨applyPicks s 196 (fun _ ↦ 0) ((streamBytes s).foldl scanStep []), ?_, fun k ↦ ?_⟩
  · rw [sampleInBall, fipsLoop_eq, hp]
    rfl
  · rw [applyPicks_eq, h60]
    exact (stepsAfter_eq s jb _ hle hjb 60 le_rfl).1 k

/-- FIPS's updates keep `c` in `{−1, 0, 1}`. -/
theorem applyPicks_values (s : Nat → Bool) (js : List Nat) (i : Nat) (c : Nat → Int)
    (hc : ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) :
    ∀ k, applyPicks s i c js k = -1 ∨ applyPicks s i c js k = 0 ∨ applyPicks s i c js k = 1 := by
  induction js generalizing i c with
  | nil => exact hc
  | cons j js ih =>
    refine ih (i + 1) _ (fun k ↦ ?_)
    simp only [fipsStep, Function.update_apply]
    split
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · split
      · exact hc j
      · exact hc k

/-- SampleInBall's coefficients are in `{−1, 0, 1}`. -/
theorem sampleInBall_values {s : Nat → Bool} {c : Nat → Int} (h : sampleInBall s = some c) :
    ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1 := by
  rw [sampleInBall, fipsLoop_eq] at h
  obtain ⟨js, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact applyPicks_values s js 196 _ (fun _ ↦ Or.inr (Or.inl rfl))

end Mldsa.Ball
