-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Circuit.Sim
public import Membership.F0.Chi.BridgeKeccak
public import LeanPCS.Spec.Mldsa.Circuit.Keccak

open LeanPCS

@[expose] public section

/-!
# SHAKE256 on wires: the Statement's gadget and `Mldsa.Shake`'s build the same rows

`Spec.Mldsa.Circuit.Gb.shake256` (its assertion, then a `for` loop over the padded message's blocks, each XORed into
the state bit by bit in place, then Keccak-f[1600]) against `Mldsa.Shake.Gb.shake256` (a fold over the blocks,
`Gb.absorb` a `mapM` over the rate's bits, then membership's `Builder.keccakF`; Keccak-f by membership's simulation,
`GatesSim.keccakF` at `gatesSim`): `sim_shake256`, for every message and output length, the same rows in the same
order and the same output wires (read by `srcTr`). So `Mldsa.Shake`'s theorems on what SHAKE256's rows compute
(`spec_shake256`, `spec_ctilde`, `spec_stream`, `spec_msg`) apply to the Statement's rows.
-/

namespace Mldsa.Circuit

open Membership.F0
open Membership.F0.ChiBridge (srcTr Ow ow_init forIn_range getD_map_srcTr Sim sim_fill sim_forIn_foldlM)
open LeanPCS.Spec.Membership.Build (WireState)
open LeanPCS.Spec.Mldsa.Circuit (GbM)

namespace QG

open Spec.Membership
open LeanPCS.Spec.Mldsa.Circuit.Gb (xor require keccakF shakePad shakeRate)

/-- One block absorbed: its `1088` bits XORed into the state in place. -/
def absorbG (padded : Array Src) (k : Nat) (state : WireState) : GbM WireState :=
  forIn [:shakeRate] state fun b r => do
    let v ← xor (r.getD b .zero) (padded.getD (k * shakeRate + b) .zero)
    pure (ForInStep.yield (r.set! b v))

/-- `shake256`, its loops named. -/
def shakeG (message : Array Src) (outBits : Nat) : GbM (Array Src) := do
  require (message.size % 8 == 0 && outBits ≤ shakeRate)
  let state ← forIn [:(shakePad message).size / shakeRate] (Array.replicate 1600 Src.zero) fun k state => do
    let state ← absorbG (shakePad message) k state
    let state ← keccakF state
    pure (ForInStep.yield state)
  pure ((Array.range outBits).map fun b => state.getD b .zero)

end QG

theorem shake256_eq (message : Array Spec.Membership.Src) (outBits : ℕ) :
    Spec.Mldsa.Circuit.Gb.shake256 message outBits = QG.shakeG message outBits := by
  rfl

/-- The padded message's size. -/
theorem shakePad_size (m : Array Spec.Membership.Src) :
    (Spec.Mldsa.Circuit.Gb.shakePad m).size = 1088 * Mldsa.Shake.Gb.blocks m.size := by
  simp only [Spec.Mldsa.Circuit.Gb.shakePad, Array.size_ofFn, Spec.Mldsa.Circuit.Gb.shakeRate,
    Mldsa.Shake.Gb.blocks, Mldsa.Shake.Gb.rateBits]
  ring

/-- The padded message read by `srcTr` is `padSrc` of the message read by `srcTr`, within its blocks. -/
theorem padSrc_map (m : Array Spec.Membership.Src) (j : ℕ) (hj : j < 1088 * Mldsa.Shake.Gb.blocks m.size) :
    Mldsa.Shake.Gb.padSrc (m.map srcTr) j = srcTr ((Spec.Mldsa.Circuit.Gb.shakePad m).getD j .zero) := by
  unfold Mldsa.Shake.Gb.padSrc Spec.Mldsa.Circuit.Gb.shakePad
  simp only [Array.size_map, Mldsa.Shake.Gb.blocks, Mldsa.Shake.Gb.rateBits, Spec.Mldsa.Circuit.Gb.shakeRate,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, Array.getElem?_map]
  simp only [Mldsa.Shake.Gb.blocks, Mldsa.Shake.Gb.rateBits] at hj
  split_ifs <;> first
    | (cases m[j]? <;> rfl)
    | omega
    | simp_all

/-- **One block**: absorbing it in place, then Keccak-f, is `Mldsa.Shake.Gb.block`. -/
theorem sim_block (m : Array Spec.Membership.Src) (k : ℕ) (hk : k < Mldsa.Shake.Gb.blocks m.size) (s : WireState)
    (hs : s.size = 1600) :
    SimG (do
        let state ← QG.absorbG (Spec.Mldsa.Circuit.Gb.shakePad m) k s
        Spec.Mldsa.Circuit.Gb.keccakF state)
      (Mldsa.Shake.Gb.block (m.map srcTr) (s.map srcTr) k)
      (fun s' t' => t' = s'.map srcTr ∧ s'.size = 1600) := by
  unfold Mldsa.Shake.Gb.block Mldsa.Shake.Gb.absorb QG.absorbG
  have hr : Mldsa.Shake.Gb.rateBits = 1088 := rfl
  simp only [show Spec.Mldsa.Circuit.Gb.shakeRate = Mldsa.Shake.Gb.rateBits from rfl, bind_assoc, pure_bind]
  refine (sim_fill Mldsa.Shake.Gb.rateBits s 0 (by omega) (fun b => b) (fun b => by omega) _ _
    ?_ [] rfl s (ow_init s)).bind fun s' rate h => ?_
  · intro b hb acc r hlen hrow
    have hrs : r.getD b .zero = s.getD b .zero := hrow.getD (by omega)
    rw [hrs, getD_map_srcTr, padSrc_map _ _ (by
      have : k + 1 ≤ Mldsa.Shake.Gb.blocks m.size := hk
      rw [hr] at hb ⊢; nlinarith), Nat.mul_comm Mldsa.Shake.Gb.rateBits k]
    exact gatesSim.xor _ _
  · obtain ⟨hw, hl⟩ := h
    simp only [List.nil_append] at hw
    have hsz : s'.size = 1600 := by rw [hw.size (by omega), hs]
    have hst : ((List.range 1600).map fun j =>
        if j < Mldsa.Shake.Gb.rateBits then rate.toArray.getD j .zero else (s.map srcTr).getD j .zero).toArray =
        s'.map srcTr := by
      unfold Ow at hw
      apply Array.toList_inj.mp
      rw [Array.toList_map, hw]
      apply List.ext_getElem (by simp [hl, hs, hr])
      intro j h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, hr]
      by_cases hj : j < 1088
      · rw [ite_eq_left hj, List.getElem_append_left (by omega)]
        simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show j < rate.length by omega)]
      · rw [ite_eq_right hj, List.getElem_append_right (by omega), List.getElem_map, List.getElem_drop,
          getD_map_srcTr, Array.getElem_toList, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by omega), Option.getD_some]
        congr 2
        omega
    rw [hst]
    exact gatesSim.keccakF s' hsz

/-- **SHAKE256 on wires**: the Statement's `shake256` and `Mldsa.Shake.Gb.shake256` make the same rows and return
the same wires. -/
theorem sim_shake256 (m : Array Spec.Membership.Src) (outBits : ℕ) :
    SimG (Spec.Mldsa.Circuit.Gb.shake256 m outBits) (Mldsa.Shake.Gb.shake256 (m.map srcTr) outBits)
      (fun o c => c = o.map srcTr) := by
  rw [shake256_eq]
  unfold QG.shakeG Mldsa.Shake.Gb.shake256
  rw [← pure_bind () (fun _ => (List.range _).foldlM _ _ >>= _)]
  refine (sim_require _).bind fun _ _ _ => ?_
  rw [forIn_range, shakePad_size, show 1088 * Mldsa.Shake.Gb.blocks m.size / Spec.Mldsa.Circuit.Gb.shakeRate =
    Mldsa.Shake.Gb.blocks m.size by simp [Spec.Mldsa.Circuit.Gb.shakeRate]]
  simp only [Array.size_map]
  refine Sim.bind (R := fun s t => t = s.map srcTr ∧ s.size = 1600) ?_ fun s t hst => Sim.pure ?_
  · refine sim_forIn_foldlM _ _ _ (fun s t => t = s.map srcTr ∧ s.size = 1600)
      (Array.replicate 1600 Spec.Membership.Src.zero) Mldsa.Shake.Gb.zeroState
      ⟨by simp [Mldsa.Shake.Gb.zeroState], by simp⟩ fun k hk s t hst => ?_
    obtain ⟨rfl, hs⟩ := hst
    rw [← bind_assoc, ← bind_pure (Mldsa.Shake.Gb.block _ _ _)]
    exact (sim_block m k (List.mem_range.mp hk) s hs).bind fun s' t' h => Sim.pure ⟨s', rfl, h⟩
  · obtain ⟨rfl, hs⟩ := hst
    apply Array.ext (by simp)
    intro j h1 h2
    simp only [List.size_toArray, List.length_map, List.length_range] at h1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Array.getElem_map,
      Array.getElem_range, getD_map_srcTr]

end Mldsa.Circuit

end
