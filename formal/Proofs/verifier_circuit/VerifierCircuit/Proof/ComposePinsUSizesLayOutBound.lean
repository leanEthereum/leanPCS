module

public import Spec.VerifierCircuit.Universal.Multilinear
import VerifierCircuit.Proof.ComposePinsUSizesOneHot
import VerifierCircuit.Proof.FinishHeight

/-! # The bound of a total of the stacking

`logSize` checks that the total less one fits in the bits up to the log of the capped largest total. With the floor and
the stack log below 64, that log is at most 63, so the total is at most `2^63`. The source lists of the stack and of the
bus are shorter than the order `2^64 - 1` of `x`.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private theorem exponentBits_lt {power : Val} {exponent start stop : Nat} {s t : Builder} {bits : List Val}
    (run : (exponentBits power exponent start stop).run s = some (bits,t)) : exponent < 2 ^ stop := by
  unfold exponentBits at run
  obtain ⟨_,_,_,run⟩ := build_bind run
  split at run
  · obtain ⟨_,_,_,run⟩ := build_bind run
    obtain ⟨_,_,g,_⟩ := build_bind run
    exact (guard_run g).1.1
  · obtain ⟨_,_,h,_⟩ := build_bind run
    unfold Universal.hints at h
    obtain ⟨_,_,g,_⟩ := build_bind h
    exact (guard_run g).1.1

/-- The guard of `logSize` bounds the total of the values by the capped largest total. -/
theorem logSize_value_le {total : Total} {floor stackLog : Nat} {s t : Builder} {r : OneHot × List Val}
    (run : (logSize { total with high := min total.high (2 ^ stackLog) } floor).run s = some (r,t))
    (hf : floor < 64) (hs : stackLog < 64) : total.value ≤ 2 ^ 63 := by
  unfold logSize at run
  dsimp only at run
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,h,_⟩ := build_bind run
  have lt := exponentBits_lt h
  have high : max floor (log2Ceil (min total.high (2 ^ stackLog))) ≤ 63 := by
    have := (log2Ceil_le (min total.high (2 ^ stackLog)) stackLog).mpr (Nat.min_le_right _ _)
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) high
  omega

/-- The stacked columns are fewer than the order of `x`. -/
theorem columnKappaSources_length (L : Nat) : (columnKappaSources L).length < 2 ^ 64 - 1 := by
  simp only [columnKappaSources,List.length_map,List.length_zipIdx,List.length_append,List.length_cons,
    List.length_nil,List.length_flatMap,List.length_replicate]
  decide +kernel

/-- The bus blocks are fewer than the order of `x`. A table has at most one count block for each column. -/
theorem blockKappaSources_length (L : Nat) : (blockKappaSources L).length < 2 ^ 64 - 1 := by
  have le : ∀ ts : List LeanVM.Protocol.Verifier.Table, (ts.map fun t => t.countColumns.length).sum ≤ (ts.map
                                                                                                        LeanVM.Protocol.Verifier.Table.width).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      refine Nat.add_le_add ?_ ih
      simp only [LeanVM.Protocol.Verifier.Table.countColumns,LeanVM.Protocol.Verifier.Table.width,List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have sums : (LeanVM.Protocol.Verifier.tables.map fun t => t.flushes.push.length).sum +
                                                             (LeanVM.Protocol.Verifier.tables.map fun t =>
                                                                                                       t.flushes.pull.length).sum + (LeanVM.Protocol.Verifier.tables.map LeanVM.Protocol.Verifier.Table.width).sum < 2 ^ 63 := by decide +kernel
  have := le LeanVM.Protocol.Verifier.tables
  simp only [blockKappaSources,List.length_append,List.length_cons,List.length_nil,List.length_flatMap,
    List.length_replicate]
  omega

end VerifierCircuit.Proof.Pins.Front
