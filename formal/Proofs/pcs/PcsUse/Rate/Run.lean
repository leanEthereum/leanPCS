-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Moved here from `Pi1/Sound/Rate` (π1's, now
-- every chain's wide draws). Adapted from `Proofs/pcs/PcsUse/Sponge.lean`
-- (`mem_simEvals_of_run`, `answersOf_of_run`, `always_recorded_pcsHashWith`) and
-- `LeanPcs.RpmCalls` (`pcsHashWith_lanePerm`, `pcsHashWith_eq_kit`), for the whole rate.
module

public import PcsUse.Rate.Unique
public import PcsUse.Rate.Defs
public import PcsUse.Sponge
public import PcsUse.TranscriptChain
import PcsUse.Basic

/-!
# A wide draw computed in a game reads its transcript's rate answer

A chain's draw hashes its absorbed bytes `x` with the chain's sponge and reads the whole rate after the last permutation
(`Spec.Chain.chainRateWith`). Computed in a game over the model's `π`, it is the sponge run of `x ++ [0x02]`'s padding
in the game's transcript (`always_recorded_chainRateWith`), its result the 136 bytes of the run's end rate
(`rateBytes_state_symm`: the digest part, then the rest). That run's end rate is the transcript's rate answer of
`x ++ [0x02]` unless the transcript has a capacity-bad step (`rateAnswersOf_of_run`, under `¬ PcsUse.CapBad`, bounded by
`PcsUse.capBad_le`). So the draw's challenges are `chalAtRate` of the rate answer (`challengeAt_rateOf`).
-/

@[expose] public section

open Security

namespace PcsUse.Rate

open LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanPcs.Protocol LeanVM.Protocol
  LeanPcs.Field LeanVM.Parameters
open LeanVM.Semantics (KeccakState)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
open PcsUse (SimSt SpSt SpQuery SimLog RunIn FwdIn Always)
open Security.Frame (recorded)

/-! ## The run's rate is the answer -/

/-- **A sponge run of a message's padding in a transcript is a rate evaluation of it**: the rate block of the run's
end, unless the transcript has a capacity-bad step. -/
theorem mem_rateEvals_of_run {T : LeanVM.PermutationTranscript} (h : ¬ PcsUse.CapBad T) {m : Bytes} {t : SpSt}
    (hrun : RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad m) t) : (m, t.1) ∈ rateEvals T := by
  have hc : PcsUse.CapFree (T.map pcsKit.entryTo) := not_not.mp h
  have hσ := PcsUse.replayInv_of_capFree hc
  have hch := PcsUse.chain_of_run hσ (hrun.mono fun _ hp ↦ PcsUse.edge_of_capFree hc hp) [] hσ.init
  rw [List.nil_append] at hch
  refine List.mem_filterMap.mpr ⟨_, hch, ?_⟩
  rw [(pcsKit.pad.unpad_eq_some_iff _ m).mpr rfl]
  rfl

/-- **A sponge run of a message's padding in a transcript is its rate answer**, unless the transcript has a
capacity-bad step. -/
theorem rateAnswersOf_of_run {T : LeanVM.PermutationTranscript} (h : ¬ PcsUse.CapBad T) {m : Bytes} {t : SpSt}
    (hrun : RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad m) t) : rateAnswersOf T m = some t.1 :=
  rateAnswersOf_of_mem (mem_rateEvals_of_run h hrun)

/-! ## The bytes of the rate -/

theorem take_flatMap_wordBytes : ∀ (L : List UInt64) (k : ℕ),
    (L.flatMap wordBytes).take (8 * k) = (L.take k).flatMap wordBytes
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: L, k + 1 => by
    rw [List.flatMap_cons, List.take_succ_cons, List.flatMap_cons, show 8 * (k + 1) = 8 + 8 * k by ring,
      List.take_append, wordBytes_length, List.take_of_length_le (by simp [wordBytes_length]),
      show 8 + 8 * k - 8 = 8 * k by omega, take_flatMap_wordBytes L k]

/-- The rate bytes of a state on lanes: the first 136 bytes of its lanes. -/
theorem rateBytes_eq_take (s : KeccakState) :
    Spec.rateBytes s = (s.toList.flatMap wordBytes).take 136 := by
  have hmap : (List.range 17).map (LeanVM.Semantics.Keccak.lane s) = s.toList.take 17 := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, List.getElem_take, Vector.getElem_toList,
      LeanVM.RpmVcv.lane_eq_getElem s i (by omega)]
  rw [Spec.rateBytes, show (136 : ℕ) = 8 * 17 by rfl, take_flatMap_wordBytes, ← hmap, List.flatMap_map]

/-- The two parts of a regrouped block are the block's bytes, in order. -/
theorem toList_regroup_symm (B : Common.KBlock320) :
    (Common.regroup.symm B).1.toList ++ (Common.regroup.symm B).2.toList = B.1.toList ++ B.2.toList := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.length_append, Vector.length_toList] at h1 h2
  simp only [Common.regroup, Equiv.coe_fn_symm_mk]
  by_cases ha : i < 32
  · rw [List.getElem_append_left (by simpa using ha), List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    by_cases hb : i < 40
    · rw [List.getElem_append_left (by simpa using hb)]
      simp only [Vector.getElem_toList, Vector.getElem_ofFn, Vector.length_toList,
        show i - 32 < 8 from by omega, ↓reduceDIte]
      congr 1
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [Vector.getElem_toList, Vector.getElem_ofFn, Vector.length_toList,
        show ¬ (i - 32 < 8) from by omega, ↓reduceDIte]
      congr 1

/-- **The rate bytes of the kit's state on lanes** are its rate block's (`rateOf`). -/
theorem rateBytes_state_symm (t : SpSt) : Spec.rateBytes (pcsKit.state.symm t) = rateOf t.1 := by
  have hs : pcsKit.state.symm t = LeanVM.RpmVcv.KState.ofRpm (Common.stateRegroup.symm t) := rfl
  have hy := LeanVM.RpmVcv.toBytes_toRpm (LeanVM.RpmVcv.KState.ofRpm (Common.stateRegroup.symm t))
  rw [LeanVM.RpmVcv.toRpm_ofRpm] at hy
  rw [hs, rateBytes_eq_take, ← LeanVM.RpmVcv.lanesBytes, ← hy, Common.KState.toBytes, List.take_left' (by simp)]
  exact toList_regroup_symm t.1

/-! ## A wide draw computed in a game -/

/-- **The chain's rate computed in a game over the model's `π` is a sponge run of its transcript**
(`Spec.Chain.chainRateWith`): the run of its input with the suffix byte `0x02`, its result the 136 bytes of the run's
end rate block. -/
theorem always_recorded_chainRateWith (x : Bytes) :
    Always (recorded (Spec.Chain.chainRateWith Rpm.queryPermutation x)) fun p ↦
      ∃ t, RunIn (FwdIn (commitQueries p.2)) pcsKit.iv (pcsKit.pad.pad (x ++ [chainTag])) t ∧
        p.1 = rateOf t.1 := by
  rw [Spec.Chain.chainRateWith, PcsUse.recorded_map]
  exact PcsUse.always_map ((PcsUse.TranscriptChain.always_recorded_spongeStateWith x).mono fun p ⟨t, ht, he⟩ ↦
    ⟨t, ht, by rw [he, rateBytes_state_symm]⟩)

/-- **The chain's state computed in a game over the model's `π` is a sponge run of its transcript**
(`Spec.Chain.chainStateWith`): its result the digest part of the run's end rate block. -/
theorem always_recorded_chainStateWith (x : Bytes) :
    Always (recorded (Spec.Chain.chainStateWith Rpm.queryPermutation x)) fun p ↦
      ∃ t, RunIn (FwdIn (commitQueries p.2)) pcsKit.iv (pcsKit.pad.pad (x ++ [chainTag])) t ∧
        p.1 = stateOfA t.1 := by
  rw [Spec.Chain.chainStateWith, PcsUse.recorded_map]
  exact PcsUse.always_map ((always_recorded_chainRateWith x).mono fun p ⟨t, ht, he⟩ ↦ ⟨t, ht, by rw [he]; rfl⟩)

/-- **A wide draw's challenge is read off the rate block** (`Spec.Chain.challengeAt`). -/
theorem challengeAt_rateOf (t : SpSt) (k : ℕ) :
    Spec.Chain.challengeAt (Spec.rateBytes (pcsKit.state.symm t)) k = chalAtRate t.1 k := by
  rw [rateBytes_state_symm]
  rfl

end PcsUse.Rate

end
