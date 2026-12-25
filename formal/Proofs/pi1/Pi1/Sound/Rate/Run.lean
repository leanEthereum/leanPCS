-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from `Proofs/pcs/PcsUse/Sponge.lean`
-- (`mem_simEvals_of_run`, `answersOf_of_run`, `always_recorded_keccak256With`) and
-- `Proofs/lean_vm/LeanVM/Pcs/RpmCalls.lean` (`pcsHashWith_lanePerm`, `pcsHashWith_eq_kit`), for the whole rate.
module

public import Pi1.Sound.Rate.Unique
public import Pi1.Sound.Rate.Defs
public import PcsUse.Sponge
import PcsUse.Basic

/-!
# A wide draw computed in a game reads its transcript's rate answer

π1's wide draw hashes the channel's absorbed bytes `x` with Keccak-256 and reads the whole rate after the last
permutation (`Spec.Pi1.keccak256RateWith`). Computed in a game over the model's `π`, it is the sponge run of
`x ++ [0x01]`'s padding in the game's transcript (`always_recorded_keccak256RateWith`), its result the 136 bytes of
the run's end rate (`rateBytes_state_symm`: the digest part, then the rest). That run's end rate is the transcript's
rate answer of `x ++ [0x01]` unless the transcript has a capacity-bad step (`rateAnswersOf_of_run`, under
`¬ PcsUse.CapBad`, bounded by `PcsUse.capBad_le`). So the draw's challenges are `chalAtRate` of the rate answer
(`challengeAt_rateOf`).
-/

@[expose] public section

namespace Pi1.Sound.Rate

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.RpmVcv LeanPcs
open PcsUse (SimSt SpSt SpQuery SimLog RunIn FwdIn Always)
open Security.Frame (recorded)

/-! ## The run's rate is the answer -/

/-- **A sponge run of a message's padding in a transcript is a rate evaluation of it**: the rate block of the run's
end, unless the transcript has a capacity-bad step. -/
theorem mem_rateEvals_of_run {T : PermutationTranscript} (h : ¬ PcsUse.CapBad T) {m : Bytes} {t : SpSt}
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
theorem rateAnswersOf_of_run {T : PermutationTranscript} (h : ¬ PcsUse.CapBad T) {m : Bytes} {t : SpSt}
    (hrun : RunIn (FwdIn T) pcsKit.iv (pcsKit.pad.pad m) t) : rateAnswersOf T m = some t.1 :=
  rateAnswersOf_of_mem (mem_rateEvals_of_run h hrun)

/-! ## Keccak-256's state is the kit's sponge -/

section Sponge

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **Keccak-256's state over a permutation of the lanes** is `common`'s sponge of the padding
`Common.padding320` of `x ++ [0x01]`, read back on lanes. -/
theorem keccakStateWith_lanePerm (π₀ : Common.KState → m Common.KState) (x : Bytes) :
    Spec.keccakStateWith (lanePerm π₀) x =
      (fun y ↦ KState.ofRpm (Common.stateRegroup.symm y)) <$>
        Common.absorbAll (fun y ↦ Common.stateRegroup <$> π₀ (Common.stateRegroup.symm y))
          Common.KState320.zero (Common.padding320.pad (x ++ [keccakTag])) := by
  have h := absorbSuffixWith_lanePerm π₀ keccakTag (x.length / rate) (Vector.replicate 25 0) x rfl
  have e1 : Spec.keccakStateWith (lanePerm π₀) x =
      absorbSuffixWith keccakTag (lanePerm π₀) (x.length / rate) (Vector.replicate 25 0) x :=
    absorbWith_eq_absorbSuffixWith _ _ _ _
  rw [e1, h, toRpm_zero, Common.padding320_pad, Common.tagPadBytes,
    Common.tagSplit_concat (t := keccakTag) (by decide), ← Common.stateRegroup_zero,
    Common.absorbAll_mapRate Common.regroup Common.regroup_rxor π₀, Functor.map_map]
  simp only [Equiv.symm_apply_apply]

/-- **Keccak-256's state over a permutation is the kit's sponge** of `x ++ [0x01]`, read back on lanes. -/
theorem keccakStateWith_eq_kit (π : KeccakState → m KeccakState) (x : Bytes) :
    Spec.keccakStateWith π x = pcsKit.state.symm <$>
      Common.absorbAll (fun y ↦ pcsKit.state <$> π (pcsKit.state.symm y)) pcsKit.iv
        (pcsKit.pad.pad (x ++ [keccakTag])) := by
  have hπ : π = lanePerm (fun y ↦ KState.toRpm <$> π (KState.ofRpm y)) := by
    funext s
    simp only [lanePerm, Functor.map_map, ofRpm_toRpm, id_map']
  conv_lhs => rw [hπ]
  rw [keccakStateWith_lanePerm]
  simp only [Functor.map_map]
  rfl

end Sponge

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
  have hmap : (List.range 17).map (Keccak.lane s) = s.toList.take 17 := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, List.getElem_take, Vector.getElem_toList,
      lane_eq_getElem s i (by omega)]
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
  have hs : pcsKit.state.symm t = KState.ofRpm (Common.stateRegroup.symm t) := rfl
  have hy := toBytes_toRpm (KState.ofRpm (Common.stateRegroup.symm t))
  rw [toRpm_ofRpm] at hy
  rw [hs, rateBytes_eq_take, ← lanesBytes, ← hy, Common.KState.toBytes, List.take_left' (by simp)]
  exact toList_regroup_symm t.1

/-! ## A wide draw computed in a game -/

/-- **Keccak-256's state computed in a game over the model's `π` is a sponge run of its transcript**: the run of its
input with the suffix byte `0x01`, its result the run's end on lanes. -/
theorem always_recorded_keccakStateWith (x : Bytes) :
    Always (recorded (Spec.keccakStateWith Rpm.queryPermutation x)) fun p ↦
      ∃ t, RunIn (FwdIn (commitQueries p.2)) pcsKit.iv (pcsKit.pad.pad (x ++ [keccakTag])) t ∧
        p.1 = pcsKit.state.symm t := by
  rw [keccakStateWith_eq_kit, PcsUse.recorded_map]
  exact PcsUse.always_map ((PcsUse.always_recorded_absorbAll _ _).mono fun p hp ↦ ⟨p.1, hp, rfl⟩)

/-- **Keccak-256's rate computed in a game over the model's `π` is a sponge run of its transcript**
(`Spec.Pi1.keccak256RateWith`): the run of its input with the suffix byte `0x01`, its result the 136 bytes of the
run's end rate block. -/
theorem always_recorded_keccak256RateWith (x : Bytes) :
    Always (recorded (Spec.Pi1.keccak256RateWith Rpm.queryPermutation x)) fun p ↦
      ∃ t, RunIn (FwdIn (commitQueries p.2)) pcsKit.iv (pcsKit.pad.pad (x ++ [keccakTag])) t ∧
        p.1 = rateOf t.1 := by
  rw [Spec.Pi1.keccak256RateWith, PcsUse.recorded_map]
  exact PcsUse.always_map ((always_recorded_keccakStateWith x).mono fun p ⟨t, ht, he⟩ ↦
    ⟨t, ht, by rw [he, rateBytes_state_symm]⟩)

/-- **A wide draw's challenge is read off the rate block** (`Spec.Pi1.challengeAt`). -/
theorem challengeAt_rateOf (t : SpSt) (k : ℕ) :
    Spec.Pi1.challengeAt (Spec.rateBytes (pcsKit.state.symm t)) k = chalAtRate t.1 k := by
  rw [rateBytes_state_symm]
  rfl

end Pi1.Sound.Rate

/-- info: 'Pi1.Sound.Rate.rateAnswersOf_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.rateAnswersOf_of_run

/-- info: 'Pi1.Sound.Rate.keccakStateWith_eq_kit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.keccakStateWith_eq_kit

/-- info: 'Pi1.Sound.Rate.rateBytes_state_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.rateBytes_state_symm

/-- info: 'Pi1.Sound.Rate.always_recorded_keccak256RateWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.always_recorded_keccak256RateWith

end
