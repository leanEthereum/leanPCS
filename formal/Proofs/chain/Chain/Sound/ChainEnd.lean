module

public import Chain.Sound.ChainMain
public import Pi2.Sound.ChainEnd

/-!
# The chain's bound on a target

This file generalizes `Pi2.Sound.ChainEnd` to a target. At circuits of `2^(foldLogN T.fold)` positions, a challenge
of π2's verifier's chain falls in its bad set with probability at most `chainBound Q` (`needsChain`).
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

open Security

namespace Chain.Target

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Piop Pi2.Sound
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Chain PcsUse.Rate
open PcsUse.Chain (ncard_mono ncard_or_le ncard_exists_mem_le cost_bind cost_map)
open LeanVM (PermutationTranscript)
open Security.Pi1 (Budget FrameAdversary)

variable {T : Target}

open Classical in
/-- Round `j`'s bad answers of a message. The walk, the first setup commitment and the label are the message's, and
the words are a union over the candidates. -/
theorem card_badAt2_le {j : ℕ} (hj : j < roundCount T.fold) (H : RateEvals) (m : Bytes) :
    (Finset.univ.filter (T.BadAt2 j H m)).card ≤
      ((List.range (j + 1)).map listB).prod * (roundB j * 2 ^ 896) := by
  rcases hw : walk H j m.dropLast with _ | ⟨lab, prev⟩
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ⟨_, lab', prev', hw', _⟩ ↦ by
      rw [hw] at hw'; cases hw')]
    exact Nat.zero_le _
  rcases hc : T.c1Of (LeanPcs.Protocol.Rpm.lookupEval (digests H)) with _ | c1
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ⟨_, _, _, _, c1', hc', _⟩ ↦ by
      rw [hc] at hc'; cases hc')]
    exact Nat.zero_le _
  rcases hP : labelInput T.fold lab with _ | P
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ⟨_, lab', prev', hw', _, _, P', hP', _⟩ ↦ by
      rw [hw] at hw'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw')
      rw [hP] at hP'; cases hP')]
    exact Nat.zero_le _
  have hlen : (prev.map Prod.fst ++ [m.dropLast]).length = j + 1 := by
    rw [List.length_append, List.length_map, length_walk hw]
    rfl
  refine (Finset.card_le_card fun a ha ↦ ?_).trans (hlen ▸ card_forall₂_le _ _
    (forall₂_choiceList (chainSpec T.fold) (listBound T.fold) H _)
    (fun ws a ↦ roundBad T.fold badSets (T.instOf c1) (statementWords P)
      (Pi2.Sound.streamOf (prev.map Prod.fst ++ [m.dropLast])) (prev.map fun p : Bytes × RateAns ↦ rateOf p.2)
      (wordsAs _ (ws.getD 0 none)) (wordsAs _ (ws.getD 1 none)) j (chalsOf (chalCount j) a))
    fun ws ↦ card_rate_roundBad_le _ _ _ _ _ _ hj)
  obtain ⟨_, lab', prev', hw', c1', hc', P', hP', ws, hws, hrb⟩ := (Finset.mem_filter.mp ha).2
  rw [hw] at hw'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw')
  rw [hc] at hc'
  cases hc'
  rw [hP] at hP'
  cases hP'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ws, hws, hrb⟩

open Classical in
/-- The chain's bad answers of a message. -/
theorem card_chainBad2_le (H : RateEvals) (m : Bytes) :
    (Finset.univ.filter (T.chainBad2 H m)).card ≤
      chainSum listB (fun j ↦ roundB j * 2 ^ 896) (roundCount T.fold) := by
  calc _ ≤ ((Finset.range (roundCount T.fold)).biUnion fun j ↦
        Finset.univ.filter (T.BadAt2 j H m)).card :=
        Finset.card_le_card fun a ha ↦ by
          obtain ⟨j, hj, hb⟩ := (Finset.mem_filter.mp ha).2
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    _ ≤ ∑ j ∈ Finset.range (roundCount T.fold), (Finset.univ.filter (T.BadAt2 j H m)).card :=
        Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun j hj ↦ card_badAt2_le (Finset.mem_range.mp hj) H m

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- A message's bad rate answers are at most `chainB`. -/
theorem ncard_allBad2_le (H : RateEvals) (m : Bytes) :
    {a | T.allBad2 H m a}.ncard ≤ chainB T.fold H.length := by
  have h1 : {a | T.chainBad2 H m a}.ncard ≤ (2 ^ 29 + 2 ^ 14) * 2 ^ 896 := by
    classical
    have := card_chainBad2_le (T := T) H m
    rw [chainSum_mul] at this
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ] at this
    exact this.trans (Nat.mul_le_mul_right _ (chainSum_le T.fold))
  have h2 : {a | allBad (chainSpec T.fold) (rTriv T.fold) H m a}.ncard ≤
      (2 * H.length + 1) * 2 ^ 768 + (H.length + 1) * roundCount T.fold * 2 ^ 768 := by
    have := ncard_allBad_le (chainSpec T.fold) (rTriv T.fold) (listBound T.fold) (B := fun _ ↦ 0)
      (fun j _ s p mm _ ↦ by simp [rTriv]) H m
    simpa [chainSum, chainSpec] using this
  have h3 : {a | T.fixedBad H m a}.ncard ≤ 2 ^ 64 * 2 ^ 768 := by
    refine (ncard_mono fun a ha ↦ ⟨_, ha.2, rfl⟩).trans ((ncard_exists_mem_le (fun x a ↦ stateOfA a = x)
      ncard_stateOfA_eq_le _).trans (Nat.mul_le_mul_right _ (length_leafHeads_le _ _)))
  have e1 := ncard_or_le (T.chainBad2 H m) fun a ↦
    allBad (chainSpec T.fold) (rTriv T.fold) H m a ∨ T.fixedBad H m a
  have e2 := ncard_or_le (allBad (chainSpec T.fold) (rTriv T.fold) H m) (T.fixedBad H m)
  change {a | T.chainBad2 H m a ∨ allBad (chainSpec T.fold) (rTriv T.fold) H m a ∨
    T.fixedBad H m a}.ncard ≤ _
  unfold chainB
  omega

theorem experimentV_cost {a : FrameAdversary} {Q : ℕ} (hb : Budget a Q) :
    (T.experimentV a).QueryCostAtMost Security.Rpm.permutationCallCost (2 ^ 41 + Q + 2 ^ 6) := by
  unfold experimentV
  refine cost_bind (PcsUse.queryCostAtMost_recorded (setupAdv_cost hb)) fun z ↦ ?_
  obtain ⟨⟨s, attempt⟩, log⟩ := z
  rcases s with _ | st
  · exact trivial
  · refine cost_map _ ?_
    unfold chainF
    split
    · exact cost_map _ (reduceF_cost T.fold _ _)
    · exact trivial

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
open Classical in
/-- At circuits of `2^(foldLogN T.fold)` positions, the chain's challenges miss their bad sets, except with
probability `chainBound Q`. -/
theorem needsChain (hN : ∀ root, (T.circuitAt root).logN = foldLogN T.fold) : T.NeedsChain badSets := by
  intro a Q hb hQ
  refine (T.Pr_chainHit_le a).trans ?_
  rw [PcsUse.Pr_run_recorded]
  have hc := experimentV_cost (T := T) hb
  refine (PcsUse.Pr_run_le_of_always (T.always_experimentV a (always_honestCommitment_facts _ _))
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨
      (FreshRateBad T.allBad2 (LeanPcs.commitQueries p.2) ∨
        PcsUse.FreshBad PcsUse.stableBad (LeanPcs.commitQueries p.2))) fun p hp h ↦ ?_).trans ?_
  · obtain ⟨Lv, hL, hset, hver⟩ := hp
    rw [hL]
    have hcb := chainHitV_bad hN (fun st hst ↦ by
      obtain ⟨L1, L2, hl, hP⟩ := hset st hst
      exact ⟨L1, L2, hl, hP st.fixed rfl⟩) hver h
    rcases hcb with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · have h1 := freshRate_le _ hc T.allBad2 (b := chainB T.fold (2 ^ 41 + Q + 2 ^ 6)) fun H m hH ↦ by
      rw [Fintype.card_eq_nat_card]
      refine ((Nat.card_coe_set_eq {a | T.allBad2 H m a}).trans_le (ncard_allBad2_le H m)).trans ?_
      have := hH.le
      unfold chainB
      gcongr
    have h2 := PcsUse.fresh_le _ hc PcsUse.stableBad (b := 3 * (2 ^ 41 + Q + 2 ^ 6)) fun L m hL ↦
      (PcsUse.card_stableBad_le L m).trans (Nat.mul_le_mul_left 3 hL.le)
    refine (PcsUse.Pr_run_or_le _ _ _).trans (add_le_add (PcsUse.capBad_le _ hc)
      ((PcsUse.Pr_run_or_le _ _ _).trans (add_le_add h1 h2))) |>.trans (chain_arith T.fold rfl)

end Chain.Target

end
