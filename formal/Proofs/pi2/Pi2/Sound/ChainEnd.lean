module

public import Pi2.Sound.ChainMain

/-!
# The chain's bound

**`needsChain`**: at circuits of `2^(foldLogN fold)` positions, a challenge of π2's verifier's chain falls in its bad
set (`ChainHit`) with probability at most `chainBound Q` (`NeedsChain`). The event is decided before the openings
(`Pr_chainHit_le`); in the cut experiment's transcript it is a bad step, a fresh bad rate answer or an unstable root
(`chainHitV_bad`), bounded on its `2^41 + Q + 2^6` calls by `PcsUse.capBad_le`, `Pi1.Sound.Rate.freshRate_le` and
`PcsUse.fresh_le`: a message's bad rate answers (`ncard_allBad2_le`) are the chain's (`card_chainBad2_le`: the lists
and rounds, `chainSum_le`), π1's chain's other bad answers (`ncard_allBad_le`) and the leaves' starts
(`length_leafHeads_le`).
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi2.Sound

open Spec Spec.Field Spec.Pi2 Pi2.Piop
open Pi1.Sound.Chain Pi1.Sound.Rate
open LeanPcs (PermutationTranscript)
open Security.Recursion (Setup Adversary deployments instanceAt circuitAt)

variable {fold : Fold} {d : Spec.Recursion.Deployment} {program : Spec.KeccakVm.Program}

/-! ## Counting a message's bad answers -/

open Classical in
-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **A round's bad rate answers**: at most its bad challenges (round `0`'s pairs `α, γ`: `card_chals_le` at two
challenges) times `2^896`. -/
theorem card_rate_roundBad_le (inst : Instance) (statement : List E) (s : Bytes) (sts : List Bytes)
    (W : Option (WWords inst)) (Q : Option (QWords inst)) {j : ℕ} (hj : j < roundCount fold) :
    (Finset.univ.filter fun a : RateAns ↦
      roundBad fold badSets inst statement s sts W Q j (chalsOf (chalCount j) a)).card ≤ roundB j * 2 ^ 896 := by
  rcases j with _ | j
  · set S : Finset (List E) :=
      (Finset.univ.filter fun p : E × E ↦ roundBad fold badSets inst statement s sts W Q 0 [p.1, p.2]).image
        fun p ↦ [p.1, p.2]
    have hS : S.card ≤ 2 ^ 27 * 2 ^ 192 :=
      Finset.card_image_le.trans (card_roundBad_zero_le fold inst statement s sts W Q)
    have e2 : ∀ a, chalsOf (chalCount 0) a = [chalAtRate a 0, chalAtRate a 1] := fun a ↦ rfl
    calc _ ≤ (Finset.univ.filter fun a : RateAns ↦ chalsOf 2 a ∈ S).card :=
          Finset.card_le_card fun a ha ↦ by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
              ⟨(chalAtRate a 0, chalAtRate a 1), ?_, ?_⟩⟩
            · have h := (Finset.mem_filter.mp ha).2
              rw [e2] at h
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            · exact (e2 a).symm
      _ ≤ S.card * 2 ^ (1088 - 192 * 2) := card_chals_le (by norm_num) S
      _ ≤ 2 ^ 27 * 2 ^ 192 * 2 ^ (1088 - 192 * 2) := Nat.mul_le_mul_right _ hS
      _ = roundB 0 * 2 ^ 896 := by norm_num [roundB]
  · set S : Finset (List E) :=
      (Finset.univ.filter fun c ↦ roundBad fold badSets inst statement s sts W Q (j + 1) [c]).image fun c ↦ [c]
    have hS : S.card ≤ roundB (j + 1) :=
      Finset.card_image_le.trans (card_roundBad_succ_le fold inst statement s sts W Q hj)
    have e1 : ∀ a, chalsOf (chalCount (j + 1)) a = [chalAtRate a 0] := fun a ↦ by
      simp [chalsOf, chalCount]
    calc _ ≤ (Finset.univ.filter fun a : RateAns ↦ chalsOf 1 a ∈ S).card :=
          Finset.card_le_card fun a ha ↦ by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨chalAtRate a 0, ?_, ?_⟩⟩
            · have h := (Finset.mem_filter.mp ha).2
              rw [e1] at h
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            · simp [chalsOf]
      _ ≤ S.card * 2 ^ (1088 - 192 * 1) := card_chals_le (by norm_num) S
      _ ≤ roundB (j + 1) * 2 ^ 896 := Nat.mul_le_mul_right _ hS

open Classical in
/-- **Round `j`'s bad answers of a message**: the walk, π1's setup commitment and the label are the message's, the
words a union over the candidates. -/
theorem card_badAt2_le {j : ℕ} (hj : j < roundCount fold) (H : RateEvals) (m : Bytes) :
    (Finset.univ.filter (BadAt2 fold d program j H m)).card ≤
      ((List.range (j + 1)).map listB).prod * (roundB j * 2 ^ 896) := by
  rcases hw : walk H j m.dropLast with _ | ⟨lab, prev⟩
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ⟨_, lab', prev', hw', _⟩ ↦ by
      rw [hw] at hw'; cases hw')]
    exact Nat.zero_le _
  rcases hc : c1Of d program (LeanPcs.Protocol.Rpm.lookupEval (digests H)) with _ | c1
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ⟨_, _, _, _, c1', hc', _⟩ ↦ by
      rw [hc] at hc'; cases hc')]
    exact Nat.zero_le _
  rcases hP : labelInput fold lab with _ | P
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ⟨_, lab', prev', hw', _, _, P', hP', _⟩ ↦ by
      rw [hw] at hw'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw')
      rw [hP] at hP'; cases hP')]
    exact Nat.zero_le _
  have hlen : (prev.map Prod.fst ++ [m.dropLast]).length = j + 1 := by
    rw [List.length_append, List.length_map, length_walk hw]
    rfl
  refine (Finset.card_le_card fun a ha ↦ ?_).trans (hlen ▸ card_forall₂_le _ _
    (forall₂_choiceList (chainSpec fold) (listBound fold) H _)
    (fun ws a ↦ roundBad fold badSets (instOf d c1) (statementWords P) (streamOf (prev.map Prod.fst ++ [m.dropLast]))
      (prev.map fun p : Bytes × RateAns ↦ rateOf p.2) (wordsAs _ (ws.getD 0 none)) (wordsAs _ (ws.getD 1 none)) j
      (chalsOf (chalCount j) a)) fun ws ↦ card_rate_roundBad_le _ _ _ _ _ _ hj)
  obtain ⟨_, lab', prev', hw', c1', hc', P', hP', ws, hws, hrb⟩ := (Finset.mem_filter.mp ha).2
  rw [hw] at hw'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw')
  rw [hc] at hc'
  cases hc'
  rw [hP] at hP'
  cases hP'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ws, hws, hrb⟩

open Classical in
/-- **The chain's bad answers of a message.** -/
theorem card_chainBad2_le (H : RateEvals) (m : Bytes) :
    (Finset.univ.filter (chainBad2 fold d program H m)).card ≤
      chainSum listB (fun j ↦ roundB j * 2 ^ 896) (roundCount fold) := by
  calc _ ≤ ((Finset.range (roundCount fold)).biUnion fun j ↦
        Finset.univ.filter (BadAt2 fold d program j H m)).card :=
        Finset.card_le_card fun a ha ↦ by
          obtain ⟨j, hj, hb⟩ := (Finset.mem_filter.mp ha).2
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    _ ≤ ∑ j ∈ Finset.range (roundCount fold), (Finset.univ.filter (BadAt2 fold d program j H m)).card :=
        Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun j hj ↦ card_badAt2_le (Finset.mem_range.mp hj) H m

theorem chainSum_mul (L B : ℕ → ℕ) (n c : ℕ) : chainSum L (fun j ↦ B j * c) n = chainSum L B n * c := by
  simp only [chainSum, Finset.sum_mul, mul_assoc]

/-- **The bound on a message's bad rate answers**, after `n` evaluations: the chain's, π1's chain's other ones, the
leaves' starts. -/
def chainB (fold : Fold) (n : ℕ) : ℕ :=
  ((2 ^ 29 + 2 ^ 14) * 2 ^ 896 + ((2 * n + 1) * 2 ^ 768 + (n + 1) * roundCount fold * 2 ^ 768)) + 2 ^ 64 * 2 ^ 768

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **A message's bad rate answers.** -/
theorem ncard_allBad2_le (H : RateEvals) (m : Bytes) :
    {a | allBad2 fold d program H m a}.ncard ≤ chainB fold H.length := by
  have h1 : {a | chainBad2 fold d program H m a}.ncard ≤ (2 ^ 29 + 2 ^ 14) * 2 ^ 896 := by
    classical
    have := card_chainBad2_le (fold := fold) (d := d) (program := program) H m
    rw [chainSum_mul] at this
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ] at this
    exact this.trans (Nat.mul_le_mul_right _ (chainSum_le fold))
  have h2 : {a | allBad (chainSpec fold) (rTriv fold) H m a}.ncard ≤
      (2 * H.length + 1) * 2 ^ 768 + (H.length + 1) * roundCount fold * 2 ^ 768 := by
    have := ncard_allBad_le (chainSpec fold) (rTriv fold) (listBound fold) (B := fun _ ↦ 0)
      (fun j _ s p mm _ ↦ by simp [rTriv]) H m
    simpa [chainSum, chainSpec] using this
  have h3 : {a | fixedBad d program H m a}.ncard ≤ 2 ^ 64 * 2 ^ 768 := by
    refine (ncard_mono fun a ha ↦ ⟨_, ha.2, rfl⟩).trans ((ncard_exists_mem_le (fun x a ↦ stateOfA a = x)
      ncard_stateOfA_eq_le _).trans (Nat.mul_le_mul_right _ (length_leafHeads_le _ _)))
  have e1 := ncard_or_le (chainBad2 fold d program H m) fun a ↦
    allBad (chainSpec fold) (rTriv fold) H m a ∨ fixedBad d program H m a
  have e2 := ncard_or_le (allBad (chainSpec fold) (rTriv fold) H m) (fixedBad d program H m)
  change {a | chainBad2 fold d program H m a ∨ allBad (chainSpec fold) (rTriv fold) H m a ∨
    fixedBad d program H m a}.ncard ≤ _
  unfold chainB
  omega

/-! ## The cut experiment's calls -/

theorem experimentV_cost (fold : Fold) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    {adversary : Adversary} {Q : ℕ} (hb : Budget adversary Q) :
    (experimentV fold d program adversary).QueryCostAtMost Security.Rpm.permutationCallCost (2 ^ 41 + Q + 2 ^ 6) := by
  unfold experimentV
  refine cost_bind (PcsUse.queryCostAtMost_recorded (setupAdv_cost hb)) fun z ↦ ?_
  obtain ⟨⟨s, attempt⟩, log⟩ := z
  rcases s with _ | st
  · exact trivial
  · refine cost_map _ ?_
    unfold chainF
    split
    · exact cost_map _ (reduceF_cost fold _ _)
    · exact trivial

/-! ## The bound -/

/-- **The out-of-domain events' count a call** (`Pi1.Sound.Chain.ncard_oodBad_le` at `W`'s and `Q`'s shapes), after `n`
evaluations. -/
def oodB (n : ℕ) : ℕ := 2 * (2 * Nat.choose 171 2 * 2 ^ 896) + n * 2 ^ 768

/-- **The late fits' charge a new message** (`Pi1.Sound.Chain.lateCap_add_latePot_le`). -/
def lateB (fold : Fold) : ℕ := roundCount fold * (2 * 171 * 2 ^ 896 * 28)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **The chain's arithmetic**: the five events' bounds on `N = 2^41 + Q + 2^6` calls, below `chainBound`. -/
theorem chain_arith (fold : Fold) {Q N : ℕ} (hN : N = 2 ^ 41 + Q + 2 ^ 6) :
    ((N : ℚ) * ((2 * N : ℕ) : ℚ) / 2 ^ 512 + (N : ℚ) ^ 2 / 2 ^ 508) +
      ((((N : ℚ) * (chainB fold N : ℚ) / 2 ^ 1088 + (N : ℚ) ^ 2 / 2 ^ 508) +
        ((N : ℚ) * ((3 * N : ℕ) : ℚ) / 2 ^ 320 + (N : ℚ) ^ 2 / 2 ^ 508)) +
        (((N : ℚ) * (oodB N : ℚ) / 2 ^ 1088 + (N : ℚ) ^ 2 / 2 ^ 508) +
          ((N : ℚ) * (lateB fold : ℚ) / 2 ^ 1088 + (N : ℚ) ^ 2 / 2 ^ 508))) ≤ chainBound Q := by
  have hn : (roundCount fold : ℚ) ≤ 5 := by cases fold <;> norm_num [roundCount]
  have hq0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hNe : (N : ℚ) = 2 ^ 41 + Q + 2 ^ 6 := by rw [hN]; push_cast; ring
  have hN0 : (0 : ℚ) ≤ N := Nat.cast_nonneg _
  have hrc : (N : ℚ) * (((N : ℚ) + 1) * (roundCount fold : ℚ) * 2 ^ 768) ≤ N * ((N + 1) * 5 * 2 ^ 768) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity))
      (by positivity)) hN0
  have hlate : (N : ℚ) * ((roundCount fold : ℚ) * (2 * 171 * 2 ^ 896 * 28)) ≤ N * (5 * (2 * 171 * 2 ^ 896 * 28)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity)) hN0
  have hch : Nat.choose 171 2 = 14535 := by rw [Nat.choose_two_right]
  unfold chainBound chainB oodB lateB
  rw [hch]
  push_cast
  rw [hNe] at hrc hlate ⊢
  have hQ2 : (0 : ℚ) ≤ (Q : ℚ) ^ 2 := sq_nonneg _
  ring_nf
  ring_nf at hrc hlate
  linarith [hrc, hlate, hQ2, hq0]

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
open Classical in
/-- **`Needs.chain`**: at circuits of `2^(foldLogN fold)` positions, the chain's challenges miss their bad sets but
with probability `chainBound Q`. -/
theorem needsChain (hN : ∀ d ∈ deployments fold, ∀ pi1, (circuitAt d pi1).logN = foldLogN fold) :
    NeedsChain fold badSets := by
  intro d hd program adversary Q hb hQ
  refine (Pr_chainHit_le fold d program adversary).trans ?_
  rw [PcsUse.Pr_run_recorded]
  have hc := experimentV_cost fold d program hb
  refine (PcsUse.Pr_run_le_of_always (always_experimentV fold d program adversary
      (always_honestCommitment_facts _ _))
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨
      (FreshRateBad (allBad2 fold d program) (LeanPcs.commitQueries p.2) ∨
        PcsUse.FreshBad PcsUse.stableBad (LeanPcs.commitQueries p.2)) ∨
      (FreshRateBad (oodBad (chainSpec fold)) (LeanPcs.commitQueries p.2) ∨
        FreshRateBad (lateBad (chainSpec fold)) (LeanPcs.commitQueries p.2))) fun p hp h ↦ ?_).trans ?_
  · obtain ⟨Lv, hL, hset, hver⟩ := hp
    rw [hL]
    have hcb := chainHitV_bad (hN d hd) (fun st hst ↦ by
      obtain ⟨L1, L2, hl, hP⟩ := hset st hst
      exact ⟨L1, L2, hl, hP st.pi1 rfl⟩) hver h
    rcases hcb with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · have h1 := freshRate_le _ hc (allBad2 fold d program) (b := chainB fold (2 ^ 41 + Q + 2 ^ 6)) fun H m hH ↦ by
      rw [Fintype.card_eq_nat_card]
      refine ((Nat.card_coe_set_eq {a | allBad2 fold d program H m a}).trans_le (ncard_allBad2_le H m)).trans ?_
      have := hH.le
      unfold chainB
      gcongr
    have h2 := PcsUse.fresh_le _ hc PcsUse.stableBad (b := 3 * (2 ^ 41 + Q + 2 ^ 6)) fun L m hL ↦
      (PcsUse.card_stableBad_le L m).trans (Nat.mul_le_mul_left 3 hL.le)
    have h3 := freshRate_le _ hc (oodBad (chainSpec fold)) (b := oodB (2 ^ 41 + Q + 2 ^ 6)) fun H m hH ↦ by
      rw [Fintype.card_eq_nat_card]
      refine ((Nat.card_coe_set_eq {a | oodBad (chainSpec fold) H m a}).trans_le
        (ncard_oodBad_le (chainSpec fold) (shapesBound fold) H m)).trans ?_
      have := hH.le
      unfold oodB
      simp only [chainSpec, List.length_cons, List.length_nil]
      gcongr
    have h4 := freshRate_budget_le _ hc (lateBad (chainSpec fold)) (lateCap (chainSpec fold) (2 * 171 * 2 ^ 896))
      (latePot (chainSpec fold) (2 * 171 * 2 ^ 896)) (lateB fold)
      (fun H m ↦ by
        rw [Fintype.card_eq_nat_card]
        exact (Nat.card_coe_set_eq {a | lateBad (chainSpec fold) H m a}).trans_le
          (ncard_lateBad_le (chainSpec fold) (shapesBound fold) H m))
      (by simp [latePot, potSum])
      (fun H m hm ↦ by
        have := lateCap_add_latePot_le (chainSpec fold) (shapesBound fold) (2 * 171 * 2 ^ 896) H hm
        simpa [lateB, chainSpec, mul_assoc] using this)
      (fun ks m _ ↦ by
        have := latePot_cons_le (chainSpec fold) (shapesBound fold) (2 * 171 * 2 ^ 896) m ks
        simpa [lateB, chainSpec, mul_assoc] using this)
    refine (PcsUse.Pr_run_or_le _ _ _).trans (add_le_add (PcsUse.capBad_le _ hc)
      ((PcsUse.Pr_run_or_le _ _ _).trans (add_le_add ((PcsUse.Pr_run_or_le _ _ _).trans (add_le_add h1 h2))
        ((PcsUse.Pr_run_or_le _ _ _).trans (add_le_add h3 h4))))) |>.trans (chain_arith fold rfl)

end Pi2.Sound

end
