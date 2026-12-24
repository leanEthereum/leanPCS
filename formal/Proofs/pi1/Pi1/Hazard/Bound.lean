-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.ChainLink
public import Pi1.Hazard.NfProof
public import Pi1.Sound.Inst.Cost

/-!
# The merge hazard's probability

**`Pr_hazard_le`**: at the reference shapes, an adversary of at most `Q` calls of `π`, `π⁻¹` hits the merge hazard
(`hazardExperiment`, `HitsHazard`) with probability at most `hazardBound Q` (`Pr_hazard_le_of`, from
`reduceRels = nfRels`, `reduceRels_eq_nf`). The game makes at most
`Q + 2^41` calls (the setup's commitment `2^40`, the contract's IV and the seed one each, the prefix's rounds at most
`2^8`, `hazardExperiment_cost`); on its recorded run a hit is a capacity-bad step or a chain lost at the start and
won at the end (`always_hazard`); the chain theorem at lists `1` and the counts `2^17 · 2^896` in `C2`'s round only
(`counts_le`), with `PcsUse.capBad_le`, is within `hazardBound` (`arith_le`).
-/

@[expose] public section

namespace Pi1.Hazard

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics UniSound Pi1.Sound.Code Pi1.Sound.Link Pi1.Sound.Rate
  Pi1.Sound.Chain Security.Pi1
open PcsUse (Always always_bind always_pure always_map always_recorded_bind always_keccak256With_length)
open Security.Frame (recorded)

/-! ## The calls -/

theorem roundsCost_append (L : Layout) :
    ∀ (a b : List Compose.RoundSpec) (j : ℕ), roundsCost L j (a ++ b) = roundsCost L j a + roundsCost L (j + a.length) b
  | [], b, j => by simp [roundsCost]
  | s :: a, b, j => by
    simp only [List.cons_append, roundsCost, roundsCost_append L a b (j + 1), List.length_cons]
    rw [show j + 1 + a.length = j + (a.length + 1) by omega]
    omega

/-- **The prefix's rounds make at most `2^8` calls** at the reference shapes. -/
theorem roundsCost_pre_le {shape : Shape} (hs : shape ∈ shapes) : roundsCost (layout shape) 0 (preRounds shape) ≤ 2 ^ 8 := by
  have h := Pi1.Sound.Inst.roundsCost_le shape hs []
  rw [prog_rounds, rounds_eq_pre, roundsCost_append] at h
  omega

/-- **The prefix makes at most `2^8 + 1` calls** on a 32-byte IV and public input. -/
theorem relsWith_cost {shape : Shape} (hs : shape ∈ shapes) {publicInput : Bytes}
    (hnf : (reduceRels shape (publicWords publicInput) : ChannelM Rpm.Comp (RelsOut E)) =
      nfRels shape (publicWords publicInput))
    {iv : Bytes} (hiv : iv.length = 32) (hpi : publicInput.length = 32) (stream : Bytes) :
    Calls (relsWith Rpm.queryPermutation shape iv publicInput stream) (1 + 2 ^ 8) := by
  unfold relsWith KeccakChannel.initWith seedWith
  rw [bind_assoc]
  refine calls_bind_always (calls_mono (keccak256With_calls _) ?_) (always_keccak256With_length _) fun st hst ↦ ?_
  · simp only [List.length_append, hiv, hpi]
    decide
  rw [pure_bind]
  change Calls (runC (reduceRels shape (publicWords publicInput)) Rpm.queryPermutation _) _
  rw [hnf, ← calls_map_iff (fun p ↦ (p.1.map tf, p.2)), ← runC_map]
  exact calls_mono (calls_of_obsEq (nfRels_obsEq shape _) _
    (calls_runW (preProg shape _) (layout shape) _ rfl hst (layout_fits_pre shape))) (roundsCost_pre_le hs)

/-- **The game makes at most `Q + 2^41` calls.** -/
theorem hazardExperiment_cost {deployment : Deployment} (hd : deployment.shape ∈ shapes)
    (hnf : ∀ pw, (reduceRels deployment.shape pw : ChannelM Rpm.Comp (RelsOut E)) = nfRels deployment.shape pw)
    {adversary : Adversary} {Q : ℕ} (h : ∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) :
    Calls (hazardExperiment deployment adversary) (Q + 2 ^ 41) := by
  refine calls_mono (b := Q + 2 ^ 41) (a := 2 ^ 40 + (Q + (1 + (1 + 2 ^ 8)))) ?_ (by omega)
  unfold hazardExperiment
  refine calls_bind (PcsUse.honestCommitment_cost _ _) fun x ↦ ?_
  obtain ⟨_ | commitment, _⟩ := x
  · exact trivial
  refine calls_bind (PcsUse.queryCostAtMost_recorded (h commitment)) fun y ↦ ?_
  obtain ⟨attempt, _⟩ := y
  dsimp only
  split_ifs with h32
  · unfold contractIvWith
    refine calls_bind_always (calls_mono (keccak256With_calls _) ?_) (always_keccak256With_length _) fun iv hiv ↦ ?_
    · simp only [List.length_append, length_commitment_bytes, shapeBytes, List.length_map,
        Pi1.Sound.Inst.heights_length hd, List.length_cons, List.length_nil, Deployment.programIv]
      decide
    exact Pi1.Sound.cost_map _ (relsWith_cost hd (hnf _) hiv h32 _)
  · exact trivial

/-! ## The recorded run -/

/-- **On every path of the game, recorded, a hit has a capacity-bad step or a chain lost at the start and won at the
end.** -/
theorem always_hazard {deployment : Deployment}
    (hnf : ∀ pw, (reduceRels deployment.shape pw : ChannelM Rpm.Comp (RelsOut E)) = nfRels deployment.shape pw)
    (adversary : Adversary) :
    Always (recorded (hazardExperiment deployment adversary)) fun r ↦
      HitsHazard deployment r.1 → PcsUse.CapBad (LeanPcs.commitQueries r.2) ∨
        LostWonIn (hazardSpec deployment.shape) (hazardR deployment.shape) (LeanPcs.commitQueries r.2) := by
  have hnone : ∀ L : Rpm.Log, ¬ HitsHazard deployment (none, L).1 := fun _ ⟨_, _, h, _⟩ ↦ by cases h
  unfold hazardExperiment
  refine always_recorded_bind (Pi1.Sound.always_true _) fun x _ ↦ ?_
  obtain ⟨⟨_ | commitment, _⟩, Ls⟩ := x
  · rw [PcsUse.recorded_pure]
    exact always_pure fun h ↦ absurd h (hnone _)
  refine always_recorded_bind (Pi1.Sound.always_true _) fun y _ ↦ ?_
  obtain ⟨⟨attempt, _⟩, La⟩ := y
  dsimp only
  split_ifs with h32
  swap
  · rw [PcsUse.recorded_pure]
    exact always_pure fun h ↦ absurd h (hnone _)
  refine always_recorded_bind (Pi1.Sound.always_true _) fun iv _ ↦ ?_
  rw [PcsUse.recorded_map]
  refine always_map ((always_rels deployment.shape _ (hnf _) iv.1 attempt.publicInput attempt.stream rfl).mono
    fun r hr hhit ↦ ?_)
  obtain ⟨x, out, hx, hout, hz⟩ := hhit
  cases hx
  have := hr out hout hz (Ls ++ (La ++ iv.2))
  simpa only [List.append_assoc] using this

/-! ## The bound -/

set_option exponentiation.threshold 2048

/-- The chain theorem's bound at a sum over rounds of `2^17 · 2^896` and `64` rounds. -/
def errHazard (Q : ℕ) : ℚ :=
  (Q : ℚ) * (2 ^ 17 * 2 ^ 896 + (2 * Q + 1) * 2 ^ 832 + Q * 64 * 2 ^ 768) / 2 ^ 1088 + (Q : ℚ) * (3 * Q) / 2 ^ 320 +
    2 * ((Q : ℚ) ^ 2 / 2 ^ 508)

theorem chainBound_le {L B : ℕ → ℕ} {n : ℕ} (hcs : chainSum L B n ≤ 2 ^ 17 * 2 ^ 896) (hn : n ≤ 64) (Q : ℕ) :
    chainBound L B n Q ≤ errHazard Q := by
  unfold chainBound errHazard
  have hc : (chainSum L B n : ℚ) ≤ 2 ^ 17 * 2 ^ 896 := by exact_mod_cast hcs
  have hn' : (n : ℚ) ≤ 64 := by exact_mod_cast hn
  have hQ : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  push_cast
  have key : (Q : ℚ) * (chainSum L B n + (2 * Q + 1) * 2 ^ 832 + Q * n * 2 ^ 768) ≤
      (Q : ℚ) * (2 ^ 17 * 2 ^ 896 + (2 * Q + 1) * 2 ^ 832 + Q * 64 * 2 ^ 768) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hQ
  linarith [div_le_div_of_nonneg_right key (by positivity : (0 : ℚ) ≤ 2 ^ 1088)]

/-- **The capacity-bad steps' and the chain's terms are within `hazardBound`** at `Q + 2^41` calls. -/
theorem arith_le (Q : ℕ) : capTerm (Q + 2 ^ 41) + errHazard (Q + 2 ^ 41) ≤ hazardBound Q := by
  unfold capTerm errHazard hazardBound
  push_cast
  have hX : (0 : ℚ) ≤ (Q : ℚ) + 2 ^ 41 := by positivity
  nlinarith [hX, sq_nonneg ((Q : ℚ) + 2 ^ 41)]

theorem c2Round_le {shape : Shape} (hs : shape ∈ shapes) : c2Round shape + 2 ≤ 64 := by
  have := kappa_le hs
  rw [c2Round_eq]
  omega

theorem validate_of {shape : Shape} (hs : shape ∈ shapes) : shape.validate = true := by
  rcases Pi1.Sound.Inst.shape_cases hs with rfl | rfl <;> decide +kernel

/-- **The merge hazard's bound**, given `reduceRels = nfRels` at valid shapes: at the reference shapes, an adversary
of at most `Q` calls of `π`, `π⁻¹` hits the merge hazard in `hazardExperiment` with probability at most
`hazardBound Q`. -/
theorem Pr_hazard_le_of
    (hnf : ∀ shape : Shape, shape.validate = true → ∀ pw,
      (reduceRels shape pw : ChannelM Rpm.Comp (RelsOut E)) = nfRels shape pw) :
    ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : Adversary) (Q : ℕ),
      (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
        Rpm.Pr (Rpm.run (hazardExperiment deployment adversary)) (HitsHazard deployment) ≤ hazardBound Q := by
  intro deployment hd adversary Q h
  have hnf' := hnf deployment.shape (validate_of hd)
  have hc := hazardExperiment_cost hd hnf' h
  have hn : (hazardSpec deployment.shape).rounds.length ≤ 64 := by
    rw [hazardSpec_rounds, length_preRounds]
    exact c2Round_le hd
  have h1 : Rpm.Pr (Rpm.run (recorded (hazardExperiment deployment adversary)))
      (fun r ↦ HitsHazard deployment r.1) ≤
      Rpm.Pr (Rpm.run (recorded (hazardExperiment deployment adversary)))
        (fun r ↦ PcsUse.CapBad (LeanPcs.commitQueries r.2)) +
      Rpm.Pr (Rpm.run (recorded (hazardExperiment deployment adversary)))
        (fun r ↦ LostWonIn (hazardSpec deployment.shape) (hazardR deployment.shape) (LeanPcs.commitQueries r.2)) :=
    (PcsUse.Pr_run_le_of_always (always_hazard hnf' adversary) fun _ hP hE ↦ hP hE).trans (PcsUse.Pr_run_or_le _ _ _)
  have h2 := PcsUse.capBad_le _ hc
  have h3 := Pr_lostWon_le (hazardSpec deployment.shape) (hazardR deployment.shape) _ hc (listBound _) (counts_le hd)
  have h4 := chainBound_le (chainSum_le deployment.shape) hn (Q + 2 ^ 41)
  have h5 := arith_le Q
  rw [PcsUse.Pr_run_recorded]
  unfold capTerm at h5
  exact h1.trans ((add_le_add h2 (h3.trans h4)).trans h5)

/-- **The merge hazard's bound** (`Pi1.Hazard.Pr_hazard_le`): at the reference shapes, an adversary of at most `Q`
calls of `π`, `π⁻¹` hits the merge hazard with probability at most `hazardBound Q`. -/
theorem Pr_hazard_le :
    ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : Adversary) (Q : ℕ),
      (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
        Rpm.Pr (Rpm.run (hazardExperiment deployment adversary)) (HitsHazard deployment) ≤ hazardBound Q :=
  Pr_hazard_le_of fun shape hv pw ↦ reduceRels_eq_nf shape hv pw

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.always_hazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Hazard.always_hazard

/-- info: 'Pi1.Hazard.Pr_hazard_le_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Hazard.Pr_hazard_le_of

/-- info: 'Pi1.Hazard.Pr_hazard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Hazard.Pr_hazard_le
