-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The pattern is membership's
-- (`Membership/Soundness/End.lean`).
module

public import Pi1.Sound.Pcs

/-!
# π1's knowledge soundness from the rounds' bound

A break of `Security.Pi1.KnowledgeSoundness` (an accepted attempt on 32 bytes whose extracted witness is not a valid execution)
is, in the capped game, one of `OpeningsBroken`, `SetupNotExtracted`, or **`RoundsBreak`**: the attempt accepted with
its three openings' claims and the setup's words extracted, and yet no valid execution decoded from `C1`'s words
(`breaks_imp`). The PCS layer bounds the first two (`Pcs.lean`); **`RoundsBound decode err`** names what the rounds
must bound (π1-rec4's round-by-round soundness against the extracted words, through the code link and the
Fiat–Shamir chain, WP-π1s's remaining work).

**`knowledgeSoundness_le`**: with a verifier of at most `Qv` calls and the rounds' bound `err`, a break has
probability at most `pcsTerm Qv Q + setupTerm deployment Q + err Q`.
-/

@[expose] public section

namespace Pi1.Sound

open Spec Security.Pi1 LeanVM.Parameters

/-- The decoding of `C1`'s words into a witness, with the deployment (the shape and the program) and the stream's
row counts. -/
abbrev Decode : Type :=
  (deployment : Deployment) → Bytes → Vector K (2 ^ (c1Shape deployment.shape).n) → Spec.KeccakVm.Witness

variable (deployment : Deployment)

/-- **The rounds' break**: an accepted attempt on 32 bytes, its first three openings' claims and the setup's words
extracted, from whose `C1` words `decode` finds no valid execution. -/
def RoundsBreak (decode : Decode) (z : GOutcome) : Prop :=
  verdict z.value z.checked z.verdicts = true ∧ z.value.2.publicInput.length = 32 ∧ ¬ OpeningsBroken z ∧
    ¬ SetupNotExtracted deployment z ∧
    ¬ Spec.KeccakVm.KvHolds deployment.program z.value.2.publicInput
      (extractor LeanPcs.pcsExtractor decode deployment z.value.2.publicInput z.value.2.stream z.log)

/-- **What the rounds must bound**: at each reference shape and program in scope, an adversary of at most `Q` calls
makes the rounds' break with probability at most `err Q`. -/
def RoundsBound (decode : Decode) (err : ℕ → ℚ) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → deployment.Valid →
  ∀ (adversary : Adversary) (Q : ℕ), (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (experimentO deployment (preC deployment) adversary)) (RoundsBreak deployment decode) ≤ err Q

/-- The openings' term. -/
def pcsTerm (Qv Q : ℕ) : ℚ := 3 * LeanPcs.extractionBound (2 ^ 40 + Q + (Qv + 3 * LeanPcs.verifierCallBound))

/-- The setup's term. -/
def setupTerm (Q : ℕ) : ℚ :=
  LeanPcs.completenessBound (0 + Q) + LeanPcs.extractionBound (0 + (2 ^ 40 + (Q + 2 ^ 60))) +
    ((Spec.Pi1.setupShape deployment.shape).n : ℚ) / 2 ^ 192

/-- **A break is one of the three events.** -/
theorem breaks_imp (decode : Decode) {z : GOutcome}
    (h : BreaksKnowledgeSoundness (extractor LeanPcs.pcsExtractor decode) deployment (toOutcome z)) :
    OpeningsBroken z ∨ SetupNotExtracted deployment z ∨ RoundsBreak deployment decode z := by
  obtain ⟨hacc, hlen, hno⟩ := h
  by_cases h1 : OpeningsBroken z
  · exact Or.inl h1
  by_cases h2 : SetupNotExtracted deployment z
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr ⟨hacc, hlen, h1, h2, hno⟩)

/-- **π1's knowledge soundness from the rounds' bound**, at a deployment, its bound the three terms'. -/
theorem knowledgeSoundness_le {Qv : ℕ} (hv : VerifierCost Qv) (decode : Decode) {err : ℕ → ℚ}
    (hr : RoundsBound decode err) (hd : deployment.shape ∈ shapes) (hval : deployment.Valid)
    (hs : (Spec.Pi1.setupShape deployment.shape).Valid) (adversary : Adversary) {Q : ℕ}
    (h : ∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) (hQ : Q < 2 ^ 250) :
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment deployment adversary))
        (BreaksKnowledgeSoundness (extractor LeanPcs.pcsExtractor decode) deployment) ≤
      pcsTerm Qv Q + setupTerm deployment Q + err Q := by
  rw [experiment_eq, PcsUse.Pr_run_map]
  refine (Pr_capped deployment adversary _ fun z hz ↦ hz.2.1).trans ?_
  refine (PcsUse.Pr_run_mono _ fun z hz ↦ breaks_imp deployment decode hz).trans ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans ?_
  rw [add_assoc]
  refine add_le_add (Pr_openingsBroken_le deployment hv hd adversary h) ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans (add_le_add ?_ (hr deployment hd hval adversary Q h))
  exact Pr_setupNotExtracted_le deployment adversary h hQ hs

/-- **A probability is at most one.** -/
theorem Pr_le_one {α : Type} (c : Rpm.Coins α) (p : α → Prop) : Rpm.Pr c p ≤ 1 := by
  induction c with
  | pure a =>
    simp only [Rpm.Pr_pure]
    split_ifs <;> norm_num
  | query n k ih =>
    rw [Rpm.Pr_query, div_le_one (by positivity), List.sum_ofFn]
    calc ∑ i, Rpm.Pr (k i) p ≤ ∑ _i : Fin (n + 1), (1 : Rat) := Finset.sum_le_sum fun i _ ↦ ih i
      _ = (n : Rat) + 1 := by simp

/-- The stack's offset after its blocks: the sum of their sizes. -/
theorem foldl_offset : ∀ (l : List (Spec.Pi1.Column × Nat × Nat)) (bs : List (Spec.Pi1.Column × Nat × Nat × Nat))
    (o : Nat), (l.foldl (fun (acc : List (Spec.Pi1.Column × Nat × Nat × Nat) × Nat) (p : Spec.Pi1.Column × Nat × Nat) ↦
      (acc.1 ++ [(p.1, p.2.1, p.2.2, acc.2)], acc.2 + 2 ^ p.2.2)) (bs, o)).2 = o + (l.map fun p ↦ 2 ^ p.2.2).sum
  | [], _, _ => by simp
  | p :: l, bs, o => by
    rw [List.foldl_cons, foldl_offset l, List.map_cons, List.sum_cons]
    omega

/-- **A stack's variables**: those of its blocks' total size, at least `minVariables` (the order of the blocks does
not change their total). -/
theorem vars_new (columns : List (Spec.Pi1.Column × Nat × Bool)) :
    (Spec.Pi1.StackLayout.new columns).vars =
      max (Spec.Pi1.log2Ceil (max (((columns.flatMap fun c ↦
        (List.range (if c.2.2 then 3 else 1)).map fun limb ↦ (c.1, limb, c.2.1)).map fun p ↦ 2 ^ p.2.2).sum) 2))
        Spec.Pi1.minVariables := by
  unfold Spec.Pi1.StackLayout.new
  dsimp only
  rw [foldl_offset, Nat.zero_add, ((List.mergeSort_perm _ _).map _).sum_eq]

/-- The setup's shape is valid at the reference shapes. -/
theorem setupShape_valid : ∀ shape ∈ shapes, (Spec.Pi1.setupShape shape).Valid := by
  intro shape hs
  unfold Spec.Pi1.setupShape
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;>
  · show LeanPcs.minVariables ≤ _ ∧ _ ≤ LeanPcs.maxVariables ∧ _ ∧ _
    rw [vars_new]
    decide

/-- From `2^137` calls on, `ksBound` is at least one. -/
theorem one_le_ksBound {Q : ℕ} (hQ : 2 ^ 137 ≤ Q) : 1 ≤ ksBound Q := by
  have hQ' : (2 : ℚ) ^ 137 ≤ Q := by exact_mod_cast hQ
  unfold ksBound
  have h1 : 1 ≤ ((Q : ℚ) + 2 ^ 33) / 2 ^ 137 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg h1 (by positivity)) ?_
  unfold LeanPcs.extractionBound
  positivity

/-- **π1's knowledge soundness from the rounds' bound**: `KnowledgeSoundness` of the extractor that decodes `C1`'s
words with `decode`, given a verifier of at most `Qv` calls, the rounds' bound `err`, and the three terms within
`ksBound` below `2^137` calls (above, `ksBound` is at least one). -/
theorem knowledgeSoundness_of {Qv : ℕ} (hv : VerifierCost Qv) (decode : Decode) {err : ℕ → ℚ}
    (hr : RoundsBound decode err)
    (harith : ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ Q < 2 ^ 137,
      pcsTerm Qv Q + setupTerm deployment Q + err Q ≤ ksBound Q) :
    KnowledgeSoundness (extractor LeanPcs.pcsExtractor decode) := by
  intro deployment hd hval adversary Q h
  by_cases hQ : Q < 2 ^ 137
  · exact (knowledgeSoundness_le deployment hv decode hr hd hval (setupShape_valid _ hd) adversary h
      (lt_trans hQ (by norm_num))).trans (harith deployment hd Q hQ)
  · exact (Pr_le_one _ _).trans (one_le_ksBound (Nat.le_of_not_lt hQ))

end Pi1.Sound

/-- info: 'Pi1.Sound.knowledgeSoundness_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.knowledgeSoundness_of

/-- info: 'Pi1.Sound.knowledgeSoundness_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.knowledgeSoundness_le

end
