module

public import Pi2.Sound.PcsSplit
import PcsUse.Honest
import PcsUse.Chain
import PcsUse.Games
public import PcsUse.Frame
import PcsUse.Basic
import Pi1.Sound.Link.Cost
public import LeanPcs.Sound.Calls

/-!
# The openings' bound

The recursion's experiment is a frame game (`PcsUse.frameExperiment`) of the setups and the adversary
(`setupAdv`) and π2's contract at the setups (`piopAt`), read off by `gOut` (`experiment_frame`): the setups' log is
the record of their calls (`always_recorded_setup`). So `PcsUse.frame_extracted_last` bounds an accepted frame with
one of its last three openings (π2's own claims) not extracted (`Pr_openingsBroken_le`).
-/

@[expose] public section

open Security

namespace Pi2.Sound

open Spec LeanVM.Parameters Spec.Pi2
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt)
open Security.Frame (recorded)
open PcsUse (Always)

/-- An honest commitment's log is its record. -/
theorem always_recorded_honestCommitment (shape : Spec.LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    Always (recorded (Security.Frame.honestCommitment shape words)) fun p ↦ p.1.2 = p.2 := by
  unfold Security.Frame.honestCommitment
  rw [PcsUse.recorded_recorded]
  exact PcsUse.always_map ((always_true _).mono fun _ _ ↦ rfl)

/-- **A computation's property is its record's.** -/
theorem always_recorded_fst {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Comp α}, Always c P → Always (recorded c) fun p ↦ P p.1
  | .pure _, h => h
  | .query q k, h => by
    have e : Rpm.Free.query q k = Rpm.Free.ask q >>= k := rfl
    rw [e, PcsUse.recorded_ask_bind]
    exact fun r ↦ PcsUse.always_map (always_recorded_fst (h r))

/-- **The setups' record**: the setups' log is the record of their calls, and it starts with π1's honest
commitment's record, of which any property `P` of that commitment's outcomes holds. -/
theorem always_recorded_setup_split (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    {P : Option Spec.LeanPcs.Commitment × Rpm.Log → Prop}
    (hP : Always (Security.Frame.honestCommitment (Spec.Pi1.setupShape d.pi1Shape)
      (Spec.Pi1.setupWords program d.pi1Shape)) P) :
    Always (recorded (Security.Recursion.setup d program)) fun z ↦
      ∀ st, z.1 = some st → st.log = z.2 ∧ ∃ L1 L2, z.2 = L1 ++ L2 ∧ P (some st.pi1, L1) := by
  unfold Security.Recursion.setup
  refine PcsUse.always_recorded_bind (P := fun p ↦ p.1.2 = p.2 ∧ P p.1)
    (PcsUse.Honest.always_and (always_recorded_honestCommitment _ _) (always_recorded_fst hP)) fun p hp ↦ ?_
  obtain ⟨⟨pi1, l1⟩, l1'⟩ := p
  obtain ⟨hl, hp⟩ := hp
  change l1 = l1' at hl
  subst hl
  rcases pi1 with _ | pi1
  · rw [PcsUse.recorded_pure]
    intro st h
    cases h
  · dsimp only
    generalize Security.Recursion.circuitAt d pi1 = C
    refine PcsUse.always_recorded_bind (always_recorded_honestCommitment C.setupShape (Spec.Pi2.setupWords C))
      fun q hq ↦ ?_
    obtain ⟨⟨pi2, l2⟩, l2'⟩ := q
    change l2 = l2' at hq
    subst hq
    rw [PcsUse.recorded_pure]
    intro st h
    rcases pi2 with _ | pi2
    · cases h
    · cases h
      exact ⟨(congrArg (l1 ++ ·) (List.append_nil l2)).symm, l1, l2 ++ [], rfl, hp⟩

/-- **The setups' log is the record of their calls.** -/
theorem always_recorded_setup (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) :
    Always (recorded (Security.Recursion.setup d program)) fun p ↦ ∀ st, p.1 = some st → st.log = p.2 :=
  (always_recorded_setup_split d program (always_true _)).mono fun _ h st hst ↦ (h st hst).1

/-- The setups, then the adversary given them (the default frame where a setup has no commitment). -/
def setupAdv (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (adversary : Adversary) :
    Rpm.Comp (Option Setup × Security.Frame.Attempt) :=
  Security.Recursion.setup d program >>= fun s ↦ match s with
    | none => pure (none, default)
    | some st => (fun a ↦ (some st, a)) <$> adversary st

/-- π2's contract at the setups (none: it reverts). -/
def piopAt (d : Spec.Recursion.Deployment) (a : Option Setup × Security.Frame.Attempt) : Bytes →
    Rpm.Comp (Option Bytes) :=
  match a.1 with
  | some st => Security.Recursion.piop d st
  | none => fun _ ↦ pure none

/-- The experiment's outcome of the frame game's. -/
def gOut (z : (Option Setup × Security.Frame.Attempt) × Rpm.Log × Bool) : Security.Recursion.Outcome :=
  match z.1.1 with
  | none => ⟨default, [], false, default⟩
  | some st => ⟨z.1.2, z.2.1, z.2.2, st⟩

/-- **The recursion's experiment is a frame game.** -/
theorem experiment_frame (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (adversary : Adversary) :
    Security.Recursion.experiment d program adversary =
      gOut <$> PcsUse.frameExperiment (setupAdv d program adversary) (piopAt d)
        Security.Frame.concretePcsStatement Prod.snd := by
  unfold Security.Recursion.experiment PcsUse.frameExperiment setupAdv
  rw [PcsUse.recorded_bind]
  conv_lhs => rw [← PcsUse.fst_recorded (Security.Recursion.setup d program), bind_map_left]
  simp only [map_bind, bind_assoc, bind_map_left]
  refine PcsUse.Honest.bind_congr_always (always_recorded_setup d program) fun p hp ↦ ?_
  obtain ⟨s, l⟩ := p
  rcases s with _ | st
  · simp only [PcsUse.recorded_pure, pure_bind, piopAt, PcsUse.frameAccepts_none, map_pure]
    rfl
  · simp only [PcsUse.recorded_map, bind_map_left]
    rw [hp st rfl]
    refine bind_congr fun q ↦ ?_
    simp only [piopAt, Security.Recursion.accepts, map_eq_bind_pure_comp, bind_assoc]
    rfl

/-! ## Calls -/

export PcsUse.Chain (cost_mono cost_bind cost_pure cost_map cost_bind_always)

/-- **The chain's hash over the model's `π` makes one call a block.** -/
theorem chain_cost (d : Bytes) {n : ℕ} (h : d.length ≤ n) :
    (Spec.Pi1.chainStateWith Rpm.queryPermutation d).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks n) :=
  cost_mono (Pi1.Sound.Link.chainStateWith_calls d) (LeanPcs.Sound.Calls.blocks_mono h)

/-- A slice has at most `b − a` bytes. -/
theorem length_slice_le (s : Bytes) (a b : Nat) : (slice s a b).length ≤ b - a := by
  unfold slice
  simp only [List.length_take]
  omega

/-- The segments of blocks of at most `M` bytes each, from the last challenge: at most `M` bytes each. -/
theorem segs_length {s : Bytes} {M : Nat} : ∀ {bl : List (List Nat)} (p : Nat), (∀ ns ∈ bl, ns.sum ≤ M) →
    ∀ seg ∈ segs s p p bl, seg.length ≤ M
  | [], _, _, seg, h => by simp [segs] at h
  | ns :: bl, p, hM, seg, h => by
    unfold segs at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact (length_slice_le _ _ _).trans (by have := hM ns List.mem_cons_self; omega)
      · exact segs_length _ (fun ns' h' ↦ hM ns' (List.mem_cons_of_mem _ h')) seg h
    · cases h

theorem length_segs_le {s : Bytes} : ∀ (bl : List (List Nat)) (a p : Nat), (segs s a p bl).length ≤ bl.length
  | [], _, _ => by simp [segs]
  | ns :: bl, a, p => by
    unfold segs
    split
    · simp only [List.length_cons]
      have := length_segs_le (s := s) bl (p + ns.sum) (p + ns.sum)
      omega
    · simp

/-- A chain hash's rate, run: one call a block of its input. -/
theorem rate_cost (d : Bytes) {n : ℕ} (h : d.length ≤ n) :
    (Spec.Pi1.chainRateWith Rpm.queryPermutation d).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.Sound.Calls.blocks n) :=
  cost_mono (Pi1.Sound.Link.chainRateWith_calls d) (LeanPcs.Sound.Calls.blocks_mono h)

/-- A chain hash's rate starts with a `40`-byte state. -/
theorem always_rate_take_length (d : Bytes) :
    Always (Spec.Pi1.chainRateWith Rpm.queryPermutation d) fun r ↦
      (r.take Spec.Pi1.stateBytes).length = Spec.Pi1.stateBytes := by
  unfold Spec.Chain.chainRateWith
  exact PcsUse.always_map ((PcsUse.always_true _).mono fun s _ ↦ by
    rw [List.length_take, PcsUse.length_rateBytes]
    rfl)

/-- **A chain of chain hashes** from a 40-byte state over segments of at most `M` bytes. -/
theorem chainWith_cost {M : Nat} : ∀ (segs : List Bytes) (st : Bytes), st.length = Spec.Pi1.stateBytes →
    (∀ seg ∈ segs, seg.length ≤ M) →
    (chainWith Rpm.queryPermutation st segs).QueryCostAtMost Rpm.permutationCallCost
      (segs.length * LeanPcs.Sound.Calls.blocks (Spec.Pi1.stateBytes + M))
  | [], _, _, _ => trivial
  | seg :: segs, st, hst, hM => by
    unfold chainWith
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine cost_bind_always (rate_cost _ (by rw [List.length_append, hst]; have := hM seg List.mem_cons_self; omega))
      (always_rate_take_length _) fun r hr ↦ ?_
    rw [← Nat.add_zero (segs.length * _)]
    exact cost_bind (chainWith_cost segs _ hr fun s hs ↦ hM s (List.mem_cons_of_mem _ hs)) fun _ ↦ cost_pure _ 0

theorem blocks_le (fold : Fold) : ∀ ns ∈ blocksOf fold, ns.sum ≤ 384 := by
  cases fold <;> decide

/-- **π2's verifier in the model makes at most `2^6` calls.** -/
theorem reduceF_cost (fold : Fold) (inst : Instance) (input : Bytes) :
    (reduceF fold inst input).QueryCostAtMost Rpm.permutationCallCost (2 ^ 6) := by
  unfold reduceF
  split
  · exact trivial
  next P hP =>
    have hcl : (input.take claimBytesLen).length ≤ 66 := by simp [claimBytesLen, keyBytes, msgBytes]
    have hn : fold.name.length ≤ 26 := by cases fold <;> decide
    refine cost_mono (cost_bind_always (b := 13 * LeanPcs.Sound.Calls.blocks (Spec.Pi1.stateBytes + 384))
      (chain_cost _ (n := 135) (by
        simp only [List.length_append, Instance.iv, PcsUse.length_chainState, Spec.Pi1.stateBytes]; omega))
      (Pi1.Sound.Link.always_chainStateWith_length _) fun seed hseed ↦ ?_) (by decide)
    rw [← Nat.add_zero (13 * _)]
    refine cost_bind (cost_mono (chainWith_cost _ seed hseed (segs_length 0 (blocks_le fold))) ?_)
      fun _ ↦ cost_pure _ 0
    refine Nat.mul_le_mul_right _ ((length_segs_le _ _ _).trans ?_)
    cases fold <;> decide

/-- The recursion's setup makes at most `2^41` calls. -/
theorem setup_cost (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) :
    (Security.Recursion.setup d program).QueryCostAtMost Rpm.permutationCallCost (2 ^ 41) := by
  unfold Security.Recursion.setup
  refine cost_mono (cost_bind (b := 2 ^ 40) (PcsUse.honestCommitment_cost _ _) fun p ↦ ?_) (by norm_num)
  obtain ⟨pi1, l1⟩ := p
  rcases pi1 with _ | pi1
  · exact trivial
  · dsimp only
    generalize Security.Recursion.circuitAt d pi1 = C
    rw [← Nat.add_zero (2 ^ 40)]
    exact cost_bind (PcsUse.honestCommitment_cost _ _) fun _ ↦ cost_pure _ 0

/-- The setup and the adversary make at most `2^41 + Q` calls. -/
theorem setupAdv_cost {d : Spec.Recursion.Deployment} {program : Spec.KeccakVm.Program} {adversary : Adversary}
    {Q : ℕ} (hb : Budget adversary Q) :
    (setupAdv d program adversary).QueryCostAtMost Rpm.permutationCallCost (2 ^ 41 + Q) := by
  refine cost_bind (setup_cost d program) fun s ↦ ?_
  rcases s with _ | st
  · exact trivial
  · exact cost_map _ (hb st)

theorem piopAt_cost {fold : Fold} {d : Spec.Recursion.Deployment} (h : ∀ st, Shaped fold (instanceAt d st))
    (a : Option Setup × Security.Frame.Attempt) (input : Bytes) :
    (piopAt d a input).QueryCostAtMost Rpm.permutationCallCost (2 ^ 6) := by
  obtain ⟨s, attempt⟩ := a
  rcases s with _ | st
  · exact trivial
  · show (Security.Recursion.piop d st input).QueryCostAtMost Rpm.permutationCallCost (2 ^ 6)
    unfold Security.Recursion.piop
    rw [reduceOf_eq (h st)]
    exact cost_map _ (cost_map _ (reduceF_cost fold _ input))

/-- An accepted frame with one of its last three openings whose claim leanPCS's extractor does not extract, on the
experiment's outcome. -/
def OpeningsBrokenOut (out : Security.Recursion.Outcome) : Prop :=
  out.accepted = true ∧ ∃ op ∈ out.attempt.openings.drop (out.attempt.openings.length - 3),
    ¬ PcsUse.ClaimExtracted LeanPcs.pcsExtractor out.log op.1

/-- **The openings' bound**: an accepted frame with one of its last three openings not extracted, at most
`3 · extractionBound (2^41 + Q + 2^6 + 64 · verifierCallBound)`. -/
theorem Pr_openingsBroken_le {fold : Fold} {d : Spec.Recursion.Deployment} (h : ∀ st, Shaped fold (instanceAt d st))
    (program : Spec.KeccakVm.Program) (adversary : Adversary) {Q : ℕ} (hb : Budget adversary Q) :
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (OpeningsBroken d) ≤
      3 * Security.LeanPcs.extractionBound (2 ^ 41 + Q + (2 ^ 6 + 64 * LeanPcs.verifierCallBound)) := by
  have e1 := Pr_traced h program adversary fun t ↦ OpeningsBrokenOut (t.outcome d)
  have e2 := Pr_experiment d program adversary OpeningsBrokenOut
  rw [experiment_frame, PcsUse.Pr_run_map] at e2
  calc _ = Rpm.Pr (Rpm.run (experimentF fold d program adversary)) fun o ↦ OpeningsBrokenOut (o.coarse.outcome d) :=
        rfl
    _ = _ := e1.symm
    _ = _ := e2.symm
    _ ≤ Rpm.Pr (Rpm.run (PcsUse.frameExperiment (setupAdv d program adversary) (piopAt d)
          Security.Frame.concretePcsStatement Prod.snd)) (fun z ↦ z.2.2 = true ∧
            ∃ o ∈ z.1.2.openings.drop (z.1.2.openings.length - 3),
              ¬ PcsUse.ClaimExtracted LeanPcs.pcsExtractor z.2.1 o.1) := by
        refine PcsUse.Pr_run_mono _ fun z hz ↦ ?_
        unfold gOut OpeningsBrokenOut at hz
        split at hz
        · exact absurd hz.1 (by simp)
        · exact hz
    _ ≤ _ := by
        exact_mod_cast PcsUse.frame_extracted_last (setupAdv d program adversary) (piopAt d)
          Security.Frame.concretePcsStatement Prod.snd 3 (setupAdv_cost hb) (piopAt_cost h)

end Pi2.Sound

end
