module

public import Membership.Soundness.End
public import Membership.Claims.Accepts
public import PcsUse

/-!
# The traced experiment as a recorded game

The traced experiment (`experimentT`) is the setup's record, the adversary's record, then the frame check
(`experimentT_eq`, the shape of `PcsUse.recordedSeq`). Its events that need an accepted frame are no likelier than
in the **capped experiment** (`experimentC`, `Pr_capped`), which verifies the openings only when the frame could be
accepted: at most sixteen claims, each well-formed, so its calls are bounded (`Chals.lean`, `experimentC_cost`).

* `Pr_bind_le_prefix`: an event decided by a game's first part is no likelier than that part's event;
* `cost_bind_always`: a sequence's calls, the second part's counted on the first part's values only.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Membership.Soundness

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Security.Frame (recorded)
open PcsUse (Always)

/-! ## Probabilities -/

/-- **An event decided by a game's first part**: if every path of every continuation of a value outside `p` misses
`q`, the game's `q` is no likelier than its first part's `p`. -/
theorem Pr_bind_le_prefix {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) (p : α → Prop) (q : β → Prop)
    (h : ∀ a, ¬ p a → Always (f a) fun b ↦ ¬ q b) :
    Rpm.Pr (Rpm.run (c >>= f)) q ≤ Rpm.Pr (Rpm.run c) p := by
  classical
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ ?_
  rw [PcsUse.runFrom_bind]
  have e : PcsUse.runFrom c [] = Prod.fst <$>
      (simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run [] := rfl
  rw [e, prEvent_map]
  conv_rhs => rw [← bind_pure ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run [])]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r ↦ ?_
  by_cases hp : p r.1
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    rw [prEvent_pure]
    simp [hp]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hq ↦ ?_) zero_le
    exact PcsUse.mem_support_of_always (h r.1 hp) y (support_simulateQ_run'_subset _ _ _ hy) hq

/-- Every path ends in a value. -/
theorem always_true {α : Type} : ∀ c : Rpm.Comp α, Always c fun _ ↦ True
  | .pure _ => trivial
  | .query _ k => fun r ↦ always_true (k r)

/-! ## Calls -/

/-- **A sequence's calls**, the second part's counted on the values the first part can return. -/
theorem cost_bind_always {α β : Type} :
    ∀ {c : Rpm.Comp α} {f : α → Rpm.Comp β} {P : α → Prop} {a b : ℕ},
      c.QueryCostAtMost Rpm.permutationCallCost a → Always c P →
      (∀ x, P x → (f x).QueryCostAtMost Rpm.permutationCallCost b) →
      (c >>= f).QueryCostAtMost Rpm.permutationCallCost (a + b)
  | .pure x, _, _, _, _, _, hP, hf => PcsUse.queryCostAtMost_mono _ (hf x hP) (Nat.le_add_left _ _)
  | .query q k, f, P, a, b, hc, hP, hf => ⟨by have := hc.1; omega, fun r ↦ by
      have h := cost_bind_always (c := k r) (f := f) (hc.2 r) (hP r) hf
      rw [show a + b - Rpm.permutationCallCost q = a - Rpm.permutationCallCost q + b by
        have := hc.1; omega]
      exact h⟩

theorem cost_bind {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {a b : ℕ}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a)
    (hf : ∀ x, (f x).QueryCostAtMost Rpm.permutationCallCost b) :
    (c >>= f).QueryCostAtMost Rpm.permutationCallCost (a + b) :=
  PcsUse.queryCostAtMost_bind _ hc hf

theorem cost_pure {α : Type} (x : α) (a : ℕ) :
    (pure x : Rpm.Comp α).QueryCostAtMost Rpm.permutationCallCost a := trivial

theorem cost_map {α β : Type} {c : Rpm.Comp α} (g : α → β) {a : ℕ}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a) :
    (g <$> c).QueryCostAtMost Rpm.permutationCallCost a := by
  rw [map_eq_bind_pure_comp, ← Nat.add_zero a]
  exact cost_bind hc fun _ ↦ cost_pure _ 0

theorem cost_mono {α : Type} {c : Rpm.Comp α} {a b : ℕ}
    (hc : c.QueryCostAtMost Rpm.permutationCallCost a) (h : a ≤ b) :
    c.QueryCostAtMost Rpm.permutationCallCost b :=
  PcsUse.queryCostAtMost_mono _ hc h

/-- A list's `mapM`: at most `b` calls an element. -/
theorem cost_mapM {α β : Type} (f : α → Rpm.Comp β) {b : ℕ} :
    ∀ (l : List α), (∀ x ∈ l, (f x).QueryCostAtMost Rpm.permutationCallCost b) →
      (l.mapM f).QueryCostAtMost Rpm.permutationCallCost (l.length * b)
  | [], _ => trivial
  | x :: l, h => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine cost_bind (h x List.mem_cons_self) fun _ ↦ ?_
    rw [← Nat.add_zero (l.length * b)]
    exact cost_bind (cost_mapM f l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) fun _ ↦ cost_pure _ 0

/-- A list's `mapM`: every value is a list of the list's length whose elements have `P`. -/
theorem always_mapM {α β : Type} (f : α → Rpm.Comp β) {P : β → Prop} (hf : ∀ x, Always (f x) P) :
    ∀ l : List α, Always (l.mapM f) fun ys ↦ ys.length = l.length ∧ ∀ y ∈ ys, P y
  | [] => ⟨rfl, fun _ h ↦ by cases h⟩
  | x :: l => by
    rw [List.mapM_cons]
    refine PcsUse.always_bind (hf x) fun y hy ↦ PcsUse.always_bind (always_mapM f hf l) fun ys hys ↦ ?_
    refine ⟨by simp [hys.1], fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hys.2 z hz

/-! ### Keccak-256 and `pcs_statement` -/

/-- **Keccak-256 over the model's `π` makes one call a block.** -/
theorem keccak_cost (d : Bytes) :
    (KeccakHash.keccak256With Rpm.queryPermutation d).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.VCalls.blocks d.length) := by
  rw [Rpm.queryCostAtMost_permutationCallCost_iff, Rpm.toOracleComp_keccak256With]
  exact PcsUse.keccak256With_cost d

theorem blocks_mono {m n : ℕ} (h : m ≤ n) : LeanPcs.VCalls.blocks m ≤ LeanPcs.VCalls.blocks n := by
  unfold LeanPcs.VCalls.blocks
  have := Nat.div_le_div_right (c := 136) h
  omega

theorem keccak_cost_le (d : Bytes) {n : ℕ} (h : d.length ≤ n) :
    (KeccakHash.keccak256With Rpm.queryPermutation d).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.VCalls.blocks n) :=
  cost_mono (keccak_cost d) (blocks_mono h)

/-- `K320` of `x`: two blocks counts of `x` and one byte. -/
theorem k320_cost (x : Bytes) {n : ℕ} (h : x.length + 1 ≤ n) :
    (Spec.Frame.k320With Rpm.queryPermutation x).QueryCostAtMost Rpm.permutationCallCost
      (LeanPcs.VCalls.blocks n + LeanPcs.VCalls.blocks n) := by
  unfold Spec.Frame.k320With Spec.keccak256With
  refine cost_bind (cost_map _ (keccak_cost_le _ (by simpa using h))) fun _ ↦ ?_
  rw [← Nat.add_zero (LeanPcs.VCalls.blocks n)]
  exact cost_bind (cost_map _ (keccak_cost_le _ (by simpa using h))) fun _ ↦ cost_pure _ 0

/-- `K320`'s value has 40 bytes. -/
theorem always_k320 (x : Bytes) :
    Always (Spec.Frame.k320With Rpm.queryPermutation x) fun h ↦ h.length = 40 := by
  unfold Spec.Frame.k320With Spec.keccak256With
  refine PcsUse.always_bind (PcsUse.always_map (P := fun h : Bytes ↦ h.length = 32) ?_) fun h0 h0l ↦
    PcsUse.always_bind (PcsUse.always_map (P := fun h : Bytes ↦ h.length = 32) ?_) fun h1 h1l ↦ ?_
  · exact (always_true _).mono fun d _ ↦ KeccakHash.digestBytes_length d
  · exact (always_true _).mono fun d _ ↦ KeccakHash.digestBytes_length d
  · show (h0 ++ h1.take 8).length = 40
    rw [List.length_append, List.length_take, h0l, h1l]
    rfl

theorem length_tag32_claimTag : (Spec.Frame.tag32 Spec.Frame.claimTag).length = 32 := by decide

theorem length_tag32_statementTag : (Spec.Frame.tag32 Spec.Frame.statementTag).length = 32 := by decide

/-- **`pcs_statement` of at most sixteen claims of at most `858` bytes makes at most `2^8` calls.** -/
theorem pcsStatement_cost (claims : List Bytes) (hk : claims.length ≤ 16) (hl : ∀ c ∈ claims, c.length ≤ 858) :
    (Spec.Frame.pcsStatementWith Rpm.queryPermutation claims).QueryCostAtMost Rpm.permutationCallCost (2 ^ 8) := by
  unfold Spec.Frame.pcsStatementWith
  have hc : ∀ c ∈ claims, (Spec.Frame.claimHashWith Rpm.queryPermutation c).QueryCostAtMost
      Rpm.permutationCallCost 14 := fun c hc ↦ by
    unfold Spec.Frame.claimHashWith Spec.Frame.h40With
    refine k320_cost _ (n := 891) ?_
    rw [List.length_append, length_tag32_claimTag]
    have := hl c hc
    omega
  have ha : Always (claims.mapM (Spec.Frame.claimHashWith Rpm.queryPermutation)) fun hs ↦
      hs.length = claims.length ∧ ∀ h ∈ hs, h.length = 40 :=
    always_mapM _ (fun c ↦ always_k320 _) claims
  refine cost_mono (cost_bind_always (b := 10) (cost_mapM _ claims hc) ha fun hs hhs ↦ ?_) ?_
  · unfold Spec.Frame.statementOfHashesWith Spec.Frame.h40With
    refine k320_cost _ (n := 673) ?_
    rw [List.length_append, length_tag32_statementTag, List.length_flatten]
    have : (hs.map List.length).sum = hs.length * 40 := by
      rw [List.map_congr_left (g := fun _ ↦ 40) hhs.2, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [this, hhs.1]
    omega
  · have : claims.length * 14 ≤ 16 * 14 := Nat.mul_le_mul_right _ hk
    omega

/-! ## The traced experiment's parts -/

/-- The setup, its calls not recorded. -/
def setupC : Rpm.Comp (Option LeanPcs.Commitment) :=
  (·.map (·.commitment)) <$> LeanPcs.Prover.commit Rpm.queryPermutation indexShape indexWords

/-- The adversary, given the setup's commitment (none: the default frame). -/
def adv (adversary : Security.Membership.Adversary) : Option LeanPcs.Commitment → Rpm.Comp Security.Frame.Attempt
  | some index => adversary index
  | none => pure default

/-- The frame check after the setup's and the adversary's records, with the check `check`. -/
def checkWith (check : LeanPcs.Commitment → Security.Frame.Attempt → Rpm.Comp (Option FrameReads))
    (z : (Option LeanPcs.Commitment × Rpm.Log) × (Security.Frame.Attempt × Rpm.Log)) : Rpm.Comp TraceOutcome :=
  match z.1.1 with
  | none => pure ⟨default, z.1.2 ++ z.2.2, none, none⟩
  | some index => (fun reads ↦ ⟨z.2.1, z.1.2 ++ z.2.2, some index, reads⟩) <$> check index z.2.1

/-- **The traced experiment is the setup's record, the adversary's record, then the frame check.** -/
theorem experimentT_eq (adversary : Security.Membership.Adversary) :
    experimentT adversary = PcsUse.recordedSeq setupC (adv adversary) >>= checkWith acceptsT := by
  unfold experimentT PcsUse.recordedSeq
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨index, setupLog⟩ := p
  rcases index with _ | index
  · show _ = recorded (pure default : Rpm.Comp Security.Frame.Attempt) >>= _
    rw [PcsUse.recorded_pure, pure_bind]
    simp [checkWith]
  · refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    simp only [checkWith, map_eq_bind_pure_comp]
    rfl

/-! ## The capped experiment -/

/-- **A frame that could be accepted**: at most sixteen claims, each well-formed. -/
def capped (attempt : Security.Frame.Attempt) : Bool :=
  decide ((attempt.openings.map Prod.fst).length ≤ Spec.Frame.maxPcsClaimsPerStatement) &&
    (attempt.openings.map Prod.fst).all Spec.Frame.wellFormed

/-- The frame check, only for a frame that could be accepted. -/
def acceptsC (index : LeanPcs.Commitment) (attempt : Security.Frame.Attempt) : Rpm.Comp (Option FrameReads) :=
  if capped attempt then acceptsT index attempt else pure none

/-- **The capped experiment.** -/
def experimentC (adversary : Security.Membership.Adversary) : Rpm.Comp TraceOutcome :=
  PcsUse.recordedSeq setupC (adv adversary) >>= checkWith acceptsC

/-- An accepted frame could be accepted. -/
theorem capped_of_verdict {index : LeanPcs.Commitment} {attempt : Security.Frame.Attempt}
    {r : Option FrameReads} (h : verdict index attempt r = true) : capped attempt = true := by
  rcases r with _ | ⟨chals, returned, _ | ⟨verdicts, computed⟩⟩
  · cases h
  · simp only [verdict] at h
    split at h <;> simp at h
  · simp only [verdict] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, ⟨⟨⟨⟨-, hD⟩, hE⟩, -⟩, -⟩⟩ := h
      unfold capped
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hD, hE⟩
    · cases h

/-- A frame that could not be accepted is not. -/
theorem verdict_of_not_capped {index : LeanPcs.Commitment} {attempt : Security.Frame.Attempt}
    (h : capped attempt = false) (r : Option FrameReads) : verdict index attempt r = false := by
  by_contra hv
  rw [Bool.not_eq_false] at hv
  rw [capped_of_verdict hv] at h
  cases h

/-- **An event of an accepted frame is no likelier than in the capped experiment.** -/
theorem Pr_capped (adversary : Security.Membership.Adversary) (E : TraceOutcome → Prop)
    (hE : ∀ o, E o → o.accepted = true) :
    Rpm.Pr (Rpm.run (experimentT adversary)) E ≤ Rpm.Pr (Rpm.run (experimentC adversary)) E := by
  rw [experimentT_eq, experimentC]
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ (PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun z E' ↦ ?_) [])
  unfold checkWith
  rcases z.1.1 with _ | index
  · exact le_rfl
  · dsimp only
    unfold acceptsC
    by_cases hc : capped z.2.1 = true
    · simp only [hc, ite_true, le_rfl]
    · rw [PcsUse.Pr_runFrom_map]
      refine le_of_eq_of_le (PcsUse.Pr_runFrom_eq_zero _ _ _ fun r hr ↦ ?_) zero_le
      have := hE _ hr
      simp only [TraceOutcome.accepted] at this
      rw [verdict_of_not_capped (by simpa using hc)] at this
      exact Bool.false_ne_true this

/-! ## The capped experiment's calls -/

theorem setupC_cost : setupC.QueryCostAtMost Rpm.permutationCallCost (2 ^ 40) :=
  cost_map _ (PcsUse.commit_cost _ _)

theorem adv_cost {adversary : Security.Membership.Adversary} {Q : ℕ} (h : Budget adversary Q) :
    ∀ i, (adv adversary i).QueryCostAtMost Rpm.permutationCallCost Q
  | some index => h index
  | none => trivial

end Membership.Soundness

/-- info: 'Membership.Soundness.Pr_bind_le_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.Pr_bind_le_prefix

/-- info: 'Membership.Soundness.experimentT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.experimentT_eq

/-- info: 'Membership.Soundness.Pr_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.Pr_capped

/-- info: 'Membership.Soundness.pcsStatement_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.pcsStatement_cost

end
