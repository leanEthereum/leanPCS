-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the simulator's challenge phase from any edges (the pre-proof phase's), after `ZK5End.PhaseGoodBound`
-- (`badB_phaseSimF`, `phaseGood5`) and `ZK5End.PhaseGoodIdeal` (`ideal_bad_le`), with the challenges' degenerate
-- sets added; and the hybrid's phase bound by `RProg.trace_le_approx` (`formal/EndToEnd/ZK/PcsTrace.lean`).
import ZK5End.PhaseGoodBound
import ZK5End.MaskUniformEnd
import ZK5End.RowCount

/-!
# The challenge phase from any edges

* **`badB_phaseSimF_pre`**: from edges `E₀` of at most `Qpre` entries the simulator's phase costs at most
  `εfsPre Qpre = 100 · δq (Qpre + 2^24)` (`badB_phaseSimF` with `Lph` widened by `Qpre`);
  `εfsPre_le : εfsPre Qpre ≤ (Qpre + 2^24) · 2^-184`.
* **`GoodF GW GT A S`**: `Good5 GW GT`, `α ∉ A` and `s ∉ S α`. **`ideal_badF_le`**: the ideal run leaves it with
  probability at most `εW + εT + 2^-128 + |A| / 2^192 + Bnd / 2^192` (`α` and `s` are `challengeOf` of uniform
  tracked answers, `idealLe_A`, `idealLe_S`).
* **`phaseGoodPre`**: the simulator's phase from `(E₀, [])` leaves `GoodF` with probability at most that plus
  `εfsPre Qpre`; **`phaseGood5Pre`**: the same for `Good5`.
* **`hybPhaseBad_of`**: from `RevealMass5 δ Good` and the simulator's phase bound `ε` at a state `s`, the hybrid's
  phase (the prover's answers, uniform `Coins5`) leaves `Good` with probability at most `δ + 2 ε`;
  **`hybPhaseBad_pre`**: at the deployed good sets `GW`, `GT` and `GoodF GW GT A S`, at most
  `εRevealBad + 2 · εPhF A Bnd Qpre`.
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd
open PcsQuotient.EndToEnd.FProg (interpWith interpWith_bind)
open PcsQuotient.EndToEnd.RProg
open scoped ENNReal

noncomputable section

variable {A : Type}

/-! ### The phase's cost from any edges -/

/-- **The simulator's phase from `Qpre` edges**: `100` tracked queries at `δq (Qpre + 2^24)`. -/
noncomputable def εfsPre (Qpre : ℕ) : ℝ≥0∞ := 100 * δq (Qpre + 2 ^ 24)

theorem εfsPre_le (Qpre : ℕ) : εfsPre Qpre ≤ ((Qpre : ℝ≥0∞) + 2 ^ 24) * ((2 : ℝ≥0∞) ^ 184)⁻¹ := by
  unfold εfsPre δq
  set L : ℝ≥0∞ := ((Qpre + 2 ^ 24 : ℕ) : ℝ≥0∞)
  have h8 : (2 : ℝ≥0∞) ^ 8 * ((2 : ℝ≥0∞) ^ 8)⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
  calc 100 * (L * pmax + L * nInv) ≤ 100 * (L * pmax + L * pmax) := by gcongr; exact nInv_le_pmax
    _ = 200 * L * pmax := by ring
    _ ≤ 2 ^ 8 * L * pmax := by gcongr; norm_num
    _ = (2 ^ 8 * (2 ^ 8)⁻¹) * (L * ((2 : ℝ≥0∞) ^ 184)⁻¹) := by
        rw [pmax_eq, show (2 : ℝ≥0∞) ^ 192 = 2 ^ 8 * 2 ^ 184 by rw [← pow_add],
          ENNReal.mul_inv (by simp) (by simp)]
        ring
    _ = ((Qpre : ℝ≥0∞) + 2 ^ 24) * ((2 : ℝ≥0∞) ^ 184)⁻¹ := by
        rw [h8, one_mul]
        simp only [L]
        push_cast
        ring

set_option maxHeartbeats 800000 in
/-- **The simulator's phase costs at most `εfsPre Qpre`** from edges `E₀` of at most `Qpre` entries. -/
theorem badB_phaseSimF_pre (stmt : Statement) (a₀ : A) (E₀ : Edges) {Qpre : ℕ} (hE : E₀.length ≤ Qpre) :
    badB (phaseSimF (A := A) circuit5 stmt) (E₀, a₀) ≤ εfsPre Qpre := by
  classical
  have hcv : circuit5.cellVars = 24 := rfl
  unfold phaseSimF
  refine badB_step_le _ _ _ _ fun ix hix ↦ ?_
  have h0 : ix.2.1.length ≤ Qpre + (5 * 2 ^ 19 + 24) := by
    have h := addsS_setup (A := A) circuit5.wiringTable5 (E₀, a₀) ix (by rwa [hcv] at hix)
    dsimp only at h
    omega
  -- `W`'s commitment
  refine (badB_simPreF (Qpre + 2 ^ 24) (circuit5.cellVars + 2) (by rw [height_W]; omega) (by rw [hcv]; omega) _ ix.2
    (by rw [height_W, hcv]; omega)
    (1 * δq (Qpre + 2 ^ 24) + (51 * δq (Qpre + 2 ^ 24) + 1 * δq (Qpre + 2 ^ 24)))
    fun pW s1 hs1 ↦ ?_).trans (le_of_eq (by rw [height_W, hcv, εfsPre]; push_cast; ring))
  rw [height_W, hcv] at hs1
  -- `α`: `W`'s answer drawn, the chain's seed, `α`
  rw [badB_r]
  have hlab : (label5 ix.1.2 stmt).length < 136 := by rw [Zk5FS.label5_length]; omega
  have hdom : DomIn (A := A) (Chain.startWith edgePerm (label5 ix.1.2 stmt))
      [blockIn zeroSt (padBlock (label5 ix.1.2 stmt))] := by
    rw [startWith_edge _ hlab]
    exact ((domIn_edgePerm _).bind fun y ↦ domIn_pure _).append_nil
  have hsupp : ∀ p ∈ support ((Chain.startWith (edgePerm (A := A)) (label5 ix.1.2 stmt)).run s1),
      ∃ d, p.1 = ⟨d, []⟩ := fun p hp ↦ by
    rw [startWith_edge _ hlab] at hp
    simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact ⟨_, rfl⟩
  refine (badB_gapR (Qpre + 2 ^ 24) rDraw eDist rDraw_indep _ _ hdom
    (fun oW ch ↦ blockIn zeroSt (padBlock (chainMsg (ch.absorbCommitment (CommitmentScalars.of ⟨pW.root, oW⟩)))))
    _ s1 (fun p hp z ↦ ?_) (by simp only [List.length_singleton]; omega)
    (51 * δq (Qpre + 2 ^ 24) + 1 * δq (Qpre + 2 ^ 24))
    fun oW p hp ↦ ?_).trans (le_of_eq (by ring))
  · obtain ⟨d, hd⟩ := hsupp p hp
    rw [hd]
    exact prEvent_eDist_inj _ (inj_alpha d pW.root) z
  · obtain ⟨d, hd⟩ := hsupp p hp
    obtain ⟨-, hl⟩ := hdom _ p hp
    simp only [List.length_singleton] at hl
    rw [hd, squeezeF_one _ (by simp [Chain.absorbCommitment, Chain.absorb])]
    refine badB_q_le _ _ _ _ (badB_last _ _ _ _ fun y ↦ ?_)
    split_ifs
    · exact (le_of_eq (badB_ret _ _)).trans zero_le
    -- `T`'s commitment
    refine (badB_simPreF (Qpre + 2 ^ 24) (circuit5.cellVars + 4) (by rw [height_T]; omega) (by rw [hcv]; omega) _ _
      (by rw [height_T, hcv]; simp only [List.length_cons]; omega) (1 * δq (Qpre + 2 ^ 24)) fun pT s2 hs2 ↦ ?_).trans
      (le_of_eq (by rw [height_T, hcv]; push_cast; ring))
    rw [height_T, hcv] at hs2
    simp only [List.length_cons] at hs2
    -- `s`: `T`'s answer drawn last
    rw [badB_r]
    simp only [squeezeF_one _ (by simp [Chain.absorbCommitment, Chain.absorb] :
      (({ state := digestOf y, pending := [] } : Chain).absorbCommitment
        (CommitmentScalars.of ⟨pT.root, _⟩)).pending.length ≤ 3)]
    refine (badB_ent (Qpre + 2 ^ 24) rDraw eDist rDraw_indep _ (prEvent_eDist_inj _ (inj_alpha _ pT.root)) _ s2
      (by omega) 0 fun oT ↦ ?_).trans (by rw [one_mul, add_zero])
    refine badB_last _ _ _ _ fun y' ↦ ?_
    refine le_of_eq (badB_r_zero _ _ fun _ _ ↦ badB_r_zero _ _ fun _ _ ↦ badB_r_zero _ _ fun _ _ ↦
      badB_r_zero _ _ fun _ _ ↦ badB_ret _ _)

/-! ### The challenges' degenerate sets, ideally -/

/-- **The phase's output good for the flags**: `Good5 GW GT`, `α ∉ A`, and past `α`, `s ∉ S α`. -/
def GoodF (GW GT : List E → Prop) (Aα : Finset E) (S : E → Finset E) (stmt : Statement) (o : PhaseOut5) : Prop :=
  Good5 GW GT stmt o ∧ o.α ∉ Aα ∧ ∀ r ∈ o.rest, r.2.2.1 ∉ S o.α

theorem prEvent_eDist_mem (F : Finset E) : Pr{let e ← eDist}[e ∈ F] ≤ (F.card : ℝ≥0∞) / 2 ^ 192 := by
  classical
  rw [div_eq_mul_inv, ← pmax_eq]
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact le_of_eq ((prEvent_eq_zero_iff _ _).2 fun e _ h ↦ absurd h (Finset.notMem_empty e))
  | insert a F ha ih =>
    calc Pr{let e ← eDist}[e ∈ insert a F] ≤ Pr{let e ← eDist}[e = a ∨ e ∈ F] :=
          prEvent_mono _ _ _ fun e h ↦ Finset.mem_insert.1 h
      _ ≤ Pr{let e ← eDist}[e = a] + Pr{let e ← eDist}[e ∈ F] := prEvent_or_le _ _ _
      _ ≤ pmax + (F.card : ℝ≥0∞) * pmax := by
          gcongr
          exact le_of_eq (prEvent_eDist a)
      _ = ((insert a F).card : ℝ≥0∞) * pmax := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring

theorem prEvent_uState_challenge (F : Finset E) :
    Pr{let y ← uState}[challengeOf (digestOf y) ∈ F] ≤ (F.card : ℝ≥0∞) / 2 ^ 192 := by
  simp only [challengeOf_eq]
  rw [prEvent_uState_laneE (fun e ↦ e ∈ F)]
  exact prEvent_eDist_mem F

/-- A step whose continuation is bounded on the step's support. -/
theorem IdealLe.stepS {α β : Type} {Q : α → Prop} {ε : ℝ≥0∞} (m : StateT (Edges × A) ProbComp β)
    (k : β → FProg A α) (P : β → Prop) (hm : ∀ s, ∀ p ∈ support (m.run s), P p.1)
    (h : ∀ b, P b → IdealLe (k b) Q ε) : IdealLe (.step m k) Q ε := fun s ↦
  prEvent_run_bind_le m (fun b ↦ interpI (k b)) s Q ε fun p hp ↦ h p.1 (hm s p hp) p.2

section Events

variable (stmt : Statement)

theorem idealLe_A (Aα : Finset E) :
    IdealLe (phaseSimF (A := A) circuit5 stmt) (fun o ↦ o.α ∈ Aα) ((Aα.card : ℝ≥0∞) / 2 ^ 192) := by
  unfold phaseSimF
  refine IdealLe.step _ _ fun ix ↦ IdealLe.bind _ _ fun pW ↦ IdealLe.r _ fun oW ↦ ?_
  have hlab : (label5 ix.2 stmt).length < 136 := by rw [Zk5FS.label5_length]; omega
  refine IdealLe.stepS _ _ (fun ch ↦ ∃ d, ch = (⟨d, []⟩ : Chain)) (fun s p hp ↦ ?_) fun ch hch ↦ ?_
  · rw [startWith_edge _ hlab] at hp
    simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact ⟨_, rfl⟩
  obtain ⟨d, rfl⟩ := hch
  rw [squeezeF_one _ (by simp [Chain.absorbCommitment, Chain.absorb])]
  refine IdealLe.qEv _ _ (fun y ↦ challengeOf (digestOf y) ∈ Aα) (fun y ↦ ?_) (prEvent_uState_challenge Aα)
  dsimp only
  split_ifs
  · exact id
  · refine AllRet.bind _ (fun pT ↦ ?_) _
    intro oT
    refine AllRet.bind _ (fun ps ↦ ?_) _
    intro _ _ _ _
    exact id

theorem idealLe_S (S : E → Finset E) {Bnd : ℕ} (hS : ∀ a, (S a).card ≤ Bnd) :
    IdealLe (phaseSimF (A := A) circuit5 stmt) (fun o ↦ ∃ r ∈ o.rest, r.2.2.1 ∈ S o.α)
      ((Bnd : ℝ≥0∞) / 2 ^ 192) := by
  unfold phaseSimF
  refine IdealLe.step _ _ fun ix ↦ IdealLe.bind _ _ fun pW ↦ IdealLe.r _ fun oW ↦
    IdealLe.step _ _ fun ch ↦ ?_
  rw [squeezeF_bind]
  refine IdealLe.bind _ _ fun st ↦ ?_
  split_ifs
  · exact IdealLe.ret fun ⟨_, hr, _⟩ ↦ Option.not_mem_none _ hr
  · refine IdealLe.bind _ _ fun pT ↦ IdealLe.r _ fun oT ↦ ?_
    rw [squeezeF_bind, keccakF_bind_one _ (by
      simp [chainMsg_length, Chain.absorbCommitment, Chain.absorb, rate])]
    refine IdealLe.qEv _ _ (fun y ↦ challengeOf (digestOf y) ∈ S (challengeOf st)) (fun y ↦ ?_)
      ((prEvent_uState_challenge _).trans (by gcongr; exact_mod_cast hS _))
    intro _ _ _ _ h
    obtain ⟨r, hr, h⟩ := h
    simp only [Option.mem_def, Option.some.injEq] at hr
    subst hr
    exact h

/-- **The ideal run of the simulator's phase leaves `GoodF`** with probability at most
`εW + εT + 2^-128 + |A| / 2^192 + Bnd / 2^192`. -/
theorem ideal_badF_le {GW GT : List E → Prop} {εW εT : ℝ≥0∞}
    (hGW : Pr{let z ← iidE (circuit5.cellVars + 2)}[¬ GW z] ≤ εW)
    (hGT : Pr{let z ← iidE (circuit5.cellVars + 4)}[¬ GT z] ≤ εT) (Aα : Finset E) (S : E → Finset E) {Bnd : ℕ}
    (hS : ∀ a, (S a).card ≤ Bnd) (s : Edges × A) :
    Pr{let o ← (interpI (phaseSimF (A := A) circuit5 stmt)).run s}[¬ GoodF GW GT Aα S stmt o.1] ≤
      εW + εT + ((2 : ℝ≥0∞) ^ 128)⁻¹ + (Aα.card : ℝ≥0∞) / 2 ^ 192 + (Bnd : ℝ≥0∞) / 2 ^ 192 := by
  classical
  set X := (interpI (phaseSimF (A := A) circuit5 stmt)).run s
  have h1 : Pr{let o ← X}[¬ GoodF GW GT Aα S stmt o.1] ≤ Pr{let o ← X}[(¬ Good5 GW GT stmt o.1 ∨
      o.1.α ∈ Aα) ∨ ∃ r ∈ o.1.rest, r.2.2.1 ∈ S o.1.α] := by
    refine prEvent_mono X _ _ fun o h ↦ ?_
    unfold GoodF at h
    by_cases hg : Good5 GW GT stmt o.1
    · by_cases ha : o.1.α ∈ Aα
      · exact Or.inl (Or.inr ha)
      · have h' : ¬ ∀ r ∈ o.1.rest, r.2.2.1 ∉ S o.1.α := fun h' ↦ h ⟨hg, ha, h'⟩
        push Not at h'
        exact Or.inr h'
    · exact Or.inl (Or.inl hg)
  have h2 := prEvent_or_le X (fun o ↦ ¬ Good5 GW GT stmt o.1 ∨ o.1.α ∈ Aα)
    (fun o ↦ ∃ r ∈ o.1.rest, r.2.2.1 ∈ S o.1.α)
  have h3 := prEvent_or_le X (fun o ↦ ¬ Good5 GW GT stmt o.1) (fun o ↦ o.1.α ∈ Aα)
  exact h1.trans (h2.trans (add_le_add (h3.trans (add_le_add (ideal_bad_le stmt hGW hGT s)
    (idealLe_A stmt Aα s))) (idealLe_S stmt S hS s)))

end Events

/-! ### The simulator's phase from the pre-proof phase's edges -/

/-- **The simulator's phase from `(E₀, [])`** is the real run of `phaseSimF` from there (no programmed edge). -/
theorem phase_run_eq_at (c : HalfCircuit) (stmt : Statement) (E₀ : Edges) :
    (RProg.interp uniAns5 (phaseProg5 c stmt)).run' (E₀, []) =
      (interpR (phaseSimF (A := PermutationEdges KeccakState) c stmt)).run' (E₀, []) := by
  rw [interp_phaseProg5_eq, interpR_phaseSimF]
  show Prod.fst <$> (simulateQ progOracle (phaseOC c stmt)).run (E₀, []) =
    Prod.fst <$> (simulateQ edgeOracle (phaseOC c stmt)).run (E₀, [])
  rw [prog_run_eq_edge]

/-- **`PhaseGood` with the challenges' degenerate sets, from the pre-proof phase's edges**: the simulator's phase
from `(E₀, [])`, `|E₀| ≤ Qpre`, leaves `GoodF GW GT A S` with probability at most
`εW + εT + 2^-128 + |A| / 2^192 + Bnd / 2^192 + εfsPre Qpre`. -/
theorem phaseGoodPre {GW GT : List E → Prop} {εW εT : ℝ≥0∞}
    (hGW : Pr{let z ← iidE (circuit5.cellVars + 2)}[¬ GW z] ≤ εW)
    (hGT : Pr{let z ← iidE (circuit5.cellVars + 4)}[¬ GT z] ≤ εT) (Aα : Finset E) (S : E → Finset E) {Bnd : ℕ}
    (hS : ∀ a, (S a).card ≤ Bnd) (stmt : Statement) (E₀ : Edges) {Qpre : ℕ} (hE : E₀.length ≤ Qpre) :
    Pr{let o ← (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run' (E₀, [])}[¬ GoodF GW GT Aα S stmt o] ≤
      εW + εT + ((2 : ℝ≥0∞) ^ 128)⁻¹ + (Aα.card : ℝ≥0∞) / 2 ^ 192 + (Bnd : ℝ≥0∞) / 2 ^ 192 + εfsPre Qpre := by
  rw [phase_run_eq_at]
  set P := phaseSimF (A := PermutationEdges KeccakState) circuit5 stmt
  have h1 : Pr{let o ← (interpR P).run' (E₀, [])}[¬ GoodF GW GT Aα S stmt o] =
      Pr{let o ← (interpR P).run (E₀, [])}[¬ GoodF GW GT Aα S stmt o.1] := by
    rw [show (interpR P).run' (E₀, []) = Prod.fst <$> (interpR P).run (E₀, []) from rfl, prEvent_map]
  rw [h1]
  refine ((close P (E₀, [])).prEvent_le _).trans ?_
  gcongr
  · exact ideal_badF_le stmt hGW hGT Aα S hS _
  · exact badB_phaseSimF_pre stmt [] E₀ hE

/-- **`PhaseGood5` from the pre-proof phase's edges**: at most `εW + εT + 2^-128 + εfsPre Qpre`. -/
theorem phaseGood5Pre {GW GT : List E → Prop} {εW εT : ℝ≥0∞}
    (hGW : Pr{let z ← iidE (circuit5.cellVars + 2)}[¬ GW z] ≤ εW)
    (hGT : Pr{let z ← iidE (circuit5.cellVars + 4)}[¬ GT z] ≤ εT) (stmt : Statement) (E₀ : Edges) {Qpre : ℕ}
    (hE : E₀.length ≤ Qpre) :
    Pr{let o ← (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run' (E₀, [])}[¬ Good5 GW GT stmt o] ≤
      εW + εT + ((2 : ℝ≥0∞) ^ 128)⁻¹ + εfsPre Qpre := by
  have h := phaseGoodPre hGW hGT ∅ (fun _ ↦ ∅) (Bnd := 0) (fun _ ↦ by simp) stmt E₀ hE
  simp only [Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, add_zero] at h
  refine (prEvent_mono _ _ _ fun o ho ↦ ?_).trans h
  exact fun hg ↦ ho hg.1

/-! ### The hybrid's phase -/

/-- **The ideal phase's expected shortfall** at a state `s`: at most `δ + ε`, from `RevealMass5 δ Good` and the
simulator's phase bound `ε` at `s`. -/
theorem shortfall_phase_le {δ ε : ℝ≥0∞} {Good : Statement → PhaseOut5 → Prop} (hm : RevealMass5 δ Good)
    {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (s : SimState)
    (hp : Pr{let o ← (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run' s}[¬ Good stmt o] ≤ ε) :
    ∑' o, Pr{let y ← semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) s []}[y = o] *
      shortfall (fun _ ↦ eDist) coinsDist5 (revG5 stmt w) o.2.2 ≤ δ + ε := by
  classical
  have hpt : ∀ o, Pr{let y ← semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) s []}[y = o] *
      shortfall (fun _ ↦ eDist) coinsDist5 (revG5 stmt w) o.2.2 ≤
      Pr{let y ← semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) s []}[y = o] *
        (δ + if Good stmt o.1 then 0 else 1) := by
    intro o
    by_cases ho : o ∈ support (semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) s [])
    · obtain ⟨h1, h2, h3⟩ := log_phaseProg5 _ _ _ _ o ho
      gcongr
      split_ifs with hg
      · rw [add_zero]
        refine shortfall_le_of_mass _ _ _ ?_
        rw [weight_eq5, mixMass_eq5, h1, h2]
        exact hm stmt w hrel o.1 hg h3
      · exact (shortfall_le_one _ _ _).trans le_add_self
    · rw [prEvent_eq_zero_of_not_mem_support _ ho, zero_mul, zero_mul]
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  gcongr
  refine le_of_eq_of_le ?_ hp
  have hrun : (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run' s =
      (fun o ↦ o.1) <$> semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) s [] := by
    show Prod.fst <$> (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run s = _
    rw [uniAns5_eq, interp_liftAns_run _ _ _ [], Functor.map_map]
  rw [hrun, prEvent_map, prEvent_eq_tsum_ite]
  refine tsum_congr fun o ↦ ?_
  split_ifs <;> simp_all

/-- **The hybrid's phase leaves `Good`** (the prover's answers, uniform `Coins5`, from the state `s`) with
probability at most `δ + 2 ε`, from `RevealMass5 δ Good` and the simulator's phase bound `ε` at `s`. -/
theorem hybPhaseBad_of {δ ε : ℝ≥0∞} {Good : Statement → PhaseOut5 → Prop} (hm : RevealMass5 δ Good)
    {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (s : SimState)
    (hp : Pr{let o ← (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run' s}[¬ Good stmt o] ≤ ε) :
    Pr{let y ← (coinsDist5 >>= fun c ↦ semL (fun q ↦ pure (revG5 stmt w c q)) (phaseProg5 circuit5 stmt) s [])}[
      ¬ Good stmt y.1] ≤ δ + 2 * ε := by
  classical
  obtain ⟨t1, -⟩ := trace_le_approx (fun _ ↦ eDist) coinsDist5 (revG5 stmt w) (phaseProg5 circuit5 stmt) s
    weight_ne_zero5 (fun y ↦ ¬ Good stmt y.1)
  have hid : Pr{let y ← semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) s []}[¬ Good stmt y.1] ≤ ε := by
    refine le_of_eq_of_le ?_ hp
    have hrun : (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run' s =
        (fun o ↦ o.1) <$> semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) s [] := by
      show Prod.fst <$> (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run s = _
      rw [uniAns5_eq, interp_liftAns_run _ _ _ [], Functor.map_map]
    rw [hrun, prEvent_map]
  refine t1.trans ((add_le_add hid (shortfall_phase_le hm hrel s hp)).trans (le_of_eq ?_))
  ring

/-- `RevealMass5` passes to a smaller good set. -/
theorem RevealMass5.mono {δ : ℝ≥0∞} {G G' : Statement → PhaseOut5 → Prop} (hm : RevealMass5 δ G)
    (h : ∀ stmt o, G' stmt o → G stmt o) : RevealMass5 δ G' :=
  fun stmt w hrel o hg hd ↦ hm stmt w hrel o (h stmt o hg) hd

/-- **The simulator's phase bound at the deployed good sets** with the challenges' degenerate sets `A`, `S`
(`|S α| ≤ Bnd`): `3 · 2^-128 + 3 · 2^-128 + 2^-128 + |A| / 2^192 + Bnd / 2^192 + εfsPre Qpre`. -/
noncomputable def εPhF (Aα : Finset E) (Bnd Qpre : ℕ) : ℝ≥0∞ :=
  3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹ + (Aα.card : ℝ≥0∞) / 2 ^ 192 +
    (Bnd : ℝ≥0∞) / 2 ^ 192 + εfsPre Qpre

/-- **The hybrid's phase from the pre-proof phase's edges, at the deployed good sets**: for a statement and witness
of the relation, the prover's phase (uniform `Coins5`) from `(E₀, [])`, `|E₀| ≤ Qpre`, leaves
`GoodF GW GT A S` with probability at most `εRevealBad + 2 · εPhF A Bnd Qpre`. -/
theorem hybPhaseBad_pre (Aα : Finset E) (S : E → Finset E) {Bnd : ℕ} (hS : ∀ a, (S a).card ≤ Bnd)
    {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (E₀ : Edges) {Qpre : ℕ} (hE : E₀.length ≤ Qpre) :
    Pr{let y ← (coinsDist5 >>= fun c ↦ semL (fun q ↦ pure (revG5 stmt w c q)) (phaseProg5 circuit5 stmt)
      (E₀, []) [])}[¬ GoodF MaskUniform.GW MaskUniform.GT Aα S stmt y.1] ≤ εRevealBad + 2 * εPhF Aα Bnd Qpre :=
  hybPhaseBad_of ((MaskUniform.revealMass5_good Values.valuesClose_closed).mono fun _ _ h ↦ h.1) hrel _
    (phaseGoodPre MaskUniform.prEvent_not_GW5 MaskUniform.prEvent_not_GT5 Aα S hS stmt E₀ hE)

end

/-! ### Axioms -/

/-- info: 'V5z.phaseGoodPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phaseGoodPre

/-- info: 'V5z.hybPhaseBad_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hybPhaseBad_pre

/-- info: 'V5z.εfsPre_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms εfsPre_le

end V5z
