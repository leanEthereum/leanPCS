-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P, `StepReveal`), after `formal/EndToEnd/ZK/PcsEnd.lean` (the current
-- protocol's step from the hybrid to the simulator), whose adaptivity argument (`RProg.trace_le_approx`) it uses.
import ZK5End.StepRevealProg
import ZK5End.End
import ZK.PcsEnd

/-!
# `StepReveal`: from the hybrid with both tables simulated to the simulator

**`stepReveal_of`**: `StepReveal (fun _ ↦ δ + ε)` under two hypotheses, each about the queries and answers of the
challenge phase alone:

* **`RevealMass5 δ Good`** (the prover's coins): at every phase output `Good` holds of, the prover's revealed
  scalars (`revAns5` of uniform `Coins5`) at the phase's queries (`queriesOf5`) take the phase's answers
  (`answersOf5`) with at least `1 − δ` times their uniform mass. Its parts are `Zk5Reveal.revealedUniform5` on v5z's
  columns (`X, C, Y, V`, `δ = |K|^11/|K|^padRows`) and the masks' answers at the out-of-domain points (uniform where
  the mask's answer map is onto, Theorems 1 and 5's (V1)).
* **`PhaseGood5 ε Good`** (the Fiat–Shamir phase): the simulator's phase (`phaseProg5` with uniform answers) ends
  outside `Good` with probability at most `ε` (`s ∈ K`: `2^-128`; the out-of-domain points where the masks' maps
  are not onto; WP-O's term for the challenges drawn from the lazily sampled permutation).

*Proof.* The hybrid is the mixture over the coins of the program answered by `revAns5` (`hyb5_eq`); the ideal
experiment is the program answered by uniform draws (`ideal5_eq`). By the adaptivity argument
(`RProg.trace_le_approx`) they differ, on every event, by at most the ideal run's expected shortfall. The shortfall
reads the log alone, the log is the phase's (`log_phaseProg5`), and on a `Good` phase output it is at most `δ`
(`RevealMass5`), elsewhere at most `1`.

The prover's stop at `α` (`tableData`'s vanishing denominator) costs nothing: the simulator stops there too (`denom5`,
public; `hybrid_prove_eq`).
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (RProg StateIndep coinsOf eDist prEvent_eDist_ne_zero)
open PcsQuotient.EndToEnd.RProg
open scoped ENNReal

noncomputable section

/-! ### The coins -/

theorem prog_coin (n : ℕ) : StateIndep (progOracle (.inl n)) (liftM (unifSpec.query n)) := fun _ ↦ rfl

theorem indep_sampleWords (n : ℕ) :
    StateIndep (liftSim (sampleWords n)) (simulateQ coinsOf (sampleWords n)) := by
  simp only [liftSim, sampleWords, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure]
  exact (StateIndep.mapM' _ _ (fun _ ↦ PcsQuotient.EndToEnd.indep_coinWord progOracle prog_coin) _).bind'
    fun _ ↦ StateIndep.pure' _

theorem indep_sampleCoins5 : StateIndep (liftSim sampleCoins5) (simulateQ coinsOf sampleCoins5) := by
  have h := fun n ↦ indep_sampleWords n
  simp only [liftSim, sampleWords, sampleCoins5, simulateQ_bind, simulateQ_pure] at h ⊢
  exact (h _).bind' fun _ ↦ (h _).bind' fun _ ↦ (h _).bind' fun _ ↦ (h _).bind' fun _ ↦ (h _).bind' fun _ ↦
    StateIndep.pure' _

/-- **The distribution of v5z's randomness** (`Coins5`, uniform). -/
def coinsDist5 : ProbComp Coins5 := simulateQ coinsOf sampleCoins5

theorem uniAns5_eq : (uniAns5 : Rev5 → StateT SimState ProbComp E) = liftAns fun _ ↦ eDist := by
  funext q s
  exact PcsQuotient.EndToEnd.indep_coinE progOracle prog_coin s

/-! ### The two experiments as runs of the program -/

theorem interp_fullProg5 (c : HalfCircuit) (stmt : Statement) (D : Distinguisher5)
    (ans : Rev5 → StateT SimState ProbComp E) :
    RProg.interp ans (fullProg5 c stmt D) =
      (RProg.interp ans (phaseProg5 c stmt) >>= finish5 c stmt) >>= fun p ↦ simulateQ progOracle (D p) := by
  rw [fullProg5, interp_bind, bind_assoc]
  simp only [RProg.interp, bind_pure]

/-- The prover's revealed scalars at the deployed circuit, from a witness and the coins. -/
def revG5 (stmt : Statement) (w : Secret) (coins : Coins5) (q : Rev5) : E :=
  revAns5 circuit5 stmt (cells5 w) (RunCoins.ofCoins5 coins) q

/-- **The hybrid with both tables simulated is the mixture over the coins** of the program with the prover's
answers. -/
theorem hyb5_eq (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    hyb5 true true stmt w D =
      (fun o ↦ o.1) <$> (coinsDist5 >>= fun coins ↦
        semL (fun q ↦ pure (revG5 stmt w coins q)) (fullProg5 circuit5 stmt D) simS₀ []) := by
  show Prod.fst <$> (liftSim sampleCoins5 >>= fun coins ↦ (do
      let proof ← proveWithPcs5 simPerm (hybPcs true true) nonceFuel circuit5 stmt (cells5 w)
        (RunCoins.ofCoins5 coins)
      simulateQ progOracle (D proof) : StateT SimState ProbComp Bool)).run simS₀ = _
  rw [StateT.run_bind, indep_sampleCoins5, bind_map_left, map_bind, map_bind]
  refine congrArg _ (funext fun coins ↦ ?_)
  rw [hybrid_prove_eq circuit5 cellVars_circuit5]
  have hans : (fun q ↦ (pure (revAns5 circuit5 stmt (cells5 w) (RunCoins.ofCoins5 coins) q) :
      StateT SimState ProbComp E)) = liftAns fun q ↦ pure (revG5 stmt w coins q) := by
    funext q s
    simp only [liftAns, revG5, map_pure]
    rfl
  rw [hans, ← interp_fullProg5, interp_liftAns_run _ _ _ [], Functor.map_map]

/-- **The ideal experiment of `simulator5`** is the program with uniform answers. -/
theorem ideal5_eq (stmt : Statement) (D : Distinguisher5) :
    idealExperiment5 simS₀ simulator5 progOracle stmt D =
      (fun o ↦ o.1) <$> semL (fun _ ↦ eDist) (fullProg5 circuit5 stmt D) simS₀ [] := by
  show Prod.fst <$> (simulator5Of circuit5 stmt >>= fun p ↦ simulateQ progOracle (D p)).run simS₀ = _
  rw [simulator5_eq, ← interp_fullProg5, uniAns5_eq, interp_liftAns_run _ _ _ [], Functor.map_map]

/-! ### The phase's log -/

/-- **The phase's reveal queries**: `W`'s answer at `z_W`; then, unless the prover stops at `α`, `T`'s at `z_T` and
`X, C, Y, V` at `s`. -/
def queriesOf5 (o : PhaseOut5) : List Rev5 :=
  .oodW o.pW.z :: match o.rest with
    | none => []
    | some (pT, _, s, _) => [.oodT o.α pT.z, .value 0 s, .value 1 s, .value 2 s, .value 3 s]

/-- **The phase's revealed scalars**, in the queries' order. -/
def answersOf5 (o : PhaseOut5) : List E :=
  o.oW :: match o.rest with
    | none => []
    | some (_, oT, _, vals) => [oT, vals 0, vals 1, vals 2, vals 3]

theorem semL_ite {σ Q R α : Type} (ν : Q → ProbComp R) (p : Prop) [Decidable p] (x y : RProg σ Q R α) (s : σ)
    (L : List (Q × R)) : semL ν (if p then x else y) s L = if p then semL ν x s L else semL ν y s L := by
  split_ifs <;> rfl

/-- **The logged phase's queries and answers are the output's**; where it goes on past `α`, `denom5 α ≠ 0`. -/
theorem log_phaseProg5 (c : HalfCircuit) (stmt : Statement) (ν : Rev5 → ProbComp E) (s : SimState)
    (o : PhaseOut5 × SimState × List (Rev5 × E)) (ho : o ∈ support (semL ν (phaseProg5 c stmt) s [])) :
    o.2.2.map Prod.fst = queriesOf5 o.1 ∧ o.2.2.map Prod.snd = answersOf5 o.1 ∧
      (o.1.rest.isSome → denom5 c stmt o.1.α ≠ 0) := by
  simp only [phaseProg5, semL, semL_ite, mem_support_bind_iff] at ho
  obtain ⟨⟨ix, s1⟩, -, ⟨pW, s2⟩, -, oW, -, ⟨ch, s3⟩, -, ⟨pα, s4⟩, -, ho⟩ := ho
  split_ifs at ho with hd
  · simp only [support_pure, Set.mem_singleton_iff] at ho
    subst ho
    simp [queriesOf5, answersOf5]
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨⟨pT, s5⟩, -, oT, -, ⟨ps, s6⟩, -, x, -, cc, -, y, -, v, -, ho⟩ := ho
    subst ho
    simp [queriesOf5, answersOf5, hd]

/-! ### The hypotheses and the step -/

/-- The uniform mass of a list of scalars. -/
def uMass5 (a : List E) : ℝ≥0∞ := (a.map fun r ↦ Pr{let y ← eDist}[y = r]).prod

/-- **The prover's revealed scalars are within `δ` of uniform at good phase outputs** (relative mass): at every phase
output `Good` holds of (and past `α` only where `denom5 α ≠ 0`, as on every run, `log_phaseProg5`), the prover's
scalars (`revG5` of uniform `Coins5`) at its queries take its answers with at least `1 − δ` times their uniform mass. -/
def RevealMass5 (δ : ℝ≥0∞) (Good : Statement → PhaseOut5 → Prop) : Prop :=
  ∀ stmt w, Relation stmt w → ∀ o, Good stmt o → (o.rest.isSome → denom5 circuit5 stmt o.α ≠ 0) →
    (1 - δ) * uMass5 (answersOf5 o) ≤
      Pr{let x ← coinsDist5}[(queriesOf5 o).map (revG5 stmt w x) = answersOf5 o]

/-- **The simulator's challenge phase is good but with probability `ε`.** -/
def PhaseGood5 (ε : ℝ≥0∞) (Good : Statement → PhaseOut5 → Prop) : Prop :=
  ∀ stmt, Pr{let o ← (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run' simS₀}[¬ Good stmt o] ≤ ε

theorem weight_ne_zero5 (L : List (Rev5 × E)) : weight (fun _ ↦ eDist) L 0 ≠ 0 := by
  refine List.prod_ne_zero fun h ↦ ?_
  obtain ⟨r, -, hr⟩ := List.mem_map.1 h
  exact prEvent_eDist_ne_zero r.2 hr

theorem weight_eq5 (L : List (Rev5 × E)) : weight (fun _ ↦ eDist) L 0 = uMass5 (L.map Prod.snd) := by
  simp [weight, uMass5, List.map_map, Function.comp_def]

theorem mixMass_eq5 (stmt : Statement) (w : Secret) (L : List (Rev5 × E)) :
    mixMass coinsDist5 (revG5 stmt w) L =
      Pr{let x ← coinsDist5}[(L.map Prod.fst).map (revG5 stmt w x) = L.map Prod.snd] := by
  classical
  rw [prEvent_eq_tsum_ite, mixMass]
  refine tsum_congr fun x ↦ ?_
  simp only [agrees, List.drop_zero]
  rw [if_congr (PcsQuotient.EndToEnd.forall_agree_iff (revG5 stmt w x) L) rfl rfl]
  split_ifs <;> simp

/-- The shortfall at a log whose mixture mass is at least `1 − δ` of its weight is at most `δ`. -/
theorem shortfall_le_of_mass {C : Type} (μ : ProbComp C) (g : C → Rev5 → E) (L : List (Rev5 × E)) {δ : ℝ≥0∞}
    (h : (1 - δ) * weight (fun _ ↦ eDist) L 0 ≤ mixMass μ g L) :
    shortfall (fun _ ↦ eDist) μ g L ≤ δ := by
  have hW0 := weight_ne_zero5 L
  have hWt : weight (fun _ ↦ eDist) L 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (weight_le_one _ _ _)
  have h' : 1 - δ ≤ mixMass μ g L / weight (fun _ ↦ eDist) L 0 := (ENNReal.le_div_iff_mul_le (Or.inl hW0)
    (Or.inl hWt)).2 h
  rw [shortfall, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) ≤ δ + (1 - δ) := le_add_tsub
    _ ≤ δ + mixMass μ g L / weight (fun _ ↦ eDist) L 0 := by gcongr

theorem shortfall_le_one {C : Type} (μ : ProbComp C) (g : C → Rev5 → E) (L : List (Rev5 × E)) :
    shortfall (fun _ ↦ eDist) μ g L ≤ 1 := tsub_le_self

/-- **`StepReveal` from the two hypotheses**: the hybrid with both tables simulated and the simulator are within
`δ + ε` on every distinguisher. -/
theorem stepReveal_of {δ ε : ℝ≥0∞} {Good : Statement → PhaseOut5 → Prop} (hm : RevealMass5 δ Good)
    (hp : PhaseGood5 ε Good) : StepReveal fun _ ↦ δ + ε := by
  classical
  intro stmt w hrel D Q _
  obtain ⟨t1, t2⟩ := trace_le_approx (fun _ ↦ eDist) coinsDist5 (revG5 stmt w) (fullProg5 circuit5 stmt D) simS₀
    weight_ne_zero5 (fun o ↦ o.1 = true)
  -- the expected shortfall
  have hsf : ∑' o, Pr{let y ← semL (fun _ ↦ eDist) (fullProg5 circuit5 stmt D) simS₀ []}[y = o] *
      shortfall (fun _ ↦ eDist) coinsDist5 (revG5 stmt w) o.2.2 ≤ δ + ε := by
    rw [fullProg5, PcsQuotient.EndToEnd.tsum_semL_step_ret]
    have hpt : ∀ o, Pr{let y ← semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) simS₀ []}[y = o] *
        shortfall (fun _ ↦ eDist) coinsDist5 (revG5 stmt w) o.2.2 ≤
        Pr{let y ← semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) simS₀ []}[y = o] *
          (δ + if Good stmt o.1 then 0 else 1) := by
      intro o
      by_cases ho : o ∈ support (semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) simS₀ [])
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
    refine le_of_eq_of_le ?_ (hp stmt)
    have hrun : (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run' simS₀ =
        (fun o ↦ o.1) <$> semL (fun _ ↦ eDist) (phaseProg5 circuit5 stmt) simS₀ [] := by
      show Prod.fst <$> (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run simS₀ = _
      rw [uniAns5_eq, interp_liftAns_run _ _ _ [], Functor.map_map]
    rw [hrun, prEvent_map, prEvent_eq_tsum_ite]
    refine tsum_congr fun o ↦ ?_
    split_ifs <;> simp_all
  have hhyb : Pr{let b ← hyb5 true true stmt w D}[b = true] =
      Pr{let y ← (coinsDist5 >>= fun c ↦ semL (fun q ↦ pure (revG5 stmt w c q)) (fullProg5 circuit5 stmt D)
        simS₀ [])}[y.1 = true] := by
    rw [hyb5_eq, prEvent_map]
  have hid : Pr{let b ← idealExperiment5 simS₀ simulator5 progOracle stmt D}[b = true] =
      Pr{let y ← semL (fun _ ↦ eDist) (fullProg5 circuit5 stmt D) simS₀ []}[y.1 = true] := by
    rw [ideal5_eq, prEvent_map]
  refine ⟨?_, ?_⟩
  · rw [hhyb, hid]
    exact t1.trans (by gcongr)
  · rw [hhyb, hid]
    exact t2.trans (by gcongr)

end

end V5z
