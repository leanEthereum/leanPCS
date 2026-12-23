-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `PostLam`, the after-`λ` coin bound): `AdaptCutFib`'s split of the simulated prefix for
-- expectations, the mask's weight, the cut's flag mask-free at good points, and the edges the prefix's runs add.
import ZK5End.AdaptCutFib
import ZK5End.SimCoinsPre
import ZK5End.IdealPre
import ZK5End.SurjZ

/-!
# The simulated prefix split over the answer, for expectations

* **`expect_preOne_true`**: `prob_preOne_true` (`AdaptCutFib.lean`) for any expectation: over the mask-free
  commitment `ws`, the answer `o`, `mid`'s output and state `y`, the continuation's expectation weighted over the
  answer's fibre `fib L D z o`.
* **`μm_eq`**: the mask's weight is `1 / |K^maskDim|`.
* **`flagOf_preOut_congr`**: when the masks are invisible at the good points, the cut's flag does not read the mask.
* **`liftSim_support_nil`**, **`simCommitPre_support`**: a run of at most `Q` calls from no programmed edge adds at
  most `Q` edges and programs none; the simulated commitment from `(E₀, [])` adds at most `2^height μ + μ` edges and
  programs none (`idealPre_support`'s count for the real run, `Adds` for any answer of the tracked queries).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore PcsQuotient.EndToEnd
open PcsQuotient.EndToEnd.FProg (interpWith interpWith_bind)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Runs that add few edges, for any answer of the tracked queries -/

section AddsWith

variable {A : Type} (P : KeccakState → StateT (Edges × A) ProbComp KeccakState)
  (hP : ∀ x, Adds (P x) (· = x) 1)

include hP in
/-- **The tree from a level of `2^k` nodes adds at most `2^k − 1` edges**, the tracked queries answered by `P`. -/
theorem adds_treeF_with : ∀ (k : ℕ) (level : Array Digest),
    Adds (interpWith P (treeF (A := A) k level)) (fun _ ↦ True) (2 ^ k - 1)
  | 0, level => by
    rw [show interpWith P (treeF (A := A) 0 level) = pure [level] from rfl]
    exact (adds_pure _).mono (fun _ h ↦ h) (Nat.zero_le _)
  | k + 1, level => by
    rw [show interpWith P (treeF (A := A) (k + 1) level) = parentsM edgePerm level (2 ^ k - 1) >>= fun up ↦
        P (pairX level (2 ^ k - 1)) >>= fun y ↦
          interpWith P (treeF k (up.push (digestOf y))) >>= fun rest ↦ pure (level :: rest) by
      simp only [treeF, interpWith, interpWith_bind]]
    have hk := Nat.one_le_two_pow (n := k)
    refine ((adds_parentsM level _).bind fun up ↦
      ((hP _).mono (fun _ _ ↦ trivial) le_rfl).bind fun y ↦
        (adds_treeF_with k _).bind fun rest ↦ adds_pure _).mono (fun _ h ↦ h) ?_
    rw [pow_succ]
    omega

include hP in
/-- **Tracked one-query coordinates** add one edge a coordinate, at its input. -/
theorem adds_listF_with {β : Type} (X : ℕ → KeccakState) (G : KeccakState → β) : ∀ l : List ℕ,
    Adds (interpWith P (listF (A := A) l fun j ↦ FProg.q (X j) fun y ↦ .ret (G y))) (fun x ↦ ∃ j, x = X j)
      l.length
  | [] => adds_pure _
  | j :: l => by
    have he : interpWith P (listF (A := A) (j :: l) fun j ↦ FProg.q (X j) fun y ↦ .ret (G y)) =
        (P (X j) >>= fun y ↦ pure (G y)) >>= fun c ↦
          interpWith P (listF l fun j ↦ FProg.q (X j) fun y ↦ .ret (G y)) >>= fun cs ↦ pure (c :: cs) := by
      simp only [listF, interpWith_bind, interpWith]
    rw [he]
    refine ((((hP _).mono (fun x hx ↦ ⟨j, hx⟩) le_rfl).bind fun y ↦ adds_pure _).bind fun c ↦
      (adds_listF_with X G l).bind fun cs ↦ adds_pure _).mono (fun _ h ↦ h) ?_
    simp only [List.length_cons]
    omega

include hP in
/-- **The out-of-domain block adds at most `n` edges.** -/
theorem adds_oodF_with (n : ℕ) (r : Digest) :
    Adds (interpWith P (oodF (A := A) n r)) (fun x ↦ ∃ j, x = oodX n r j) n := by
  rw [oodF_eq]
  have := adds_listF_with P hP (oodX n r) (fun y ↦ laneE (digestOf y)) (List.range n)
  rwa [List.length_range] at this

include hP in
/-- **The simulated commitment's program adds at most `2^height μ + μ` edges** (the tracked queries answered by
`P`), the extra component kept. -/
theorem adds_simPreF_with (μ : ℕ) :
    ∀ s, ∀ p ∈ support ((interpWith P (simPreF (A := A) μ)).run s),
      p.2.2 = s.2 ∧ p.2.1.length ≤ s.1.length + (2 ^ height μ + μ) := by
  intro s p hp
  have hA : Adds (interpWith P (simPreF (A := A) μ)) (fun _ ↦ True)
      (0 + (0 + (2 ^ height μ - 1 + (μ + 0)))) := by
    simp only [simPreF, interpWith, interpWith_bind]
    exact (adds_fix fun s p hp ↦ (mem_leafList hp).1).bind fun pre ↦
      (adds_fix fun s p hp ↦ mem_indep indep_leafStates hp).bind fun u ↦
        (adds_treeF_with P hP _ _).bind fun levels ↦
          ((adds_oodF_with P hP μ _).mono (fun _ _ ↦ trivial) le_rfl).bind fun z ↦ adds_pure _
  obtain ⟨h2, hl, -⟩ := hA s p hp
  have h1 := Nat.one_le_two_pow (n := height μ)
  exact ⟨h2, by omega⟩

end AddsWith

/-! ### (A4) The edges of the prefix's runs -/

/-- **A run of at most `Q` calls from no programmed edge** adds at most `Q` edges and programs none. -/
theorem liftSim_support_nil {α : Type} (oa : OracleComp RandomPermutationOracles α) (Q : ℕ)
    (hQ : QueryCostAtMost oa permutationCallCost Q) (s : SimState) (hs : s.2 = []) :
    ∀ y ∈ support ((liftSim oa).run s), y.2.2 = [] ∧ y.2.1.length ≤ s.1.length + Q := fun y hy ↦
  have h := GlueW.liftSim_len oa Q hQ s y hy
  ⟨h.2.trans hs, h.1⟩

/-- **The simulated commitment from `(E₀, [])`** adds at most `2^height μ + μ` edges and programs none. -/
theorem simCommitPre_support (μ : ℕ) (E₀ : Edges) :
    ∀ ws ∈ support ((simCommitPre μ).run (E₀, [])),
      ws.2.2 = [] ∧ ws.2.1.length ≤ E₀.length + 2 ^ height μ + μ := by
  intro ws hws
  rw [simCommitPre_run_eq] at hws
  obtain ⟨h2, hl⟩ := adds_simPreF_with (A := PermutationEdges KeccakState) edgePerm (fun x ↦ adds_edgePerm x) μ
    _ ws hws
  exact ⟨h2, by change ws.2.1.length ≤ E₀.length + _ at hl; omega⟩

variable (L : V5zCore.Layout)

/-! ### (A1) The split, for expectations -/

/-- **The split of the simulated prefix's expectations** over the mask-free commitment and the answer
(`prob_preOne_true` for any function of the continuation's output). -/
theorem expect_preOne_true {σ γ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (k : PreOut L σ → StateT SimState ProbComp γ) (F : γ → ℝ≥0∞) (s₀ : SimState) :
    expect ((preOne L true D mid >>= k).run' s₀) F =
      ∑' ws : SimPre × SimState, Pr{let x ← (simCommitPre L.n).run s₀}[x = ws] *
        ∑ o ∈ answers L D ws.1.z, ∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
          Pr{let x ← (liftSim (mid ⟨ws.1.root, o⟩)).run ws.2}[x = y] *
            ∑ r ∈ fib L D ws.1.z o, μm L r * expect ((k (preOut L ws.1 r o y.1)).run' y.2) F := by
  classical
  rw [preOne_true_eq]
  simp only [bind_assoc, pure_bind]
  rw [run'_bind_eq, indep_sampleWords L.maskDim s₀, bind_map_left, expect_bind]
  simp_rw [run'_bind_eq, expect_bind]
  conv_lhs => enter [1, r]; rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ws ↦ ?_
  simp only [mul_left_comm _ (Pr{let x ← (simCommitPre L.n).run s₀}[x = ws])]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_fintype, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := answers L D ws.1.z)
    (g := fun r ↦ ansOf L D r ws.1.z) (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r))]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  unfold fib
  rw [Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2]]
  exact (V5zCore.PlainZkTable.sum_tsum_swap _ _ _ _)

/-! ### (A2) The mask's weight -/

/-- **The mask's weight** is `1 / |K^maskDim|`. -/
theorem μm_eq (r : Fin L.maskDim → K) : μm L r = ((Fintype.card (Fin L.maskDim → K) : ℝ≥0∞))⁻¹ := by
  have h := sum_μm L
  rw [Finset.sum_congr rfl fun r' _ ↦ μm_const L r' r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left h

/-! ### (A3) The cut's flag does not read the mask -/

/-- **The cut's flag is mask-free** when the masks are invisible at the good points: at a good point the value is
the data's, at another the claim is bad for every mask. -/
theorem flagOf_preOut_congr (good : List E → Prop) (hinv : MasksInvisibleAt L good) {σ : Type}
    (D : Fin L.dataDim → K) (w : SimPre) (o : E) (e : Bool ⊕ (σ × Commitment × Claim))
    (r r' : Fin L.maskDim → K) :
    flagOf L good D (preOut L w r o e) = flagOf L good D (preOut L w r' o e) := by
  classical
  rcases e with b | ⟨st, c, claim⟩
  · rfl
  · by_cases hg : good claim.point
    · have hv : ∀ ρ, tableEval (L.table D ρ).toArray claim.point = tableEval (L.dataOf D).toArray claim.point :=
        fun ρ ↦ by
          rw [show L.table D ρ = L.dataOf D + L.maskOf ρ from rfl, V5z.Solve.tableEval_add, hinv _ ρ hg, add_zero]
      simp only [flagOf, preOut, BadOne, BadOpen, hv]
    · simp [flagOf, preOut, BadOne, BadOpen, hg]

end

end V5z.StepWT

/-- info: 'V5z.StepWT.expect_preOne_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.expect_preOne_true

/-- info: 'V5z.StepWT.μm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.μm_eq

/-- info: 'V5z.StepWT.flagOf_preOut_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagOf_preOut_congr

/-- info: 'V5z.StepWT.liftSim_support_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.liftSim_support_nil

/-- info: 'V5z.StepWT.simCommitPre_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simCommitPre_support
