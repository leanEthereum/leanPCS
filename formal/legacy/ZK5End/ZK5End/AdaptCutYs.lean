-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3): the simulated prefix split as `AdaptCutFib` splits it, with the
-- chain answers averaged over the answers of given digests (WP-H's `ysSet`: the run before the opening reads the
-- chain answers only through their digests).
import ZK5End.AdaptCutStatic

/-!
# The simulated prefix split, the chain answers averaged over their digests: `within_of_ysClose`

`AdaptCutFib.within_of_fib` compares two continuations of the simulated prefix at every mask-free commitment `w`,
its chain answers `w.ys` fixed. That is enough where both continuations program only the opened leaves (C1, C2),
but not to compare them with `simOpen`'s programming of **every** leaf (C3): an environment may call `π` at an
unopened leaf's later chain inputs `next k (ys i k) row`, which only the chain answers' own randomness hides. The
prefix reads the chain answers only through their digests (`simCommitPre_split`: `sampleYs`, then `commitRest` on
`digestsOf ys`), so the experiment is a sum over the digests `d` and the rest of the commitment, of the continuation
**averaged over the chain answers with digests `d`** (`ysW`).

* **`tsum_simCommitPre`**: `simCommitPre`'s expectations, the chain answers drawn first (`ysDist`, a draw that
  reads no state: `indep_sampleYs`), then `commitRest` on their digests.
* **`YsClose k₀ k₁ GZ ε`**: at every commitment rest with `GZ z`, every answer `o`, `mid`'s output and state, the
  continuations' fibre sums (`fibSum`) averaged over the chain answers with digests `d` are within `ε` times the
  average's and the fibre's mass.
* **`within_of_ysClose`**: `YsClose` both ways gives the experiments within `ε + Pr[GZ z = false]`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (StateIndep coinsOf)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Expectations -/

section Exp

variable {α β δ : Type}

theorem tsum_bind_mul (A : ProbComp α) (B : α → ProbComp β) (g : β → ℝ≥0∞) :
    ∑' b, Pr{let x ← A >>= B}[x = b] * g b =
      ∑' a, Pr{let x ← A}[x = a] * ∑' b, Pr{let x ← B a}[x = b] * g b := by
  simp_rw [prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc]

theorem tsum_pure_mul (a : α) (g : α → ℝ≥0∞) :
    ∑' b, Pr{let x ← (pure a : ProbComp α)}[x = b] * g b = g a := by
  classical
  rw [tsum_eq_single a fun b hb ↦ by simp [Ne.symm hb]]
  simp

theorem mulL {a b c : ℝ≥0∞} (h : b ≤ c) : a * b ≤ a * c := by gcongr

open Classical in
/-- **Grouping a sum by a function's values.** -/
theorem tsum_group (f : α → ℝ≥0∞) (g : α → δ) :
    ∑' a, f a = ∑' d, ∑' a, if g a = d then f a else 0 := by
  classical
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (g a) fun d hd ↦ if_neg (Ne.symm hd), if_pos rfl]

end Exp

variable (L : V5zCore.Layout)

/-! ### The commitment after its chain answers -/

/-- **The digests** of the chain answers (`simCommit`'s leaf digests). -/
def digestsOf (ys : Array (Array KeccakState)) : Array Digest :=
  ys.map fun y ↦ MerkleHide.KeccakLeaf.keccakChain.out (y.getD 3 default)

/-- **The commitment after its chain answers**, from their digests: the levels, the root, the out-of-domain
point. -/
def commitRest (μ : ℕ) (dg : Array Digest) : StateT SimState ProbComp (List (Array Digest) × Digest × List E) := do
  let levels ← levelsM simPerm (height μ) dg
  let root : Digest := (levels.toArray.getD (height μ) #[]).getD 0 default
  let z ← oodPointWith simPerm μ root
  return (levels, root, z)

/-- The mask-free commitment of the chain answers `ys` and the rest `q`. -/
def mkPre (ys : Array (Array KeccakState)) (q : List (Array Digest) × Digest × List E) : SimPre :=
  ⟨ys, q.1, q.2.1, q.2.2⟩

@[simp] theorem mkPre_ys (ys : Array (Array KeccakState)) (q : List (Array Digest) × Digest × List E) :
    (mkPre ys q).ys = ys := rfl
@[simp] theorem mkPre_levels (ys : Array (Array KeccakState)) (q : List (Array Digest) × Digest × List E) :
    (mkPre ys q).levels = q.1 := rfl
@[simp] theorem mkPre_root (ys : Array (Array KeccakState)) (q : List (Array Digest) × Digest × List E) :
    (mkPre ys q).root = q.2.1 := rfl
@[simp] theorem mkPre_z (ys : Array (Array KeccakState)) (q : List (Array Digest) × Digest × List E) :
    (mkPre ys q).z = q.2.2 := rfl

/-- **`simCommitPre` reads the chain answers only through their digests.** -/
theorem simCommitPre_split (μ : ℕ) :
    simCommitPre μ = liftSim (sampleYs (2 ^ height μ)) >>= fun ys ↦
      commitRest μ (digestsOf ys) >>= fun q ↦ pure (mkPre ys q) := by
  simp only [simCommitPre, commitRest, digestsOf, mkPre, bind_assoc, pure_bind]

/-- The chain answers' law. -/
def ysDist (N : ℕ) : ProbComp (Array (Array KeccakState)) := simulateQ coinsOf (sampleYs N)

theorem indep_coinState : StateIndep (liftSim coinState) (simulateQ coinsOf coinState) := by
  simp only [liftSim, coinState, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure]
  exact (StateIndep.mapM' _ _ (fun _ ↦ PcsQuotient.EndToEnd.indep_coinWord progOracle prog_coin) _).bind'
    fun _ ↦ StateIndep.pure' _

/-- **The chain answers' draw reads no state.** -/
theorem indep_sampleYs (N : ℕ) : StateIndep (liftSim (sampleYs N)) (ysDist N) := by
  have h := indep_coinState
  simp only [liftSim, ysDist, sampleYs, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure] at h ⊢
  exact (StateIndep.mapM' _ _ (fun _ ↦ StateIndep.mapM' _ _ (fun _ ↦ h) _) _).bind' fun _ ↦ StateIndep.pure' _

/-- The chain answers' weights. -/
def ysP (N : ℕ) (ys : Array (Array KeccakState)) : ℝ≥0∞ := Pr{let x ← ysDist N}[x = ys]

open Classical in
/-- **The chain answers' weights on the digests `d`.** -/
def ysW (N : ℕ) (d : Array Digest) (ys : Array (Array KeccakState)) : ℝ≥0∞ :=
  if digestsOf ys = d then ysP N ys else 0

/-- **`simCommitPre`'s expectations**: the chain answers, then the rest on their digests. -/
theorem tsum_simCommitPre (μ : ℕ) (s₀ : SimState) (g : SimPre × SimState → ℝ≥0∞) :
    ∑' ws, Pr{let x ← (simCommitPre μ).run s₀}[x = ws] * g ws =
      ∑' ys, ysP (2 ^ height μ) ys * ∑' qs, Pr{let x ← (commitRest μ (digestsOf ys)).run s₀}[x = qs] *
        g (mkPre ys qs.1, qs.2) := by
  rw [simCommitPre_split, StateT.run_bind, indep_sampleYs _ s₀, bind_map_left, tsum_bind_mul]
  refine tsum_congr fun ys ↦ ?_
  congr 1
  rw [StateT.run_bind, tsum_bind_mul]
  refine tsum_congr fun qs ↦ ?_
  congr 1
  rw [StateT.run_pure]
  exact tsum_pure_mul _ g

/-- **Grouped by the digests.** -/
theorem tsum_simCommitPre_group (μ : ℕ) (s₀ : SimState) (g : SimPre × SimState → ℝ≥0∞) :
    ∑' ws, Pr{let x ← (simCommitPre μ).run s₀}[x = ws] * g ws =
      ∑' d, ∑' qs, Pr{let x ← (commitRest μ d).run s₀}[x = qs] *
        ∑' ys, ysW (2 ^ height μ) d ys * g (mkPre ys qs.1, qs.2) := by
  classical
  rw [tsum_simCommitPre, tsum_group _ digestsOf]
  refine tsum_congr fun d ↦ ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ys ↦ ?_
  by_cases h : digestsOf ys = d
  · rw [if_pos h]
    refine tsum_congr fun qs ↦ ?_
    simp only [ysW, h, ite_true]
    ring
  · rw [if_neg h]
    simp [ysW, h]

/-! ### The comparison -/

variable {σ : Type}

/-- **The continuations averaged over the chain answers of given digests**: at every commitment rest with `GZ z`,
every answer `o`, `mid`'s output `e` and state `s`, `k₀`'s fibre sums averaged over the chain answers with digests
`d` are at most `k₁`'s plus `ε` times the average's mass and the fibre's mass. -/
def YsClose (k₀ k₁ : PreOut L σ → StateT SimState ProbComp Bool) (D : Fin L.dataDim → K) (GZ : List E → Bool)
    (ε : ℝ≥0∞) : Prop :=
  ∀ (d : Array Digest) (q : List (Array Digest) × Digest × List E) (o : E) (e : Bool ⊕ (σ × Commitment × Claim))
    (s : SimState), GZ q.2.2 = true →
    ∑' ys, ysW (2 ^ height L.n) d ys * fibSum L k₀ D (mkPre ys q) o e s ≤
      ∑' ys, ysW (2 ^ height L.n) d ys * fibSum L k₁ D (mkPre ys q) o e s +
        ε * (∑' ys, ysW (2 ^ height L.n) d ys) * ∑ r ∈ fib L D q.2.2 o, μm L r

/-- `innerSum` averaged over the chain answers: `mid`'s run does not read them. -/
theorem tsum_ysW_innerSum (k : PreOut L σ → StateT SimState ProbComp Bool) (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (N : ℕ)
    (d : Array Digest) (q : List (Array Digest) × Digest × List E) (s₁ : SimState) :
    ∑' ys, ysW N d ys * innerSum L k D mid (mkPre ys q) s₁ =
      ∑ o ∈ answers L D q.2.2, ∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
        Pr{let x ← (liftSim (mid ⟨q.2.1, o⟩)).run s₁}[x = y] *
          ∑' ys, ysW N d ys * fibSum L k D (mkPre ys q) o y.1 y.2 := by
  unfold innerSum
  simp only [mkPre_z, mkPre_root]
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y ↦ tsum_congr fun ys ↦ ?_
  ring

/-- **One side**: `YsClose` gives the experiments within `ε + Pr[GZ z = false]`. -/
theorem le_of_ysClose (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (k₀ k₁ : PreOut L σ → StateT SimState ProbComp Bool) (GZ : List E → Bool) (ε : ℝ≥0∞)
    (h : YsClose L k₀ k₁ D GZ ε) (s₀ : SimState) :
    Pr{let b ← (preOne L true D mid >>= k₀).run' s₀}[b = true] ≤
      Pr{let b ← (preOne L true D mid >>= k₁).run' s₀}[b = true] +
        (ε + Pr{let ws ← (simCommitPre L.n).run s₀}[GZ ws.1.z = false]) := by
  classical
  set N := 2 ^ height L.n
  let g₂ : SimPre × SimState → ℝ≥0∞ := fun ws ↦
    innerSum L k₁ D mid ws.1 ws.2 + ε + if GZ ws.1.z = false then 1 else 0
  have hR : Pr{let b ← (preOne L true D mid >>= k₁).run' s₀}[b = true] +
      (ε + Pr{let ws ← (simCommitPre L.n).run s₀}[GZ ws.1.z = false]) =
      ∑' ws, Pr{let x ← (simCommitPre L.n).run s₀}[x = ws] * g₂ ws := by
    rw [prob_preOne_true, prEvent_eq_tsum_ite]
    simp only [g₂, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, mul_ite,
      mul_one, mul_zero]
    rw [add_assoc]
  rw [hR, prob_preOne_true, tsum_simCommitPre_group, tsum_simCommitPre_group]
  refine ENNReal.tsum_le_tsum fun d ↦ ENNReal.tsum_le_tsum fun qs ↦ mulL ?_
  set W := ∑' ys, ysW N d ys
  simp only [g₂, mkPre_z]
  by_cases hz : GZ qs.1.2.2 = true
  · have hz' : (GZ qs.1.2.2 = false) = False := by simp [hz]
    simp only [hz', ite_false, add_zero, mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    rw [tsum_ysW_innerSum, tsum_ysW_innerSum]
    calc ∑ o ∈ answers L D qs.1.2.2, ∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
          Pr{let x ← (liftSim (mid ⟨qs.1.2.1, o⟩)).run qs.2}[x = y] *
            ∑' ys, ysW N d ys * fibSum L k₀ D (mkPre ys qs.1) o y.1 y.2
        ≤ ∑ o ∈ answers L D qs.1.2.2, ∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
          Pr{let x ← (liftSim (mid ⟨qs.1.2.1, o⟩)).run qs.2}[x = y] *
            (∑' ys, ysW N d ys * fibSum L k₁ D (mkPre ys qs.1) o y.1 y.2 +
              ε * W * ∑ r ∈ fib L D qs.1.2.2 o, μm L r) :=
          Finset.sum_le_sum fun o _ ↦ ENNReal.tsum_le_tsum fun y ↦
            mulL (h d qs.1 o y.1 y.2 hz)
      _ = ∑ o ∈ answers L D qs.1.2.2, ∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
          Pr{let x ← (liftSim (mid ⟨qs.1.2.1, o⟩)).run qs.2}[x = y] *
            ∑' ys, ysW N d ys * fibSum L k₁ D (mkPre ys qs.1) o y.1 y.2 +
          ∑ o ∈ answers L D qs.1.2.2, (∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
            Pr{let x ← (liftSim (mid ⟨qs.1.2.1, o⟩)).run qs.2}[x = y]) *
              (ε * W * ∑ r ∈ fib L D qs.1.2.2 o, μm L r) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
          refine tsum_congr fun y ↦ ?_
          ring
      _ ≤ _ := by
          gcongr
          calc ∑ o ∈ answers L D qs.1.2.2, (∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
                Pr{let x ← (liftSim (mid ⟨qs.1.2.1, o⟩)).run qs.2}[x = y]) *
                  (ε * W * ∑ r ∈ fib L D qs.1.2.2 o, μm L r)
              ≤ ∑ o ∈ answers L D qs.1.2.2, ε * W * ∑ r ∈ fib L D qs.1.2.2 o, μm L r :=
                Finset.sum_le_sum fun o _ ↦ mul_le_of_le_one_left' (tsum_prEvent_le_one _)
            _ = ε * W := by rw [← Finset.mul_sum, sum_fib_mass, mul_one]
            _ = (∑' ys, ysW N d ys) * ε := mul_comm _ _
  · have hz' : (GZ qs.1.2.2 = false) = True := by simpa using hz
    simp only [hz', ite_true]
    refine ENNReal.tsum_le_tsum fun ys ↦ mulL ?_
    exact (innerSum_le_one L k₀ D mid _ qs.2).trans le_add_self

/-- **The experiments from `YsClose` both ways**: within `ε + Pr[GZ z = false]`. -/
theorem within_of_ysClose (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (k₀ k₁ : PreOut L σ → StateT SimState ProbComp Bool) (GZ : List E → Bool) (ε : ℝ≥0∞)
    (h₀ : YsClose L k₀ k₁ D GZ ε) (h₁ : YsClose L k₁ k₀ D GZ ε) (s₀ : SimState) :
    Within ((preOne L true D mid >>= k₀).run' s₀) ((preOne L true D mid >>= k₁).run' s₀)
      (ε + Pr{let ws ← (simCommitPre L.n).run s₀}[GZ ws.1.z = false]) :=
  ⟨le_of_ysClose L D mid k₀ k₁ GZ ε h₀ s₀, le_of_ysClose L D mid k₁ k₀ GZ ε h₁ s₀⟩

end

end V5z.StepWT

/-- info: 'V5z.StepWT.within_of_ysClose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.within_of_ysClose
