-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): the grinding core `CoreGrind` (`SimCoinsPre.lean`) from the
-- run after the commitment (`RestGrind`) and three facts of the simulated commitment's ideal run (`IdealPreFacts`).
import ZK5End.SimCoinsPre

/-!
# The grinding core from the run after the commitment

`CoreGrind` bounds `E[g z λ]` over `lamRun` (the simulated commitment `simCommitPre`, then `lamRest`: `mid` and the
opening up to `λ`). The commitment is `simPreF`'s real run (`simCommitPre_run_eq`), within `εz` of its ideal run
(`close`, `badB_simPreF`), whose tracked answers are independent uniform states: the out-of-domain point is
uniform and the root is the digest of a uniform state drawn after every input but the out-of-domain ones.

* **`RootIn x root`**: `x` is the first block of a claim's bytes on a commitment to `root` (any answer, any claim);
  **`RootFresh E root`**: no input of `E` is one (the claim's Keccak-256 starts at a fresh call).
* **`RestGrind L εr`**: after any commitment `w` whose root is fresh in the edges `E` (at most `M` of them), for
  every `mid` of at most `Q` calls, `E[g z λ]` over `lamRest` is at most `(Q + 1) avgL g w.z + εr Q M`
  (`avgL g z`: the average of `g z` over `λ`).
* **`IdealPreFacts μ εroot`**: the ideal run of `simPreF μ` from `(E₀, [])` adds at most `2^height μ + μ` edges and
  programs none; its root is fresh but with probability `εroot Qpre` (`|E₀| ≤ Qpre`); `E[avgL g z] ≤ avgZL g`.
* **`coreGrind_of`**: `CoreGrind L (εz L.n Qpre + εroot Qpre + εr Q (Qpre + 2^height L.n + L.n))`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore WhirView PcsQuotient.EndToEnd
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Fresh roots, averages over `λ` -/

/-- **A first block of a claim on a commitment to `root`**: the input of the first call of Keccak-256 of the bytes
of some claim on some commitment with root `root`. -/
def RootIn (x : KeccakState) (root : Digest) : Prop :=
  ∃ (a : E) (claim : Claim), Zk5FS.firstBlock (pcsClaimBytes ⟨root, a⟩ claim) = x

/-- **The root is fresh in the edges**: no input of `Eg` is a first block of a claim on it. -/
def RootFresh (Eg : Edges) (root : Digest) : Prop := ∀ e ∈ Eg, ¬ RootIn e.1 root

/-- The out-of-domain point as the coins' `z`. -/
def zf {n : ℕ} (z : List E) : Fin 1 → Fin n → E := fun _ i ↦ z.getD i 0

/-- **The average of `g z` over `λ`.** -/
def avgL {n : ℕ} (g : (Fin 1 → Fin n → E) → E → ℝ≥0∞) (z : List E) : ℝ≥0∞ :=
  (∑ lam, g (zf z) lam) / Fintype.card E

variable (L : V5zCore.Layout)

/-! ### The two statements -/

/-- **The run after the commitment**: from edges `Eg` (at most `M`) in which the commitment's root is fresh, every
`mid` of at most `Q` calls and every committed answer `o`, `E[g z λ] ≤ (Q + 1) avgL g w.z + εr Q M`. -/
def RestGrind (εr : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (Q M : ℕ) (Eg : Edges) (w : SimPre) (o : List E → E) (g : (Fin 1 → Fin L.n → E) → E → ℝ≥0∞),
    (∀ z lam, g z lam ≤ 1) → Eg.length ≤ M → RootFresh Eg w.root →
    (∀ c, QueryCostAtMost (mid c) permutationCallCost Q) →
      expect ((lamRest L w o mid).run' (Eg, [])) (lamVal g) ≤ (Q + 1) * avgL g w.z + εr Q M

/-- The simulated commitment's ideal run from `(E₀, [])`. -/
abbrev idealPre (μ : ℕ) (E₀ : Edges) : ProbComp (SimPre × SimState) :=
  (interpI (simPreF (A := PermutationEdges KeccakState) μ)).run (E₀, [])

/-- **Three facts of the simulated commitment's ideal run**: at most `2^height μ + μ` edges added and none
programmed; the root fresh but with probability `εroot Qpre`; the out-of-domain point's average of `avgL g` at
most `avgZL g`. -/
def IdealPreFacts (μ : ℕ) (εroot : ℕ → ℝ≥0∞) : Prop :=
  (∀ (E₀ : Edges), ∀ p ∈ support (idealPre μ E₀), p.2.1.length ≤ E₀.length + 2 ^ height μ + μ ∧ p.2.2 = []) ∧
  (∀ (Qpre : ℕ) (E₀ : Edges), E₀.length ≤ Qpre →
    Pr{let p ← idealPre μ E₀}[¬ RootFresh p.2.1 p.1.root] ≤ εroot Qpre) ∧
  (∀ (E₀ : Edges) (g : (Fin 1 → Fin μ → E) → E → ℝ≥0∞), (∀ z lam, g z lam ≤ 1) →
    expect (idealPre μ E₀) (fun p ↦ avgL g p.1.z) ≤ avgZL g)

/-! ### The core from the two -/

theorem lamVal_le_one {n : ℕ} (g : (Fin 1 → Fin n → E) → E → ℝ≥0∞) (hg : ∀ z lam, g z lam ≤ 1)
    (o : Option (List E × E)) : lamVal g o ≤ 1 := by
  rcases o with _ | ⟨z, lam⟩
  · exact zero_le
  · exact hg _ _

theorem expect_le_one {α : Type} (X : ProbComp α) (F : α → ℝ≥0∞) (hF : ∀ a, F a ≤ 1) : expect X F ≤ 1 :=
  expect_le_const X F 1 fun a _ ↦ hF a

theorem expect_add {α : Type} (X : ProbComp α) (F G : α → ℝ≥0∞) :
    expect X (fun a ↦ F a + G a) = expect X F + expect X G := by
  unfold expect
  simp only [mul_add]
  exact ENNReal.tsum_add

theorem expect_const_mul {α : Type} (X : ProbComp α) (c : ℝ≥0∞) (F : α → ℝ≥0∞) :
    expect X (fun a ↦ c * F a) = c * expect X F := by
  unfold expect
  simp only [mul_left_comm _ c]
  exact ENNReal.tsum_mul_left

theorem expect_mono {α : Type} (X : ProbComp α) (F G : α → ℝ≥0∞) (h : ∀ a ∈ support X, F a ≤ G a) :
    expect X F ≤ expect X G := by
  unfold expect
  refine ENNReal.tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ support X
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [prEvent_eq_of_not_mem ha, zero_mul, zero_mul]

theorem expect_ind {α : Type} (X : ProbComp α) (P : α → Prop) [DecidablePred P] :
    expect X (fun a ↦ if P a then 1 else 0) = Pr{let a ← X}[P a] := by
  classical
  unfold expect
  rw [prEvent_eq_tsum_ite]
  refine tsum_congr fun a ↦ ?_
  by_cases h : P a <;> simp [h]

theorem expect_const {α : Type} (X : ProbComp α) (c : ℝ≥0∞) : expect X (fun _ ↦ c) = c := by
  unfold expect
  rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem badB_step_ret {β : Type} (m : StateT SimState ProbComp β) (s : SimState) :
    badB (.step m FProg.ret : FProg (PermutationEdges KeccakState) β) s = 0 := by
  rw [badB]
  simp [badB]

/-- **The grinding core** from the run after the commitment and the commitment's ideal run. -/
theorem coreGrind_of (hh : 1 ≤ height L.n) (hn : L.n ≤ 256) {εr : ℕ → ℕ → ℝ≥0∞} {εroot : ℕ → ℝ≥0∞}
    (hR : RestGrind L εr) (hI : IdealPreFacts L.n εroot) :
    CoreGrind L (fun Q Qpre ↦ εz L.n Qpre + εroot Qpre + εr Q (Qpre + 2 ^ height L.n + L.n)) := by
  classical
  intro σ mid Q Qpre E₀ hE hQ o g hg
  obtain ⟨hsz, hroot, havg⟩ := hI
  set REST : SimPre → FProg (PermutationEdges KeccakState) (Option (List E × E)) :=
    fun w ↦ .step (lamRest L w o mid) FProg.ret with hREST
  set P := (simPreF (A := PermutationEdges KeccakState) L.n).bind REST with hP
  set M := Qpre + 2 ^ height L.n + L.n with hM
  -- The real run is `P`'s.
  have hreal : (lamRun L o mid).run' (E₀, []) = Prod.fst <$> (interpR P).run (E₀, []) := by
    unfold lamRun
    rw [StateT.run'_eq, StateT.run_bind, simCommitPre_run_eq, hP,
      show interpR ((simPreF (A := PermutationEdges KeccakState) L.n).bind REST) =
        (interpR (simPreF (A := PermutationEdges KeccakState) L.n) >>= fun b ↦ interpR (REST b) :
          StateT SimState ProbComp _) from FProg.interpWith_bind _ _ _,
      StateT.run_bind]
    simp only [map_bind]
    congr 1
    funext p
    simp [hREST, FProg.interpWith]
  -- Its cost.
  have hbad : badB P (E₀, []) ≤ εz L.n Qpre := by
    have := badB_simPreF M L.n hh hn REST (E₀, []) (by simp only [hM]; omega) 0
      (fun p s' _ ↦ le_of_eq (badB_step_ret _ _))
    rw [add_zero] at this
    exact this
  -- The ideal run.
  have hideal : expect ((interpI P).run (E₀, [])) (lamVal g ∘ Prod.fst) =
      expect (idealPre L.n E₀) (fun p ↦ expect ((lamRest L p.1 o mid).run' p.2) (lamVal g)) := by
    rw [hP, show interpI ((simPreF (A := PermutationEdges KeccakState) L.n).bind REST) =
        (interpI (simPreF (A := PermutationEdges KeccakState) L.n) >>= fun b ↦ interpI (REST b) :
          StateT SimState ProbComp _) from FProg.interpWith_bind _ _ _,
      StateT.run_bind, expect_bind]
    unfold expect
    refine tsum_congr fun p ↦ congrArg _ ?_
    simp only [hREST, FProg.interpWith, StateT.run_bind, StateT.run_pure, bind_pure]
    rw [StateT.run'_eq, ← expect, ← expect, expect_map]
  have hclose := close P (E₀, []) (lamVal g ∘ Prod.fst) fun a ↦ lamVal_le_one g hg a.1
  rw [hreal, expect_map]
  refine le_trans (b := expect ((interpI P).run (E₀, [])) (lamVal g ∘ Prod.fst) + εz L.n Qpre)
    (hclose.trans (add_le_add le_rfl hbad)) ?_
  rw [hideal]
  -- Each ideal commitment.
  have hpt : ∀ p ∈ support (idealPre L.n E₀), expect ((lamRest L p.1 o mid).run' p.2) (lamVal g) ≤
      (Q + 1) * avgL g p.1.z + εr Q M + (if ¬ RootFresh p.2.1 p.1.root then 1 else 0) := by
    intro p hp
    obtain ⟨hl, h2⟩ := hsz E₀ p hp
    have hs : p.2 = (p.2.1, []) := Prod.ext rfl h2
    by_cases hf : RootFresh p.2.1 p.1.root
    · rw [if_neg (not_not.2 hf), add_zero, hs]
      exact hR mid Q M p.2.1 p.1 o g hg (by simp only [hM]; omega) hf hQ
    · rw [if_pos hf]
      exact (expect_le_one _ _ (lamVal_le_one g hg)).trans le_add_self
  calc expect (idealPre L.n E₀) (fun p ↦ expect ((lamRest L p.1 o mid).run' p.2) (lamVal g)) + εz L.n Qpre
      ≤ expect (idealPre L.n E₀) (fun p ↦ (Q + 1) * avgL g p.1.z + εr Q M +
          (if ¬ RootFresh p.2.1 p.1.root then 1 else 0)) + εz L.n Qpre :=
        add_le_add (expect_mono _ _ _ hpt) le_rfl
    _ = ((Q + 1) * expect (idealPre L.n E₀) (fun p ↦ avgL g p.1.z) + εr Q M +
          Pr{let p ← idealPre L.n E₀}[¬ RootFresh p.2.1 p.1.root]) + εz L.n Qpre := by
        have hi := expect_ind (idealPre L.n E₀) (fun p ↦ ¬ RootFresh p.2.1 p.1.root)
        rw [expect_add, expect_add, expect_const_mul, expect_const]
        congr 2
    _ ≤ ((Q + 1) * avgZL g + εr Q M + εroot Qpre) + εz L.n Qpre := by
        gcongr
        · exact havg E₀ g hg
        · exact hroot Qpre E₀ hE
    _ = (Q + 1) * avgZL g + (εz L.n Qpre + εroot Qpre + εr Q M) := by ring

end

end V5z.StepWT

/-- info: 'V5z.StepWT.coreGrind_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.coreGrind_of
