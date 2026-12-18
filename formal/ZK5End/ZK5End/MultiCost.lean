-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs): the calls of the honest prover, of the simulator as a free program, of a flattened
-- distinguisher and of its emulation. The block counts are `StepWTCost`'s, `AdaptGlueT`'s, `AdaptGlueW`'s and
-- `TightSteps`'; leanerVM `mumbai` (6175f1a0, MIT OR Apache-2.0): `QueryCostAtMost`, `isWeightBound_simulateQ`.
import ZK5End.MultiFree
import ZK5End.TightSteps

/-!
# The calls of several proofs

* **The honest prover** (`pcsAnswer` over plain WHIR) makes at most **`Creal = 1,266,385,798 < 2^31`** calls of
  `π`, `π⁻¹` (`queryCost_pcsAnswer`): the index's, `W`'s and `T`'s commitments (`comCost 24, 26, 28`), the
  transcript's ten, and the three openings (`qpo24T`, `qpo26T`, `qpo28T`; the claims clamped, `reduceWith5_bind_clamp`).
* **The simulator as a free program** (`simFree`) makes at most **`Csim = 1,224,442,758 < 2^31`** calls of `π`
  (`costPi_simFree`): the index's commitment, two simulated commitments (`2^21 + 26`, `2^23 + 28`: the tree's nodes
  and the out-of-domain point), the transcript's ten, three openings; and programs at most
  **`Pmax = 4 · (2^21 + 2^23) = 41,943,040 < 2^26`** edges (`costProg_simFree`): four a revealed leaf.
* **A flattened distinguisher** of at most `k` requests and `Q` calls: `Q + k · Csim` calls (`costPi_flat`),
  `k · Pmax` programmed edges (`costProg_flat`); **its emulation** (`emulRun`): `Q + k · Csim` calls of `π`, `π⁻¹`
  (`queryCost_emulRun`, from `queryCost_layerF`: the layer makes at most one call a call of the free program).
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.StepWT (MH simHom QCR QCR.bind_le qcr_pure queryCost_commitmentWith queryCost_keccak256
  queryCost_reduceWith5 queryCost_preT queryCost_midT queryCost_coinWord
  qcr_of_sampleWords_eq qpo24T qpo26T qpo28T
  queryCost_proveClaimWith24T queryCost_proveClaimWith26T queryCost_proveClaimWith28T qpo24T_eq qpo26T_eq qpo28T_eq
  clampN clampR clampN_length reduceWith5_bind_clamp circuit5_logRows midT_clamp proveWithPcs5_splitT
  )
open V5z.StepWT.GlueW (queryCost_sampleYs queryCost_levelsM queryCost_oodPointWith queryCost_fakeTable
  length_flatMap_edges length_revList)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ### Weights: general facts -/

section General

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}

theorem qca_pure (a : α) (w : ι → ℕ) (n : ℕ) : QueryCostAtMost (pure a : OracleComp spec α) w n :=
  isWeightBound_pure _ _ _

theorem qca_bind_zero {X : OracleComp spec α} {f : α → OracleComp spec β} {w : ι → ℕ} {b : ℕ}
    (hX : QueryCostAtMost X w 0) (hf : ∀ x, QueryCostAtMost (f x) w b) : QueryCostAtMost (X >>= f) w b :=
  (hX.bind hf).mono (by omega)

theorem qca_map {X : OracleComp spec α} (g : α → β) {w : ι → ℕ} {n : ℕ} (hX : QueryCostAtMost X w n) :
    QueryCostAtMost (g <$> X) w n := by
  rw [map_eq_bind_pure_comp]
  exact (hX.bind (b := 0) fun _ ↦ qca_pure _ _ _).mono (by omega)

/-- **A weight scaled**: `c` times the weight, `c` times the bound. -/
theorem qca_scale (c : ℕ) {X : OracleComp spec α} {w : ι → ℕ} {n : ℕ} (h : QueryCostAtMost X w n) :
    QueryCostAtMost X (fun t ↦ c * w t) (c * n) := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h ⊢
    refine ⟨Nat.mul_le_mul_left c h.1, fun u ↦ ?_⟩
    have e : c * n - c * w t = c * (n - w t) := (Nat.mul_sub c n (w t)).symm
    rw [e]
    exact ih u (h.2 u)

/-- **Two weights added**: the bounds add (on every path). -/
theorem qca_add {X : OracleComp spec α} {w₁ w₂ : ι → ℕ} {a b : ℕ} (h₁ : QueryCostAtMost X w₁ a)
    (h₂ : QueryCostAtMost X w₂ b) : QueryCostAtMost X (fun t ↦ w₁ t + w₂ t) (a + b) := by
  induction X using OracleComp.inductionOn generalizing a b with
  | pure x => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h₁ h₂ ⊢
    refine ⟨by omega, fun u ↦ ((ih u (h₁.2 u) (h₂.2 u)).mono (by omega))⟩

end General

/-! ### Coins are free -/

theorem queryCost_coinE : QCR coinE 0 := by
  unfold coinE
  exact queryCost_coinWord.bind_le (b := 0) (fun _ ↦ queryCost_coinWord.bind_le (b := 0)
    (fun _ ↦ queryCost_coinWord.bind_le (b := 0) (fun _ ↦ qcr_pure _ _) le_rfl) le_rfl) le_rfl

/-- The coins' draw is free (stated with the draw named: at the closed sizes the elaborator would reduce the cost
statement). -/
theorem qcr_of_sampleCoins5_eq {X : OracleComp RandomPermutationOracles Coins5} (h : V5z.sampleCoins5 = X) :
    QCR X 0 := by
  subst h
  unfold V5z.sampleCoins5
  generalize hX : sampleWords padRows = X
  generalize hM : sampleWords wLayout.maskDim = M
  generalize hT : sampleWords tLayout.maskDim = T
  exact (qcr_of_sampleWords_eq hX).bind_le (b := 0) (fun _ ↦ (qcr_of_sampleWords_eq hX).bind_le (b := 0)
    (fun _ ↦ (qcr_of_sampleWords_eq hX).bind_le (b := 0) (fun _ ↦ (qcr_of_sampleWords_eq hM).bind_le (b := 0)
      (fun _ ↦ (qcr_of_sampleWords_eq hT).bind_le (b := 0) (fun _ ↦ qcr_pure _ _) le_rfl) le_rfl) le_rfl)
    le_rfl) le_rfl

/-! ### The honest prover -/

/-- **The honest prover's calls**: the three commitments, the transcript's ten, the three openings. -/
def Creal : ℕ :=
  E2ECompleteness.Pcs.Cost.comCost 24 + E2ECompleteness.Pcs.Cost.comCost 26 + 2 +
    E2ECompleteness.Pcs.Cost.comCost 28 + 8 + qpo26T + qpo24T + qpo28T

theorem Creal_eq : Creal = 1266385798 := by
  unfold Creal
  rw [qpo24T_eq, qpo26T_eq, qpo28T_eq]
  simp only [E2ECompleteness.Pcs.Cost.comCost]
  norm_num

theorem Creal_lt : Creal < 2 ^ 31 := by
  rw [Creal_eq]
  norm_num

theorem queryCost_realCommit (μ : ℕ) (t : Array K) :
    QCR ((realPcs queryPermutation nonceFuel).commit μ t) (E2ECompleteness.Pcs.Cost.comCost μ) := by
  show QCR (do
    let (tree, c) ← commitmentWith queryPermutation μ t
    return ((tree, t), c)) _
  refine QCR.bind_le (queryCost_commitmentWith μ t) (b := 0) (fun x ↦ ?_) (by omega)
  rcases x with ⟨a, b⟩
  exact qcr_pure _ _

theorem queryCost_realOpen {q : ℕ} (h : Tree × Array K) (c : Commitment) (cl : Claim)
    (hq : ∀ tree table, QCR (proveClaimWith queryPermutation nonceFuel tree table c cl) q) :
    QCR ((realPcs queryPermutation nonceFuel).openClaim h c cl) q :=
  hq h.1 h.2

/-- **The honest prover over plain WHIR makes at most `Creal` calls.** -/
theorem queryCost_proveWithPcs5_real (stmt : Statement) (cells₀ : Array K) (coins : RunCoins) :
    QCR (proveWithPcs5 queryPermutation (realPcs queryPermutation nonceFuel) nonceFuel circuit5 stmt cells₀ coins)
      Creal := by
  rw [proveWithPcs5_splitT]
  have hb : Creal = E2ECompleteness.Pcs.Cost.comCost circuit5.cellVars +
      (E2ECompleteness.Pcs.Cost.comCost (circuit5.cellVars + 2) + (2 +
      (E2ECompleteness.Pcs.Cost.comCost (circuit5.cellVars + 4) + (8 + (qpo26T + (qpo24T + qpo28T)))))) := by
    simp only [V5z.StepWT.circuit5_cellVars, Creal, Nat.reduceAdd]
    omega
  rw [hb]
  refine (queryCost_commitmentWith _ _).bind fun x ↦ ?_
  rcases x with ⟨indexTree, index⟩
  try dsimp only
  refine (queryCost_realCommit _ _).bind fun x ↦ ?_
  rcases x with ⟨wTree, wCom⟩
  try dsimp only
  refine (queryCost_preT _ _ _ _ _ _ _).bind fun x ↦ ?_
  rcases x with _ | ⟨st, dt⟩
  · exact qcr_pure _ _
  try dsimp only
  refine (queryCost_realCommit _ _).bind fun x ↦ ?_
  rcases x with ⟨tTree, tCom⟩
  try dsimp only
  rw [midT_clamp]
  refine (queryCost_midT _ _ _ _ _ _ _ _).bind fun x ↦ ?_
  rcases x with _ | ⟨proof, r⟩
  · exact qcr_pure _ _
  dsimp only [Option.map]
  refine (queryCost_realOpen (q := qpo26T) _ _ _ fun tree table ↦
    queryCost_proveClaimWith26T tree table _ _ (clampN_length 26 _)).bind fun x ↦ ?_
  rcases x with _ | oW
  · exact qcr_pure _ _
  try dsimp only
  refine (queryCost_proveClaimWith24T _ _ _ _ (clampN_length 24 _)).bind fun x ↦ ?_
  rcases x with _ | oσ
  · exact qcr_pure _ _
  try dsimp only
  refine ((queryCost_realOpen (q := qpo28T) _ _ _ fun tree table ↦
    queryCost_proveClaimWith28T tree table _ _ (clampN_length 28 _)).bind (b := 0) fun x ↦ ?_).mono (by omega)
  rcases x with _ | oT
  · exact qcr_pure _ _
  · exact qcr_pure _ _

/-- **The real answer to a request makes at most `Creal` calls of `π`, `π⁻¹`.** -/
theorem queryCost_pcsAnswer (r : Statement × Secret) :
    QueryCostAtMost (pcsAnswer (realPcs queryPermutation nonceFuel) r) permutationCallCost Creal := by
  unfold pcsAnswer
  split
  · generalize hS : V5z.sampleCoins5 = S
    refine QCR.bind_le (a := 0) (b := Creal) (qcr_of_sampleCoins5_eq hS) (fun coins ↦ ?_) (by omega)
    exact queryCost_proveWithPcs5_real _ _ _
  · exact qcr_pure _ _

/-! ### Weights on the free spec -/

/-- **A weight on the free spec**: coins free, a call of `π`, `π⁻¹` at most `c`, a programming at most `d` an
edge. -/
structure WtF (w : FSpec.Domain → ℕ) (c d : ℕ) : Prop where
  coin : ∀ n, w (.inl (.inl n)) = 0
  perm : ∀ q, w (.inl (.inr q)) ≤ c
  prog : ∀ V, w (.inr (.inl V)) ≤ d * V.length

theorem wtF_pi : WtF costPiF 1 0 where
  coin _ := rfl
  perm _ := le_rfl
  prog _ := by simp [costPiF]

theorem wtF_prog : WtF costProgF 0 1 where
  coin _ := rfl
  perm _ := le_rfl
  prog _ := by simp [costProgF]

section Lift

variable {w : FSpec.Domain → ℕ} {c d : ℕ} (hw : WtF w c d)
include hw

/-- **A computation of the model, lifted**: `c` a call. -/
theorem liftCost {α : Type} {X : OracleComp RandomPermutationOracles α} {n : ℕ} (h : QCR X n) :
    QueryCostAtMost (simulateQ rpoLift X) w (c * n) := by
  refine isWeightBound_simulateQ rpoLift (fun t ↦ c * permutationCallCost t) w (fun t ↦ ?_) (qca_scale c h)
  rcases t with n | q
  · exact (isWeightBound_query w (.inl (.inl n))).mono (by rw [hw.coin]; exact Nat.zero_le _)
  · exact (isWeightBound_query w (.inl (.inr q))).mono (by simpa [permutationCallCost] using hw.perm q)

theorem liftCost0 {α : Type} {X : OracleComp RandomPermutationOracles α} (h : QCR X 0) :
    QueryCostAtMost (simulateQ rpoLift X) w 0 :=
  (liftCost hw h).mono (by simp)

end Lift

theorem simHom_queryPermutation : (fun x ↦ (simHom rpoLift).app (queryPermutation x)) = freeOps.F := by
  funext x
  simp [simHom, queryPermutation, freeOps]

open V5z.StepWT in
theorem freeOps_commitmentWith (μ : ℕ) (t : Array K) :
    commitmentWith freeOps.F μ t = simulateQ rpoLift (commitmentWith queryPermutation μ t) := by
  rw [← simHom_queryPermutation]
  exact (commitmentWith_hom (simHom rpoLift) queryPermutation μ t).symm

open V5z.StepWT in
theorem freeOps_keccak256 (x : List UInt8) :
    keccak256With freeOps.F x = simulateQ rpoLift (keccak256With queryPermutation x) := by
  rw [← simHom_queryPermutation]
  exact (keccak256With_hom (simHom rpoLift) queryPermutation x).symm

open V5z.StepWT in
theorem freeOps_levelsM (k : ℕ) (level : Array Digest) :
    levelsM freeOps.F k level = simulateQ rpoLift (levelsM queryPermutation k level) := by
  rw [← simHom_queryPermutation]
  exact (levelsM_hom (simHom rpoLift) queryPermutation k level).symm

open V5z.StepWT in
theorem freeOps_oodPointWith (n : ℕ) (root : Digest) :
    oodPointWith freeOps.F n root = simulateQ rpoLift (oodPointWith queryPermutation n root) := by
  rw [← simHom_queryPermutation]
  exact (oodPointWith_hom (simHom rpoLift) queryPermutation n root).symm

open V5z.StepWT in
theorem freeOps_reduceWith5 (lr : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    reduceWith5 freeOps.F lr index stmt p = simulateQ rpoLift (reduceWith5 queryPermutation lr index stmt p) := by
  rw [← simHom_queryPermutation]
  exact (reduceWith5_hom (simHom rpoLift) queryPermutation lr index stmt p).symm

open V5z.StepWT in
theorem freeOps_proveClaimWith (tree : Tree) (table : Array K) (c : Commitment) (claim : Claim) :
    proveClaimWith freeOps.F nonceFuel tree table c claim =
      simulateQ rpoLift (proveClaimWith queryPermutation nonceFuel tree table c claim) := by
  rw [← simHom_queryPermutation]
  exact (proveClaimWith_hom (simHom rpoLift) queryPermutation nonceFuel tree table c claim).symm

/-! ### The simulator's pieces -/

section Pieces

variable {w : FSpec.Domain → ℕ} {c d : ℕ} (hw : WtF w c d)
include hw

theorem cw_keccak (x : List UInt8) (hx : x.length < 136) :
    QueryCostAtMost (keccak256With freeOps.F x) w (c * 1) := by
  rw [freeOps_keccak256]
  refine liftCost hw ((queryCost_keccak256 x).mono ?_)
  rw [Nat.div_eq_of_lt hx]

theorem cw_coin : QueryCostAtMost freeOps.coin w 0 := liftCost0 hw queryCost_coinE

theorem cw_reduce (lr : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    QueryCostAtMost (reduceWith5 freeOps.F lr index stmt p) w (c * 7) := by
  rw [freeOps_reduceWith5]
  exact liftCost hw (queryCost_reduceWith5 lr index stmt p)

theorem cw_prove {q : ℕ} (tree : Tree) (table : Array K) (com : Commitment) (claim : Claim)
    (hq : QCR (proveClaimWith queryPermutation nonceFuel tree table com claim) q) :
    QueryCostAtMost (proveClaimWith freeOps.F nonceFuel tree table com claim) w (c * q) := by
  rw [freeOps_proveClaimWith]
  exact liftCost hw hq

theorem cw_prog (V : PE) : QueryCostAtMost (freeOps.prog V) w (d * V.length) :=
  (isWeightBound_query w (.inr (.inl V))).mono (hw.prog V)

/-- **A simulated commitment**: its tree's nodes and its out-of-domain point. -/
theorem cw_simCommitG_bind {β : Type} (μ : ℕ) {f : Hd5 × Commitment → OracleComp FSpec β} {b : ℕ}
    (hf : ∀ ys levels z com, QueryCostAtMost (f (.sim μ ys levels z, com)) w b) :
    QueryCostAtMost (simCommitG freeOps μ >>= f) w (c * (2 ^ height μ + μ) + b) := by
  unfold simCommitG
  simp only [bind_assoc, pure_bind]
  refine qca_bind_zero (liftCost0 hw (queryCost_sampleYs _)) fun ys ↦ ?_
  have e : c * (2 ^ height μ + μ) + b = c * 2 ^ height μ + (c * μ + b) := by ring
  rw [e]
  refine (show QueryCostAtMost (levelsM freeOps.F (height μ) _) w (c * 2 ^ height μ) by
    rw [freeOps_levelsM]; exact liftCost hw (queryCost_levelsM _ _)).bind fun levels ↦ ?_
  refine (show QueryCostAtMost (oodPointWith freeOps.F μ _) w (c * μ) by
    rw [freeOps_oodPointWith]; exact liftCost hw (queryCost_oodPointWith _ _)).bind fun z ↦ ?_
  exact qca_bind_zero (cw_coin hw) fun a ↦ hf _ _ _ _

/-- **A simulated opening**: the opening on the fake table, `4` programmed edges a revealed leaf. -/
theorem cw_simOpenG_sim {q : ℕ} (μ : ℕ) (ys : Array (Array KeccakState)) (levels : List (Array Digest))
    (z : List E) (com : Commitment) (claim : Claim)
    (hq : ∀ tree table, QCR (proveClaimWith queryPermutation nonceFuel tree table com claim) q) :
    QueryCostAtMost (simOpenG freeOps (.sim μ ys levels z) com claim) w
      (c * q + d * (4 * V5zCore.PlainZkTable.nLeaves (layoutOf μ))) := by
  unfold simOpenG
  try dsimp only
  refine qca_bind_zero (liftCost0 hw (queryCost_fakeTable rfl)) fun table ↦ ?_
  refine (cw_prove hw _ _ _ _ (hq _ _)).bind fun r ↦ ?_
  refine ((cw_prog hw _).bind (b := 0) fun _ ↦ qca_pure _ _ _).mono ?_
  rw [Nat.add_zero, openedEdges, length_flatMap_edges]
  exact Nat.mul_le_mul_left d (Nat.mul_le_mul_left 4 (length_revList _ _))

end Pieces

/-! ### The simulator -/

/-- The simulator's weight at `c` a call and `d` an edge (the cells' variables `mv`). -/
def Bsim (c d mv : ℕ) : ℕ :=
  c * E2ECompleteness.Pcs.Cost.comCost mv +
  (c * (2 ^ height (mv + 2) + (mv + 2)) +
  (c * 1 +
  (c * 1 +
  (c * (2 ^ height (mv + 4) + (mv + 4)) +
  (c * 1 +
  (c * 7 +
  ((c * qpo26T + d * (4 * V5zCore.PlainZkTable.nLeaves (layoutOf (mv + 2)))) +
  (c * qpo24T +
  ((c * qpo28T + d * (4 * V5zCore.PlainZkTable.nLeaves (layoutOf (mv + 4)))) + 0)))))))))

/-- **The simulator over the free operations**, any circuit of `22` rows: `Bsim c d` (its cells' variables). -/
theorem cost_simulatorG {w : FSpec.Domain → ℕ} {c d : ℕ} (hw : WtF w c d) (C : HalfCircuit) (hl : C.logRows = 22)
    (stmt : Statement) : QueryCostAtMost (simulatorG freeOps C stmt) w (Bsim c d C.cellVars) := by
  unfold simulatorG Bsim
  simp only [Chain.startWith, Chain.squeezeWith, bind_assoc, pure_bind]
  refine (show QueryCostAtMost (commitmentWith freeOps.F _ _) w _ by
    rw [freeOps_commitmentWith]; exact liftCost hw (queryCost_commitmentWith _ _)).bind fun x ↦ ?_
  rcases x with ⟨indexTree, index⟩
  try dsimp only
  refine cw_simCommitG_bind hw _ fun ys levels z wCom ↦ ?_
  try dsimp only
  refine (cw_keccak hw _ (by rw [PcsKS5.VH.length_label5]; omega)).bind fun d₀ ↦ ?_
  refine (cw_keccak hw _ (by rw [V5z.StepWT.length_squeeze3]; omega)).bind fun d₁ ↦ ?_
  try dsimp only
  split
  · exact qca_pure _ _ _
  refine cw_simCommitG_bind hw _ fun ysT levelsT zT tCom ↦ ?_
  try dsimp only
  refine (cw_keccak hw _ (by rw [V5z.StepWT.length_squeeze3]; omega)).bind fun d₂ ↦ ?_
  try dsimp only
  refine qca_bind_zero (cw_coin hw) fun x ↦ qca_bind_zero (cw_coin hw) fun cc ↦ qca_bind_zero (cw_coin hw)
    fun y ↦ qca_bind_zero (cw_coin hw) fun v ↦ ?_
  rw [reduceWith5_bind_clamp freeOps.F hl]
  refine (cw_reduce hw _ _ _ _).bind fun o ↦ ?_
  rcases o with _ | r
  · exact qca_pure _ _ _
  dsimp only [Option.map]
  refine (cw_simOpenG_sim hw _ _ _ _ _ _ fun tree table ↦
    queryCost_proveClaimWith26T tree table _ _ (clampN_length 26 _)).bind fun oW ↦ ?_
  rcases oW with _ | oW
  · exact qca_pure _ _ _
  try dsimp only
  refine (cw_prove hw _ _ _ _ (queryCost_proveClaimWith24T _ _ _ _ (clampN_length 24 _))).bind fun oσ ↦ ?_
  rcases oσ with _ | oσ
  · exact qca_pure _ _ _
  try dsimp only
  refine (cw_simOpenG_sim hw _ _ _ _ _ _ fun tree table ↦
    queryCost_proveClaimWith28T tree table _ _ (clampN_length 28 _)).bind fun oT ↦ ?_
  rcases oT with _ | oT
  · exact qca_pure _ _ _
  · exact qca_pure _ _ _

/-- **The simulator's calls of `π`**: the index's commitment, the two simulated commitments, the transcript's ten,
the three openings. -/
def Csim : ℕ :=
  E2ECompleteness.Pcs.Cost.comCost 24 + (2 ^ 21 + 26) + 2 + (2 ^ 23 + 28) + 8 + qpo26T + qpo24T + qpo28T

theorem Csim_eq : Csim = 1224442758 := by
  unfold Csim
  rw [qpo24T_eq, qpo26T_eq, qpo28T_eq]
  simp only [E2ECompleteness.Pcs.Cost.comCost]
  norm_num

theorem Csim_lt : Csim < 2 ^ 31 := by
  rw [Csim_eq]
  norm_num

/-- **The simulator's programmed edges**: four a leaf of `W` (`2^21`) and of `T` (`2^23`). -/
def Pmax : ℕ := 4 * (2 ^ 21 + 2 ^ 23)

theorem Pmax_eq : Pmax = 41943040 := by
  unfold Pmax
  norm_num

theorem Pmax_lt : Pmax < 2 ^ 26 := by
  rw [Pmax_eq]
  norm_num

theorem layoutOf_26 : layoutOf 26 = wLayout := by
  simp [layoutOf, V5zCore.wLayout_n]

theorem layoutOf_28 : layoutOf 28 = tLayout := by
  simp [layoutOf, V5zCore.wLayout_n]

theorem Bsim_pi : Bsim 1 0 circuit5.cellVars = Csim := by
  unfold Bsim Csim
  simp only [V5z.StepWT.circuit5_cellVars, height, PcsQuotient.laneFold, logInvRate, one_mul, zero_mul,
    add_zero, Nat.reduceAdd, Nat.reduceSub]
  omega

theorem Bsim_prog : Bsim 0 1 circuit5.cellVars = Pmax := by
  unfold Bsim Pmax
  simp only [V5z.StepWT.circuit5_cellVars, zero_mul, one_mul, zero_add, add_zero, Nat.reduceAdd,
    layoutOf_26, layoutOf_28, V5zCore.PlainZkTable.nLeaves, V5zCore.wLayout_n, V5zCore.tLayout_n, Nat.reduceSub]
  ring

/-- **The simulator as a free program makes at most `Csim` calls of `π`, `π⁻¹`.** -/
theorem costPi_simFree (stmt : Statement) : QueryCostAtMost (simFree stmt) costPiF Csim :=
  Bsim_pi ▸ cost_simulatorG wtF_pi circuit5 circuit5_logRows stmt

/-- **The simulator as a free program programs at most `Pmax` edges.** -/
theorem costProg_simFree (stmt : Statement) : QueryCostAtMost (simFree stmt) costProgF Pmax :=
  Bsim_prog ▸ cost_simulatorG wtF_prog circuit5 circuit5_logRows stmt

/-! ### A flattened distinguisher -/

/-- **A flattened distinguisher's calls**: its own `Q` and `Csim` a request. -/
theorem costPi_flat {α : Type} {X : OracleComp MultiSpec α} {Q k : ℕ} (hQ : QueryCostAtMost X piCost Q)
    (hk : QueryCostAtMost X reqCost k) : QueryCostAtMost (flat X) costPiF (Q + k * Csim) := by
  rw [Nat.mul_comm]
  refine isWeightBound_simulateQ flatImpl (fun t ↦ piCost t + Csim * reqCost t) costPiF (fun t ↦ ?_)
    (qca_add hQ (qca_scale Csim hk))
  rcases t with q | r
  · rcases q with n | q
    · exact (isWeightBound_query costPiF (.inl (.inl n))).mono (by simp [costPiF, piCost])
    · exact (isWeightBound_query costPiF (.inl (.inr q))).mono (by simp [costPiF, piCost, reqCost])
  · simp only [flatImpl]
    split
    · exact qca_bind_zero (isWeightBound_query costPiF (.inr (.inr ()))) fun _ ↦
        (costPi_simFree r.1).mono (by simp [piCost, reqCost])
    · exact qca_pure _ _ _

/-- **A flattened distinguisher's programmed edges**: `Pmax` a request. -/
theorem costProg_flat {α : Type} {X : OracleComp MultiSpec α} {k : ℕ} (hk : QueryCostAtMost X reqCost k) :
    QueryCostAtMost (flat X) costProgF (k * Pmax) := by
  rw [Nat.mul_comm]
  refine isWeightBound_simulateQ flatImpl (fun t ↦ Pmax * reqCost t) costProgF (fun t ↦ ?_) (qca_scale Pmax hk)
  rcases t with q | r
  · rcases q with n | q
    · exact (isWeightBound_query costProgF (.inl (.inl n))).mono (by simp [costProgF])
    · exact (isWeightBound_query costProgF (.inl (.inr q))).mono (by simp [costProgF])
  · simp only [flatImpl]
    split
    · exact qca_bind_zero (isWeightBound_query costProgF (.inr (.inr ()))) fun _ ↦
        (costProg_simFree r.1).mono (by simp [reqCost])
    · exact qca_pure _ _ _

/-! ### The emulation -/

theorem queryCost_layerF_step (q : FSpec.Domain) (l : Layer) : QCR ((layerF q).run l) (costPiF q) := by
  rcases q with (n | (x | y)) | (V | u)
  · simp only [layerF, StateT.run_mk]
    exact qca_map _ (isWeightBound_query permutationCallCost (.inl n))
  · simp only [layerF, StateT.run_mk]
    split
    · exact qcr_pure _ _
    · split
      · exact qcr_pure _ _
      · exact qca_map _ (isWeightBound_query permutationCallCost (.inr (.forward x)))
  · simp only [layerF, StateT.run_mk]
    split
    · exact qcr_pure _ _
    · split
      · exact qcr_pure _ _
      · exact qca_map _ (isWeightBound_query permutationCallCost (.inr (.inverse y)))
  · simp only [layerF, StateT.run_mk]
    exact qcr_pure _ _
  · simp only [layerF, StateT.run_mk]
    exact qcr_pure _ _

/-- **The private emulation makes at most one call of `π`, `π⁻¹` a call of the free program**, none for a
programming or a mark. -/
theorem queryCost_layerF {α : Type} (Z : OracleComp FSpec α) {n : ℕ} (h : QueryCostAtMost Z costPiF n) (l : Layer) :
    QCR ((simulateQ layerF Z).run l) n := by
  induction Z using OracleComp.inductionOn generalizing n l with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact qcr_pure _ _
  | query_bind q k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    exact (queryCost_layerF_step q l).bind_le (fun z ↦ ih z.1 (h.2 z.1) z.2) (by omega)

/-- **The emulated run of a distinguisher of at most `k` requests and `Q` calls makes at most `Q + k · Csim` calls
of `π`, `π⁻¹`.** -/
theorem queryCost_emulRun {α : Type} {X : OracleComp MultiSpec α} {Q k : ℕ} (hQ : QueryCostAtMost X piCost Q)
    (hk : QueryCostAtMost X reqCost k) : QueryCostAtMost (emulRun X) permutationCallCost (Q + k * Csim) := by
  unfold emulRun
  rw [StateT.run'_eq]
  exact qca_map _ (queryCost_layerF _ (costPi_flat hQ hk) _)

end

end V5z.Multi

/-- info: 'V5z.Multi.queryCost_pcsAnswer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.queryCost_pcsAnswer

/-- info: 'V5z.Multi.Creal_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.Creal_eq

/-- info: 'V5z.Multi.costPi_simFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.costPi_simFree

/-- info: 'V5z.Multi.costProg_simFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.costProg_simFree

/-- info: 'V5z.Multi.Csim_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.Csim_eq

/-- info: 'V5z.Multi.costProg_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.costProg_flat

/-- info: 'V5z.Multi.queryCost_emulRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.queryCost_emulRun

/-- info: 'V5z.Multi.costPi_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.costPi_flat
