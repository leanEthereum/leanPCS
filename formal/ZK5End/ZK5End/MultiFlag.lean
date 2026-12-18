-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs, Lemma C): a simulated proof rarely programs a bad edge. The simulator's free program
-- (`simFree`) after a mark, run in the simulator's world with the ghost (`trueG`), raises the flag with probability
-- at most `βcall L C`, from any state of at most `L` edges, the program making at most `C` calls of `π`.
import ZK5End.MultiFlagSeg

/-!
# A simulated proof rarely programs a bad edge

After the mark the ghost's reference is the state's edges `ref = E ++ P` and no inverse call is recorded; the
simulated proof makes none. Its two programmings (`simOpenG`, `W`'s and `T`'s) program the opened chains of a fake
table's word onto chain answers drawn by `simCommitG`. Such an edge is bad (`badProg`) only if

* a chain answer is an output of `ref` or of the edges at its draw, or has the capacity of an input of `ref`
  (`ht_ys`: `εY`);
* a fresh forward answer after the draw lands on a chain answer (`ht_fwd`, a bad-event budget over each run of
  forward calls: `εF`);
* a leaf's first input (of the fake table's word) is an input of `ref` (`ht_table`: `εT`, the masks moving every
  leaf's first block freely, `blockFreeW`, `blockFreeT`).

The simulator (`simulatorG freeOps c`) is cut at its operations (`ht_simulatorG`): twelve runs of forward calls, each
of at most `C` calls (the whole program's budget bounds each part, `cost_left`, `cost_right`), two chain-answer draws
and two fake tables, so

  **`flag_call_le`**: `Pr[flag] ≤ βcall L C`, `βcall L C = 12 εF + 2 εY + 2 εT` (for `L + C ≤ 2^128`, else `1`);
  **`βcall_mono`**: monotone in `L`; **`βcall_le`**: `βcall L C ≤ (L + C + 2^32) · 2^-480` for `L + C ≤ 2^128`.
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.StepWT (MH simHom)
open MerkleHide.KeccakLeaf (keccakChain absorbIn)
open PcsQuotient.EndToEnd (StateIndep coinsOf uState nInv c64)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

namespace Flag

/-! ### The simulator -/

theorem layoutOf_W : layoutOf wLayout.n = wLayout := if_pos rfl

theorem layoutOf_T : layoutOf tLayout.n = tLayout := by
  unfold layoutOf
  rw [if_neg (by rw [V5zCore.wLayout_n, V5zCore.tLayout_n]; omega)]

theorem height_W : height wLayout.n = 21 := rfl

theorem height_T : height tLayout.n = 23 := rfl

theorem flag_of_ok {ref : PE} {Wt : List KeccakState} {B : ℕ} {σ : GS} (h : Ok ref Wt B σ) : σ.2.flag = false :=
  h.2.2.1

/-- **The simulator keeps the flag down** but with probability `bud … 12 2 2`: twelve runs of forward calls, two
chain-answer draws, two fake tables. -/
theorem ht_simulatorG (c : HalfCircuit) (stmt : Statement) (hcW : c.cellVars + 2 = wLayout.n)
    (hcT : c.cellVars + 4 = tLayout.n) (C L : ℕ) (hC : QueryCostAtMost (simulatorG freeOps c stmt) costPiF C)
    (ref : PE) (hr : ref.length ≤ L) (hM : 2 * (L + 12 * C + 2 ^ 26) ≤ Fintype.card KeccakState) :
    HT (Ok ref [] L) (simulatorG freeOps c stmt) (fun _ σ ↦ σ.2.flag = false)
      (bud L (L + 12 * C + 2 ^ 26) (2 ^ 26) (2 ^ 23) C 12 2 2) := by
  set M := L + 12 * C + 2 ^ 26 with hMdef
  unfold simulatorG at hC ⊢
  dsimp only at hC ⊢
  have hNW : 2 ^ height (c.cellVars + 2) = 2 ^ 21 := by rw [hcW, height_W]
  have hNT : 2 ^ height (c.cellVars + 4) = 2 ^ 23 := by rw [hcT, height_T]
  -- the index
  rw [commitmentWith_embF] at hC ⊢
  refine HT.seqB 1 0 0 11 2 2 hC (fun h ↦ ht_fwdB _ h ref [] L (by simp) (by omega) hM) (fun p _ hC ↦ ?_)
    le_rfl le_rfl le_rfl
  obtain ⟨it, ix⟩ := p
  dsimp only at hC ⊢
  -- `W`'s commitment
  refine HT.seqB 2 1 0 9 1 2 hC (fun h ↦ ht_simCommit (Lr := L) (M := M) (Wm := 2 ^ 26) (Nm := 2 ^ 23) _ h ref [] (L + C) hr (by rw [hNW]; norm_num)
    (by rw [hNW]; norm_num) (by omega) hM) (fun p _ hC ↦ ?_) le_rfl le_rfl le_rfl
  obtain ⟨hW, wCom⟩ := p
  dsimp only at hC ⊢
  refine HT.pre_ex fun ysW ↦ HT.pre_ex fun levW ↦ HT.pre_ex fun zW ↦ HT.pre_prop fun hhW ↦
    HT.pre_prop fun hcapW ↦ ?_
  subst hhW
  have hlW : ([] ++ watch (2 ^ height (c.cellVars + 2)) ysW).length = 2 ^ 23 := by
    rw [List.nil_append, length_watch, hNW]; norm_num
  -- the challenge `α`
  rw [startWith_embF] at hC ⊢
  refine HT.seqB 1 0 0 8 1 2 hC (fun h ↦ ht_fwdB _ h ref _ _ (by rw [hlW]; norm_num) (by omega) hM)
    (fun ch _ hC ↦ ?_) le_rfl le_rfl le_rfl
  rw [squeezeWith_embF] at hC ⊢
  refine HT.seqB 1 0 0 7 1 2 hC (fun h ↦ ht_fwdB _ h ref _ _ (by rw [hlW]; norm_num) (by omega) hM)
    (fun p _ hC ↦ ?_) le_rfl le_rfl le_rfl
  obtain ⟨α, ch'⟩ := p
  dsimp only at hC ⊢
  by_cases hd : denom5 c stmt α = 0
  · rw [if_pos hd]
    exact HT.pure' _ (fun _ h ↦ flag_of_ok h) _
  rw [if_neg hd] at hC ⊢
  -- `T`'s commitment
  refine HT.seqB 2 1 0 5 0 2 hC (fun h ↦ ht_simCommit (Lr := L) (M := M) (Wm := 2 ^ 26) (Nm := 2 ^ 23) _ h ref _ _ hr (by rw [hNT])
    (by rw [hlW, hNT]; norm_num) (by omega) hM) (fun p _ hC ↦ ?_) le_rfl le_rfl le_rfl
  obtain ⟨hT, tCom⟩ := p
  dsimp only at hC ⊢
  refine HT.pre_ex fun ysT ↦ HT.pre_ex fun levT ↦ HT.pre_ex fun zT ↦ HT.pre_prop fun hhT ↦
    HT.pre_prop fun hcapT ↦ ?_
  subst hhT
  set Wt := [] ++ watch (2 ^ height (c.cellVars + 2)) ysW ++ watch (2 ^ height (c.cellVars + 4)) ysT with hWt
  have hlT : Wt.length ≤ 2 ^ 26 := by
    rw [hWt, List.length_append, hlW, length_watch, hNT]; norm_num
  -- the challenge `s`, the values
  rw [squeezeWith_embF] at hC ⊢
  refine HT.seqB 1 0 0 4 0 2 hC (fun h ↦ ht_fwdB _ h ref _ _ hlT (by omega) hM)
    (fun p _ hC ↦ ?_) le_rfl le_rfl le_rfl
  obtain ⟨s, ch''⟩ := p
  dsimp only at hC ⊢
  refine HT.seqB 0 0 0 4 0 2 hC (fun _ ↦ (ht_coin _).mono (fun _ h ↦ h) (fun _ _ h ↦ h) bud_zero)
    (fun x _ hC ↦ ?_) le_rfl le_rfl le_rfl
  refine HT.seqB 0 0 0 4 0 2 hC (fun _ ↦ (ht_coin _).mono (fun _ h ↦ h) (fun _ _ h ↦ h) bud_zero)
    (fun cc _ hC ↦ ?_) le_rfl le_rfl le_rfl
  refine HT.seqB 0 0 0 4 0 2 hC (fun _ ↦ (ht_coin _).mono (fun _ h ↦ h) (fun _ _ h ↦ h) bud_zero)
    (fun y _ hC ↦ ?_) le_rfl le_rfl le_rfl
  refine HT.seqB 0 0 0 4 0 2 hC (fun _ ↦ (ht_coin _).mono (fun _ h ↦ h) (fun _ _ h ↦ h) bud_zero)
    (fun v _ hC ↦ ?_) le_rfl le_rfl le_rfl
  generalize valuesAt5 c #[] #[] s = vs at hC ⊢
  obtain ⟨_, nextU, nextV⟩ := vs
  dsimp only at hC ⊢
  -- the reduction
  rw [reduceWith5_embF] at hC ⊢
  refine HT.seqB 1 0 0 3 0 2 hC (fun h ↦ ht_fwdB _ h ref _ _ hlT (by omega) hM)
    (fun r _ hC ↦ ?_) le_rfl le_rfl le_rfl
  rcases r with _ | r
  · exact HT.pure' _ (fun _ h ↦ flag_of_ok h) _
  dsimp only at hC ⊢
  -- `W`'s opening
  refine HT.seqB 1 0 1 2 0 1 hC (fun h ↦ ht_simOpen (Lr := L) (M := M) (Wm := 2 ^ 26) (Nm := 2 ^ 23) _ ysW levW zW _ _ h (by rw [hcW, layoutOf_W])
    (by rw [hcW, layoutOf_W, V5zCore.wLayout_n]; norm_num) (by rw [hcW, layoutOf_W, V5z.StepWT.GlueW.nLeaves_W])
    (by rw [hcW, layoutOf_W]; exact V5zCore.PlainZkTable.blockFreeW) ref Wt _ hr (by rw [hNW]; norm_num) hcapW
    (fun w hw ↦ by rw [hWt]; simp [hw]) hlT (by omega) hM) (fun oW _ hC ↦ ?_) le_rfl le_rfl le_rfl
  rcases oW with _ | oW
  · exact HT.pure' _ (fun _ h ↦ flag_of_ok h) _
  dsimp only at hC ⊢
  -- the index's opening
  rw [proveClaimWith_embF] at hC ⊢
  refine HT.seqB 1 0 0 1 0 1 hC (fun h ↦ ht_fwdB _ h ref _ _ hlT (by omega) hM)
    (fun oσ _ hC ↦ ?_) le_rfl le_rfl le_rfl
  rcases oσ with _ | oσ
  · exact HT.pure' _ (fun _ h ↦ flag_of_ok h) _
  dsimp only at hC ⊢
  -- `T`'s opening
  refine HT.seqB 1 0 1 0 0 0 hC (fun h ↦ ht_simOpen (Lr := L) (M := M) (Wm := 2 ^ 26) (Nm := 2 ^ 23) _ ysT levT zT _ _ h (by rw [hcT, layoutOf_T])
    (by rw [hcT, layoutOf_T, V5zCore.tLayout_n]; norm_num) (by rw [hcT, layoutOf_T, V5z.StepWT.GlueW.nLeaves_T])
    (by rw [hcT, layoutOf_T]; exact V5zCore.PlainZkTable.blockFreeT) ref Wt _ hr (by rw [hNT]) hcapT
    (fun w hw ↦ by rw [hWt]; simp [hw]) hlT (by omega) hM) (fun oT _ hC ↦ ?_) le_rfl le_rfl le_rfl
  rcases oT with _ | oT
  · exact HT.pure' _ (fun _ h ↦ flag_of_ok h) _
  · exact HT.pure' _ (fun _ h ↦ flag_of_ok h) _


theorem run_markQ (s : SimState) (g : Ghost) :
    (simulateQ trueG markQ).run (s, g) = pure ((), (s, ⟨s.1 ++ s.2, [], g.flag⟩)) := by
  show (simulateQ trueG (liftM (FSpec.query (.inr (.inr ()))))).run (s, g) = _
  rw [simulateQ_query]
  rfl

theorem inv_two_pow (a b : ℕ) : ((2 : ℝ≥0∞) ^ a)⁻¹ = 2 ^ b * ((2 : ℝ≥0∞) ^ (a + b))⁻¹ := by
  rw [pow_add, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
    mul_left_comm, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    mul_one]

end Flag

open V5z.Multi.Flag

/-- **The flag's bound** at `L + C ≤ 2^128`: twelve runs of forward calls, two chain-answer draws, two fake tables
(`Flag.bud`), at most `L + 12 C + 2^26` edges, `2^26` watched states, `2^23` leaves. -/
def βsum (L C : ℕ) : ℝ≥0∞ := bud L (L + 12 * C + 2 ^ 26) (2 ^ 26) (2 ^ 23) C 12 2 2

/-- **The flag's bound**: `βsum L C` for `L + C ≤ 2^128`, else `1`. -/
def βcall (L C : ℕ) : ℝ≥0∞ := if L + C ≤ 2 ^ 128 then βsum L C else 1

/-- **Lemma C: a simulated proof rarely programs a bad edge.** After a mark, from any state of at most `L` edges
with the flag down, the simulated proof (at most `C` calls of `π`) raises the flag with probability at most
`βcall L C`. -/
theorem flag_call_le (stmt : Statement) (s : SimState) (g : Ghost) (hg : g.flag = false) (L C : ℕ)
    (hL : (s.1 ++ s.2).length ≤ L) (hC : QueryCostAtMost (simFree stmt) costPiF C) :
    Pr{let z ← (simulateQ trueG (markQ >>= fun _ ↦ simFree stmt)).run (s, g)}[z.2.2.flag = true] ≤ βcall L C := by
  unfold βcall
  split_ifs with hLC
  swap
  · exact prEvent_le_one _
  rw [simulateQ_bind, StateT.run_bind, run_markQ, pure_bind]
  have hM : 2 * (L + 12 * C + 2 ^ 26) ≤ Fintype.card KeccakState := by
    obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ 128 := ⟨_, rfl⟩
    rw [← hT] at hLC
    have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
    calc 2 * (L + 12 * C + 2 ^ 26) ≤ 2 * (13 * T + 67108864) := by rw [h26]; omega
      _ ≤ 2 ^ 133 := by rw [hT]; norm_num
      _ ≤ Fintype.card KeccakState := by
          rw [MerkleHide.KeccakLeaf.card_keccakState]
          exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  refine le_trans (prEvent_mono _ _ _ fun z hz ↦ ?_) (ht_simulatorG circuit5 stmt rfl rfl C L hC (s.1 ++ s.2) hL hM
    (s, ⟨s.1 ++ s.2, [], g.flag⟩) ⟨rfl, rfl, hg, hL, by simp⟩)
  intro h
  rw [hz] at h
  exact Bool.noConfusion h

theorem βsum_eq (L C : ℕ) : βsum L C =
    (((12 * C * 2 * 2 ^ 26 + 2 * 2 ^ 23 * 4 * ((L + (L + 12 * C + 2 ^ 26)) + L * 2 ^ 1088) +
      2 * 2 ^ 23 * (L * (2 ^ 192 * 2 ^ 512)) : ℕ) : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ 1600)⁻¹ := by
  have hE : (Fintype.card E : ℝ≥0∞) = 2 ^ 192 := by
    rw [show Fintype.card E = 2 ^ 192 by convert LeanVM.Protocol.card_E]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have h512 : ((2 : ℝ≥0∞) ^ 512)⁻¹ = 2 ^ 1088 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ := inv_two_pow 512 1088
  have h1088 : ((2 : ℝ≥0∞) ^ (64 * 17))⁻¹ = 2 ^ 512 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ := inv_two_pow (64 * 17) 512
  have h17 : c64 ^ 17 = 2 ^ 512 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ := by
    rw [← h1088, V5z.MaskUniform.c64_eq, ← ENNReal.inv_pow, ← pow_mul]
  unfold βsum bud εF εY εT
  rw [PcsQuotient.EndToEnd.nInv_eq, hE, h17, h512]
  push_cast
  ring

theorem two_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

theorem βsum_le (L C : ℕ) : βsum L C ≤ (((L + C : ℕ) : ℝ≥0∞) + 2 ^ 32) * ((2 : ℝ≥0∞) ^ 480)⁻¹ := by
  rw [βsum_eq]
  have h480 : ((2 : ℝ≥0∞) ^ 480)⁻¹ = 2 ^ 1120 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ := inv_two_pow 480 1120
  rw [h480]
  have g1 : 12 * 2 * 2 ^ 26 + 2 * 2 ^ 23 * 4 * 12 ≤ 2 ^ 1120 :=
    le_trans (by norm_num : 12 * 2 * 2 ^ 26 + 2 * 2 ^ 23 * 4 * 12 ≤ 2 ^ 40) (two_pow_le (by norm_num))
  have g2a : 2 * 2 ^ 23 * 4 * 2 ≤ 2 ^ 1118 :=
    le_trans (by norm_num : 2 * 2 ^ 23 * 4 * 2 ≤ 2 ^ 28) (two_pow_le (by norm_num))
  have g2b : 2 * 2 ^ 23 * 4 * 2 ^ 1088 ≤ 2 ^ 1118 := by
    rw [show 2 * 2 ^ 23 * 4 = 2 ^ 26 by norm_num, ← pow_add]
    exact two_pow_le (by norm_num)
  have g2c : 2 * 2 ^ 23 * (2 ^ 192 * 2 ^ 512) ≤ 2 ^ 1118 := by
    rw [← pow_add, show 2 * 2 ^ 23 = 2 ^ 24 by norm_num, ← pow_add]
    exact two_pow_le (by norm_num)
  have g2d : 2 ^ 1120 = 4 * 2 ^ 1118 := by
    rw [show 1120 = 2 + 1118 by norm_num, pow_add]
    norm_num
  have g2 : 2 * 2 ^ 23 * 4 * 2 + 2 * 2 ^ 23 * 4 * 2 ^ 1088 + 2 * 2 ^ 23 * (2 ^ 192 * 2 ^ 512) ≤ 2 ^ 1120 := by
    rw [g2d]
    omega
  have g3 : 2 * 2 ^ 23 * 4 * 2 ^ 26 ≤ 2 ^ 32 * 2 ^ 1120 := by
    rw [← pow_add]
    exact le_trans (by norm_num : 2 * 2 ^ 23 * 4 * 2 ^ 26 ≤ 2 ^ 60) (two_pow_le (by norm_num))
  have hn : 12 * C * 2 * 2 ^ 26 + 2 * 2 ^ 23 * 4 * ((L + (L + 12 * C + 2 ^ 26)) + L * 2 ^ 1088) +
      2 * 2 ^ 23 * (L * (2 ^ 192 * 2 ^ 512)) ≤ (L + C + 2 ^ 32) * 2 ^ 1120 := by
    calc _ = C * (12 * 2 * 2 ^ 26 + 2 * 2 ^ 23 * 4 * 12) +
          L * (2 * 2 ^ 23 * 4 * 2 + 2 * 2 ^ 23 * 4 * 2 ^ 1088 + 2 * 2 ^ 23 * (2 ^ 192 * 2 ^ 512)) + 2 * 2 ^ 23 * 4 * 2 ^ 26 := by
          ring
      _ ≤ C * 2 ^ 1120 + L * 2 ^ 1120 + 2 ^ 32 * 2 ^ 1120 := by gcongr
      _ = (L + C + 2 ^ 32) * 2 ^ 1120 := by ring
  calc _ ≤ (((L + C + 2 ^ 32) * 2 ^ 1120 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1600)⁻¹ := by
        gcongr
    _ = _ := by
        push_cast
        ring

/-- **The bound, closed**: `βcall L C ≤ (L + C + 2^32) · 2^-480` for `L + C ≤ 2^128`. -/
theorem βcall_le (L C : ℕ) (h : L + C ≤ 2 ^ 128) :
    βcall L C ≤ ((L + C : ℕ) + 2 ^ 32 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 480)⁻¹ := by
  rw [βcall, if_pos h]
  exact βsum_le L C

theorem βsum_le_one (L C : ℕ) (h : L + C ≤ 2 ^ 128) : βsum L C ≤ 1 := by
  refine (βsum_le L C).trans ?_
  have hn : L + C + 2 ^ 32 ≤ 2 ^ 480 :=
    le_trans (Nat.add_le_add_right h _) (le_trans (by norm_num : 2 ^ 128 + 2 ^ 32 ≤ 2 ^ 129) (two_pow_le (by norm_num)))
  have hX : ((L + C : ℕ) : ℝ≥0∞) + 2 ^ 32 ≤ 2 ^ 480 := by exact_mod_cast hn
  calc (((L + C : ℕ) : ℝ≥0∞) + 2 ^ 32) * ((2 : ℝ≥0∞) ^ 480)⁻¹ ≤ (2 ^ 480 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 480)⁻¹ := by
        gcongr
    _ = 1 := ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

theorem βsum_mono (C : ℕ) : Monotone fun L ↦ βsum L C := by
  intro a b hab
  simp only [βsum_eq]
  gcongr

/-- **The bound is monotone in `L`.** -/
theorem βcall_mono (C : ℕ) : Monotone fun L ↦ βcall L C := by
  intro a b hab
  simp only [βcall]
  split_ifs with h1 h2 h2
  · exact βsum_mono C hab
  · exact βsum_le_one a C h1
  · exfalso
    omega
  · exact le_rfl

end

end V5z.Multi

/-- info: 'V5z.Multi.Flag.ht_simulatorG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.Flag.ht_simulatorG

/-- info: 'V5z.Multi.flag_call_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.flag_call_le

/-- info: 'V5z.Multi.βcall_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.βcall_mono

/-- info: 'V5z.Multi.βcall_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Multi.βcall_le
