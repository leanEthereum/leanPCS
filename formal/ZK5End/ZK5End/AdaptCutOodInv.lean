-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `AdaptCutOod`'s hypothesis `PreInv … (OodAt …)` proved, and
-- C1 ≈ C2 at `revOpen` from the coins' two statements only.
import ZK5End.AdaptCutOod
import ZK5End.AdaptGlueW
import ZK5End.SimCoins

/-!
# The prefix keeps the out-of-domain point: `preInv_oodAt`, `cutSwapR_W_final`, `cutSwapR_T_final`

`cutSwapR_W_ood` (`AdaptCutOod`) asks that at every reachable state of the prefix `preOne L true D mid` the
commitment's point `w.z` is the opening's own out-of-domain point (`OodAt`: every `F` agreeing with the state's
recorded forward answers has `WhirView.oodPoint F L.n c = w.z`). It holds:

* **a run over the simulator's `π` computes its value over every function agreeing with its final edges**
  (`simImpl_val`, by induction on the computation; `simPerm_support` at each call): so `simCommitPre`'s point
  `w.z = oodPointWith simPerm L.n w.root` is `oodPointWith F L.n w.root` for every `F` agreeing with the state after
  it (`simCommitPre_ood`);
* **recorded forward answers stay** (`Keeps`): a forward call adds an edge only at an input with no answer; an
  inverse call draws its input outside the recorded inputs (`uniformAvoiding`), which is possible while fewer than
  `|KeccakState| = 2^1600` edges are recorded (`progOracle_keeps`, `liftSim_keeps`: a run of at most `Q` calls from a
  state of `ℓ` edges with `ℓ + Q < 2^1600`);
* the prefix's states have at most `|E₀| + 2^height n + n + Q` edges (`GlueW.liftSim_len`), so
  **`preInv_oodAt`**: `PreInv L (OodAt L) (preOne L true D mid) (E₀, [])` for `|E₀| ≤ Qpre`, `mid` of at most `Q`
  calls and `Qpre + 2^height n + n + Q < 2^1600`.

The size condition costs nothing: where it fails (`Q ≥ 2^124` or `Qpre ≥ 2^192`) the bound is at least `1`
(`(Q + 1) 2^-124 ≥ 1`, `εzW Qpre ≥ Qpre 2^-192 ≥ 1`). So **`cutSwapR_W_final`**, **`cutSwapR_T_final`**: C1 ≈ C2 at
`revOpen` within `2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + 2^-214) + 3 · 2^-128 + εzW Qpre` (`2^-210`, `εzT` at
`T`), from `SimCoinsFree` and `SimCoinsPoint` only.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Recorded forward answers kept -/

/-- **`s'` keeps `s`'s recorded forward answers.** -/
def Keeps (s s' : SimState) : Prop :=
  ∀ x y, forwardLookup (s.1 ++ s.2) x = some y → forwardLookup (s'.1 ++ s'.2) x = some y

theorem Keeps.refl (s : SimState) : Keeps s s := fun _ _ h ↦ h

theorem Keeps.trans {s s' s'' : SimState} (h₁ : Keeps s s') (h₂ : Keeps s' s'') : Keeps s s'' :=
  fun x y h ↦ h₂ x y (h₁ x y h)

section Lookup

variable {S : Type} [DecidableEq S]

/-- An edge at an input with no answer keeps every answer. -/
theorem forwardLookup_cons_of_none {l : PermutationEdges S} {x : S} (hx : forwardLookup l x = none) (y : S)
    {x' y' : S} (h : forwardLookup l x' = some y') : forwardLookup ((x, y) :: l) x' = some y' := by
  have hne : x ≠ x' := fun e ↦ by rw [e, h] at hx; cases hx
  simp only [forwardLookup, hne, ↓reduceIte]
  exact h

/-- An input not recorded has no answer. -/
theorem forwardLookup_eq_none {l : PermutationEdges S} {x : S} (hx : x ∉ l.map Prod.fst) :
    forwardLookup l x = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ha : a ≠ x := fun h ↦ hx.1 h.symm
    simp only [forwardLookup, ha, ↓reduceIte]
    exact ih hx.2

/-- **A list shorter than the type misses a point.** -/
theorem exists_not_mem_of_length_lt [Fintype S] {l : List S} (hl : l.length < Fintype.card S) : ∃ y, y ∉ l := by
  classical
  by_contra hc
  have hall : ∀ y, y ∈ l := fun y ↦ by
    by_contra hy
    exact hc ⟨y, hy⟩
  have hsub : (Finset.univ : Finset S) ⊆ l.toFinset := fun y _ ↦ List.mem_toFinset.2 (hall y)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ] at h1
  have h2 := List.toFinset_card_le l
  omega

end Lookup

/-- **A fresh draw avoids the list** where the list misses a point (the instances read off the draw). -/
theorem not_mem_of_mem_support_uniformAvoiding {S : Type} {_ : DecidableEq S} {_ : Fintype S}
    {_ : SampleableType S} {l : List S} (h : ∃ y, y ∉ l) {x : S} (hx : x ∈ support (uniformAvoiding l)) :
    x ∉ l := by
  unfold uniformAvoiding at hx
  rw [dif_pos h, support_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact a.2

set_option linter.constructorNameAsVariable false in
/-- **A call of the simulator's oracle keeps the recorded forward answers**, the state having fewer than
`|KeccakState|` edges. -/
theorem progOracle_keeps (t : RandomPermutationOracles.Domain) (s : SimState)
    (hs : s.1.length + s.2.length < Fintype.card KeccakState) :
    ∀ z ∈ support ((progOracle t).run s), Keeps s z.2 := by
  intro z hz
  rcases t with n | (x | y)
  · simp only [progOracle, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact Keeps.refl s
  · simp only [progOracle, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    rcases hfl : forwardLookup (s.1 ++ s.2) x with _ | y
    · simp only [MerkleHide.permWith, StateT.run_mk, hfl, support_map, Set.mem_image] at hp
      obtain ⟨y, -, rfl⟩ := hp
      intro x' y' h
      show forwardLookup ((x, y) :: (s.1 ++ s.2)) x' = some y'
      exact forwardLookup_cons_of_none hfl y h
    · simp only [MerkleHide.permWith, StateT.run_mk, hfl, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact Keeps.refl s
  · simp only [progOracle, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    rcases hil : inverseLookup (s.1 ++ s.2) y with _ | x
    · simp only [MerkleHide.permWith, StateT.run_mk, hil, support_map, Set.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      have hl : ((s.1 ++ s.2).map Prod.fst).length < Fintype.card KeccakState := by
        rw [List.length_map, List.length_append]
        exact hs
      have hex := exists_not_mem_of_length_lt hl
      unfold uniformAvoiding at hx
      rw [dif_pos hex, support_map] at hx
      obtain ⟨⟨x₀, hx'⟩, -, rfl⟩ := hx
      intro x' y' h
      show forwardLookup ((x₀, y) :: (s.1 ++ s.2)) x' = some y'
      exact forwardLookup_cons_of_none (forwardLookup_eq_none hx') y h
    · simp only [MerkleHide.permWith, StateT.run_mk, hil, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact Keeps.refl s

/-- **A run of at most `Q` calls keeps the recorded forward answers**, from a state of `ℓ` edges with
`ℓ + Q < |KeccakState|`. -/
theorem liftSim_keeps {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    ∀ (Q : ℕ), QueryCostAtMost oa permutationCallCost Q → ∀ (s : SimState),
      s.1.length + s.2.length + Q < Fintype.card KeccakState →
      ∀ z ∈ support ((liftSim oa).run s), Keeps s z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro Q _ s _ z hz
    simp only [liftSim, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Keeps.refl s
  | query_bind t k ih =>
    intro Q hQ s hs z hz
    rw [Common.isWeightBound_query_bind_iff] at hQ
    have hc : permutationCallCost t ≤ Q := hQ.1
    simp only [liftSim, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨h1, h2⟩ := GlueW.progOracle_len t s w hw
    have hk := progOracle_keeps t s (by omega) w hw
    refine hk.trans (ih w.1 (Q - permutationCallCost t) (hQ.2 w.1) w.2 ?_ z hz)
    rw [h2]
    omega

/-! ### A run over the simulator's `π` computes its value over the final edges -/

theorem valF_query (F : KeccakState → KeccakState) (x : KeccakState) :
    PlainZkTable.valF F (liftM ((KeccakState →ₒ KeccakState).query x) : OracleComp _ KeccakState) = F x := by
  rw [PlainZkTable.valF_eq]
  simp [PlainZkTable.idImpl]

/-- **A run over the simulator's `π`** keeps the recorded answers, and its value is the computation's over every
function agreeing with the final state's recorded forward answers. -/
theorem simImpl_val {α : Type} (X : OracleComp (KeccakState →ₒ KeccakState) α) :
    ∀ (s : SimState), ∀ q ∈ support ((simulateQ simImpl X).run s), Keeps s q.2 ∧
      ∀ F : KeccakState → KeccakState, (∀ x y, forwardLookup (q.2.1 ++ q.2.2) x = some y → F x = y) →
        PlainZkTable.valF F X = q.1 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro s q hq
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    refine ⟨Keeps.refl s, fun F _ ↦ ?_⟩
    rw [PlainZkTable.valF_eq, simulateQ_pure]
    rfl
  | query_bind x κ ih =>
    intro s q hq
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq
    obtain ⟨w, hw, hq⟩ := hq
    have e : simulateQ simImpl (liftM ((KeccakState →ₒ KeccakState).query x) : OracleComp _ KeccakState) =
        simPerm x := simulateQ_callS x
    rw [e] at hw
    obtain ⟨hw1, hw2⟩ := simPerm_support x s w hw
    obtain ⟨hq1, hq2⟩ := ih w.1 w.2 q hq
    refine ⟨fun x' y' h ↦ hq1 x' y' (hw2 x' y' h), fun F hF ↦ ?_⟩
    have hFx : F x = w.1 := hF x w.1 (hq1 x w.1 hw1)
    rw [valF_bind, valF_query, hFx]
    exact hq2 F hF

theorem oodPointWith_simImpl (n : ℕ) (root : Digest) :
    oodPointWith simPerm n root = simulateQ simImpl (oodPointWith callS n root) := by
  have e := oodPointWith_hom (simHom simImpl) callS n root
  rw [show simulateQ simImpl (oodPointWith callS n root) = (simHom simImpl).app (oodPointWith callS n root)
    from rfl, e]
  congr 1
  funext x
  exact (simulateQ_callS x).symm

theorem valF_oodPointWith (F : KeccakState → KeccakState) (n : ℕ) (root : Digest) :
    PlainZkTable.valF F (oodPointWith callS n root) = oodPointWith (m := Id) F n root := by
  rw [PlainZkTable.valF_eq]
  show (simHom (PlainZkTable.idImpl F)).app (oodPointWith callS n root) = _
  simp only [oodPointWith_hom, idImpl_callS_fun]

/-- **The simulated commitment's point is drawn from its root over the edges after it**: every function agreeing
with the final state's recorded forward answers draws `w.z` from `w.root`; at most `2^height μ + μ` new edges, no
programmed one. -/
theorem simCommitPre_ood (μ : ℕ) (s : SimState) (w : SimPre × SimState)
    (hw : w ∈ support ((simCommitPre μ).run s)) :
    (∀ F : KeccakState → KeccakState, (∀ x y, forwardLookup (w.2.1 ++ w.2.2) x = some y → F x = y) →
      oodPointWith (m := Id) F μ w.1.root = w.1.z) ∧
    w.2.1.length ≤ s.1.length + (2 ^ height μ + μ) ∧ w.2.2 = s.2 := by
  unfold simCommitPre at hw
  simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hw
  obtain ⟨ha1, ha2⟩ := GlueW.liftSim_len _ 0 (GlueW.queryCost_sampleYs _) s a ha
  rw [GlueW.levelsM_simPerm] at hb
  obtain ⟨hb1, hb2⟩ := GlueW.liftSim_len _ _ (GlueW.queryCost_levelsM _ _) a.2 b hb
  have hc' := hc
  rw [GlueW.oodPointWith_simPerm] at hc'
  obtain ⟨hc1, hc2⟩ := GlueW.liftSim_len _ _ (GlueW.queryCost_oodPointWith _ _) b.2 c hc'
  rw [oodPointWith_simImpl] at hc
  obtain ⟨-, hv⟩ := simImpl_val _ b.2 c hc
  refine ⟨fun F hF ↦ ?_, ?_, ?_⟩
  · rw [← valF_oodPointWith]
    exact hv F hF
  · show c.2.1.length ≤ s.1.length + (2 ^ height μ + μ)
    omega
  · show c.2.2 = s.2
    rw [hc2, hb2, ha2]

/-! ### The prefix's invariant -/

/-- **`PreInv … (OodAt …)`**: at every reachable state of the prefix the simulated commitment's point is the
opening's out-of-domain point, from at most `Qpre` edges, `mid` of at most `Q` calls, and
`Qpre + 2^height n + n + Q < |KeccakState|`. -/
theorem preInv_oodAt (L : V5zCore.Layout) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    (hsz : Qpre + (2 ^ height L.n + L.n) + Q < Fintype.card KeccakState) :
    PreInv L (OodAt L) (preOne L true D mid) (E₀, []) := by
  intro p hp μ ys levels z st c claim hh he hc
  unfold preOne at hp
  simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨a, ha, b, hb, d, hd, rfl⟩ := hp
  obtain ⟨ha1, ha2⟩ := GlueW.liftSim_len _ 0 (queryCost_sampleWords _) _ a ha
  simp only [oneCommit, ↓reduceIte, simCommit_eq, StateT.run_bind, mem_support_bind_iff, StateT.run_pure,
    pure_bind, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨w, hw, rfl⟩ := hb
  obtain ⟨hO, hw1, hw2⟩ := simCommitPre_ood L.n a.2 w hw
  dsimp only at hh he hc ha1 ha2 ⊢
  injection hh with h1 h2 h3 h4
  subst h1 h2 h3 h4
  have hw2' : w.2.2 = [] := hw2.trans ha2
  have hk := liftSim_keeps (mid _) Q (hQ _) w.2 (by rw [hw2', List.length_nil]; omega) d hd
  unfold OodAt
  intro F hF
  show oodPointWith (m := Id) F L.n c.root = w.1.z
  rw [hc]
  exact hO F fun x y h ↦ hF x y (hk x y h)

/-- The size condition at `W` from `Qpre + Q < 2^1599`. -/
theorem size_W {Q Qpre : ℕ} (hsz : Qpre + Q < 2 ^ 1599) :
    Qpre + (2 ^ height wLayout.n + wLayout.n) + Q < Fintype.card KeccakState := by
  rw [MerkleHide.KeccakLeaf.card_keccakState, show height wLayout.n = 21 from rfl, show wLayout.n = 26 from rfl]
  have h1 : (2 : ℕ) ^ 1600 = 2 ^ 1599 * 2 := pow_succ 2 1599
  have h2 : (2 : ℕ) ^ 21 + 26 < 2 ^ 1599 :=
    calc (2 : ℕ) ^ 21 + 26 < 2 ^ 22 := by norm_num
      _ ≤ 2 ^ 1599 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  rw [h1]
  generalize (2 : ℕ) ^ 1599 = A at h2 hsz ⊢
  omega

/-- The size condition at `T` from `Qpre + Q < 2^1599`. -/
theorem size_T {Q Qpre : ℕ} (hsz : Qpre + Q < 2 ^ 1599) :
    Qpre + (2 ^ height tLayout.n + tLayout.n) + Q < Fintype.card KeccakState := by
  rw [MerkleHide.KeccakLeaf.card_keccakState, show height tLayout.n = 23 from rfl, show tLayout.n = 28 from rfl]
  have h1 : (2 : ℕ) ^ 1600 = 2 ^ 1599 * 2 := pow_succ 2 1599
  have h2 : (2 : ℕ) ^ 23 + 28 < 2 ^ 1599 :=
    calc (2 : ℕ) ^ 23 + 28 < 2 ^ 24 := by norm_num
      _ ≤ 2 ^ 1599 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  rw [h1]
  generalize (2 : ℕ) ^ 1599 = A at h2 hsz ⊢
  omega

/-- **`PreInv … (OodAt …)` at `W`**, for `Qpre + Q < 2^1599`. -/
theorem preInv_oodAt_W {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    (hsz : Qpre + Q < 2 ^ 1599) :
    PreInv wLayout (OodAt wLayout) (preOne wLayout true D mid) (E₀, []) :=
  preInv_oodAt wLayout D mid Q Qpre E₀ hE hQ (size_W hsz)

/-- **`PreInv … (OodAt …)` at `T`**, for `Qpre + Q < 2^1599`. -/
theorem preInv_oodAt_T {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    (hsz : Qpre + Q < 2 ^ 1599) :
    PreInv tLayout (OodAt tLayout) (preOne tLayout true D mid) (E₀, []) :=
  preInv_oodAt tLayout D mid Q Qpre E₀ hE hQ (size_T hsz)

/-- The calls of the non-degenerate case fit: `Q < 2^124`, `Qpre < 2^192` give `Qpre + Q < 2^1599`. -/
theorem calls_fit {Q Qpre : ℕ} (h : Q < 2 ^ 124 ∧ Qpre < 2 ^ 192) : Qpre + Q < 2 ^ 1599 := by
  obtain ⟨h1, h2⟩ := h
  have h3 : (2 : ℕ) ^ 192 + 2 ^ 124 ≤ 2 ^ 1599 :=
    calc (2 : ℕ) ^ 192 + 2 ^ 124 ≤ 2 ^ 193 := by norm_num
      _ ≤ 2 ^ 1599 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  generalize (2 : ℕ) ^ 1599 = A at h3 ⊢
  omega

/-! ### C1 ≈ C2 at `revOpen` from the coins' statements only -/

theorem within_of_one_le {A B : ProbComp Bool} {ε : ℝ≥0∞} (h : 1 ≤ ε) : Within A B ε :=
  ⟨(prEvent_le_one _).trans (h.trans le_add_self), (prEvent_le_one _).trans (h.trans le_add_self)⟩

theorem one_le_calls (Q : ℕ) (h : 2 ^ 124 ≤ Q) : 1 ≤ ((Q : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ := by
  have h' : (2 : ℝ≥0∞) ^ 124 ≤ (Q : ℝ≥0∞) + 1 := by exact_mod_cast (show 2 ^ 124 ≤ Q + 1 by omega)
  calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 124 * ((2 : ℝ≥0∞) ^ 124)⁻¹ :=
        (ENNReal.mul_inv_cancel (by positivity) (by simp)).symm
    _ ≤ _ := by gcongr

theorem one_le_δq {n : ℕ} (h : 2 ^ 192 ≤ n) : 1 ≤ δq n := by
  rw [δq, pmax_eq]
  refine le_trans ?_ le_self_add
  have h' : (2 : ℝ≥0∞) ^ 192 ≤ (n : ℝ≥0∞) := by exact_mod_cast h
  calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 192 * ((2 : ℝ≥0∞) ^ 192)⁻¹ :=
        (ENNReal.mul_inv_cancel (by positivity) (by simp)).symm
    _ ≤ _ := by gcongr

theorem one_le_εzW {Qpre : ℕ} (h : 2 ^ 192 ≤ Qpre) : 1 ≤ εzW Qpre := by
  rw [εzW]
  exact (one_le_δq (by omega)).trans (le_mul_of_one_le_left' (by norm_num))

theorem one_le_εzT {Qpre : ℕ} (h : 2 ^ 192 ≤ Qpre) : 1 ≤ εzT Qpre := by
  rw [εzT]
  exact (one_le_δq (by omega)).trans (le_mul_of_one_le_left' (by norm_num))

theorem one_le_bound {a b c d e f : ℝ≥0∞} (h : 1 ≤ a ∨ 1 ≤ f) : 1 ≤ 2 * (a + b + c + d) + (e + f) := by
  rcases h with h | h
  · calc (1 : ℝ≥0∞) ≤ a := h
      _ ≤ a + b + c + d := le_trans (le_trans le_self_add le_self_add) le_self_add
      _ ≤ 2 * (a + b + c + d) := le_mul_of_one_le_left' (by norm_num)
      _ ≤ _ := le_self_add
  · exact h.trans (le_add_self.trans le_add_self)

/-- **C1 ≈ C2 at `W`, the leaves the proof shows**: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + 2^-214) + 3 · 2^-128 + εzW Qpre`, from `SimCoinsFree` and
`SimCoinsPoint` only. -/
theorem cutSwapR_W_final
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP)
    {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Within (adaptHyb wLayout false goodW (revOpen wLayout) D mid post E₀)
      (adaptHyb wLayout true goodW (revOpen wLayout) D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + (2 ^ 214 : ℝ≥0∞)⁻¹) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) := by
  by_cases hb : Q < 2 ^ 124 ∧ Qpre < 2 ^ 192
  · exact cutSwapR_W_ood hC hP D mid post Q Qpre E₀ hE hQ
      (preInv_oodAt_W D mid Q Qpre E₀ hE hQ (calls_fit hb))
  · refine within_of_one_le (one_le_bound ?_)
    rcases not_and_or.1 hb with h | h
    · exact Or.inl (one_le_calls Q (by omega))
    · exact Or.inr (one_le_εzW (by omega))

/-- **C1 ≈ C2 at `T`, the leaves the proof shows**: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + 2^-210) + 3 · 2^-128 + εzT Qpre`, from `SimCoinsFree` and
`SimCoinsPoint` only. -/
theorem cutSwapR_T_final
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP)
    {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Within (adaptHyb tLayout false goodT (revOpen tLayout) D mid post E₀)
      (adaptHyb tLayout true goodT (revOpen tLayout) D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + (2 ^ 210 : ℝ≥0∞)⁻¹) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) := by
  by_cases hb : Q < 2 ^ 124 ∧ Qpre < 2 ^ 192
  · exact cutSwapR_T_ood hC hP D mid post Q Qpre E₀ hE hQ
      (preInv_oodAt_T D mid Q Qpre E₀ hE hQ (calls_fit hb))
  · refine within_of_one_le (one_le_bound ?_)
    rcases not_and_or.1 hb with h | h
    · exact Or.inl (one_le_calls Q (by omega))
    · exact Or.inr (one_le_εzT (by omega))

/-! ### The recorded out-of-domain point, for the other consumers -/

/-- **The point `z` of the root `root` on `n` variables is recorded at `s`**: every function agreeing with `s`'s
recorded forward answers draws `z` from `root`. `OodAt L w c s` is `OodRec L.n c.root w.z s` (`oodAt_iff`). -/
def OodRec (n : ℕ) (root : Digest) (z : List E) (s : SimState) : Prop :=
  ∀ F : KeccakState → KeccakState, (∀ x y, forwardLookup (s.1 ++ s.2) x = some y → F x = y) →
    oodPointWith (m := Id) F n root = z

theorem oodAt_iff (L : V5zCore.Layout) (w : SimPre) (c : Commitment) (s : SimState) :
    OodAt L w c s ↔ OodRec L.n c.root w.z s := Iff.rfl

/-- A recorded point stays recorded where the recorded forward answers stay. -/
theorem OodRec.keeps {n : ℕ} {root : Digest} {z : List E} {s s' : SimState} (h : OodRec n root z s)
    (hk : Keeps s s') : OodRec n root z s' :=
  fun F hF ↦ h F fun x y hxy ↦ hF x y (hk x y hxy)

/-- **Recomputing a recorded point returns it**, on the whole support, keeping the recorded answers. -/
theorem oodPointWith_simPerm_rec {n : ℕ} {root : Digest} {z : List E} {s : SimState} (h : OodRec n root z s) :
    ∀ q ∈ support ((oodPointWith simPerm n root).run s), q.1 = z ∧ Keeps s q.2 := by
  intro q hq
  rw [oodPointWith_simImpl] at hq
  obtain ⟨hk, hv⟩ := simImpl_val _ s q hq
  refine ⟨?_, hk⟩
  have hF : ∀ x y, forwardLookup (q.2.1 ++ q.2.2) x = some y → PlainZkTable.edgeF (q.2.1 ++ q.2.2) x = y :=
    fun x y hxy ↦ by simp [PlainZkTable.edgeF, hxy]
  rw [← hv _ hF, valF_oodPointWith]
  exact h _ fun x y hxy ↦ hF x y (hk x y hxy)

/-- **A simulated commitment records its point** at the state after it. -/
theorem simCommitPre_oodRec (μ : ℕ) (s : SimState) (w : SimPre × SimState)
    (hw : w ∈ support ((simCommitPre μ).run s)) : OodRec μ w.1.root w.1.z w.2 :=
  (simCommitPre_ood μ s w hw).1

/-- **`simCommit` records its point**, the answer `ans` keeping the recorded answers (e.g. `pure`,
`keeps_pure`). -/
theorem simCommit_oodRec (μ : ℕ) (ans : List E → StateT SimState ProbComp E)
    (hans : ∀ z s, ∀ o ∈ support ((ans z).run s), Keeps s o.2) (s : SimState) (w : (Hd5 × Commitment) × SimState)
    (hw : w ∈ support ((simCommit μ ans).run s)) {μ' : ℕ} {ys : Array (Array KeccakState)}
    {levels : List (Array Digest)} {z : List E} (hh : w.1.1 = Hd5.sim μ' ys levels z) :
    OodRec μ w.1.2.root z w.2 := by
  rw [simCommit_eq] at hw
  simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hw
  obtain ⟨a, ha, o, ho, rfl⟩ := hw
  dsimp only at hh ⊢
  injection hh with h1 h2 h3 h4
  subst h4
  exact (simCommitPre_oodRec μ s a ha).keeps (hans _ _ o ho)

theorem keeps_pure {α : Type} (x : α) (s : SimState) :
    ∀ o ∈ support ((pure x : StateT SimState ProbComp α).run s), Keeps s o.2 := by
  intro o ho
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
  subst ho
  exact Keeps.refl s

theorem forwardLookup_append_of_some {l m : PermutationEdges KeccakState} {x y : KeccakState}
    (h : forwardLookup l x = some y) : forwardLookup (l ++ m) x = some y := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases hax : a = x
    · simpa [List.cons_append, forwardLookup, hax] using h
    · simp only [List.cons_append, forwardLookup, hax, ↓reduceIte] at h ⊢
      exact ih h

/-- **Programming edges behind the state's own keeps the recorded answers** where nothing was programmed before. -/
theorem keeps_program_nil (s : SimState) (R : PermutationEdges KeccakState) (h : s.2 = []) :
    Keeps s (s.1, R ++ s.2) := by
  intro x y hxy
  rw [h, List.append_nil] at hxy
  exact forwardLookup_append_of_some hxy

/-- A computation over one function, run by the simulator's `π`, keeps the recorded answers. -/
theorem keeps_simImpl {α : Type} (X : OracleComp (KeccakState →ₒ KeccakState) α) (s : SimState) :
    ∀ q ∈ support ((simulateQ simImpl X).run s), Keeps s q.2 := fun q hq ↦ (simImpl_val X s q hq).1

theorem simImpl_fun : (fun x ↦ (simHom simImpl).app (callS x)) = simPerm := funext simulateQ_callS

theorem pcsSpongeWith_simImpl (c : Commitment) (claim : Claim) :
    pcsSpongeWith simPerm c claim = simulateQ simImpl (pcsSpongeWith callS c claim) := by
  rw [← simImpl_fun, ← pcsSpongeWith_hom]
  rfl

theorem absorb_simImpl (sp : Compile.Sponge) (x : E) (tag : ℕ) :
    Compile.absorb simPerm sp x tag = simulateQ simImpl (Compile.absorb callS sp x tag) := by
  rw [← simImpl_fun, ← absorb_hom]
  rfl

/-- **`λ`'s first part recomputes the recorded point** (PostLam's replay): at a state where the claim's commitment
records `w.z` (`OodAt`), a claim of `L.n` coordinates, `lamPre`'s out-of-domain point is `w.z` on its whole
support. -/
theorem lamPre_ood (L : V5zCore.Layout) (w : SimPre) (c : Commitment) (claim : Claim) (s : SimState)
    (hO : OodAt L w c s) (hn : claim.point.length = L.n) (root : Digest) :
    ∀ q ∈ support ((lamPre simPerm root c claim).run s), q.1.1 = w.z := by
  intro q hq
  unfold lamPre at hq
  simp only [StateT.run_bind, mem_support_bind_iff] at hq
  obtain ⟨a, ha, b, hb, d, hd, e, he, f, -, hq⟩ := hq
  rw [pcsSpongeWith_simImpl] at ha
  rw [absorb_simImpl] at hb hd
  have hk := ((keeps_simImpl _ s a ha).trans (keeps_simImpl _ a.2 b hb)).trans (keeps_simImpl _ b.2 d hd)
  rw [hn] at he
  have hz := (oodPointWith_simPerm_rec (((oodAt_iff L w c s).1 hO).keeps hk) e he).1
  obtain ⟨⟨lam, sp⟩, st⟩ := f
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
  subst hq
  exact hz

/-- **PostLam's replay after the prefix**: after `preOne L true D mid` (as `preInv_oodAt`), a kept claim on the
commitment's root of `L.n` coordinates has `lamPre`'s out-of-domain point the commitment's `z`. -/
theorem preOne_lamPre (L : V5zCore.Layout) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    (hsz : Qpre + (2 ^ height L.n + L.n) + Q < Fintype.card KeccakState) :
    ∀ p ∈ support ((preOne L true D mid).run (E₀, [])), ∀ (μ : ℕ) (ys : Array (Array KeccakState))
      (levels : List (Array Digest)) (z : List E) (st : σ) (c : Commitment) (claim : Claim),
      p.1.2.1.1 = Hd5.sim μ ys levels z → p.1.2.2 = .inr (st, c, claim) → c.root = p.1.2.1.2.root →
      claim.point.length = L.n → ∀ (root : Digest), ∀ q ∈ support ((lamPre simPerm root c claim).run p.2),
        q.1.1 = z := by
  intro p hp μ ys levels z st c claim hh he hc hn root q hq
  have hO := preInv_oodAt L D mid Q Qpre E₀ hE hQ hsz p hp μ ys levels z st c claim hh he hc
  exact lamPre_ood L ⟨ys, levels, p.1.2.1.2.root, z⟩ c claim p.2 hO hn root q hq

/-- `preOne_lamPre` at `W`, for `Qpre + Q < 2^1599`. -/
theorem preOne_lamPre_W {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    (hsz : Qpre + Q < 2 ^ 1599) :
    ∀ p ∈ support ((preOne wLayout true D mid).run (E₀, [])), ∀ (μ : ℕ) (ys : Array (Array KeccakState))
      (levels : List (Array Digest)) (z : List E) (st : σ) (c : Commitment) (claim : Claim),
      p.1.2.1.1 = Hd5.sim μ ys levels z → p.1.2.2 = .inr (st, c, claim) → c.root = p.1.2.1.2.root →
      claim.point.length = wLayout.n → ∀ (root : Digest), ∀ q ∈ support ((lamPre simPerm root c claim).run p.2),
        q.1.1 = z :=
  preOne_lamPre wLayout D mid Q Qpre E₀ hE hQ (size_W hsz)

/-- `preOne_lamPre` at `T`, for `Qpre + Q < 2^1599`. -/
theorem preOne_lamPre_T {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    (hsz : Qpre + Q < 2 ^ 1599) :
    ∀ p ∈ support ((preOne tLayout true D mid).run (E₀, [])), ∀ (μ : ℕ) (ys : Array (Array KeccakState))
      (levels : List (Array Digest)) (z : List E) (st : σ) (c : Commitment) (claim : Claim),
      p.1.2.1.1 = Hd5.sim μ ys levels z → p.1.2.2 = .inr (st, c, claim) → c.root = p.1.2.1.2.root →
      claim.point.length = tLayout.n → ∀ (root : Digest), ∀ q ∈ support ((lamPre simPerm root c claim).run p.2),
        q.1.1 = z :=
  preOne_lamPre tLayout D mid Q Qpre E₀ hE hQ (size_T hsz)

/-! ### `lamPre`'s edges, and the replay after a simulated commitment and any run -/

section LamLen

open LeanVM.Protocol.Compile.Rom (implH implF)
open V5zCore.PlainZkTable (implR)

theorem qcr_queryPermutation (x : KeccakState) : QCR (queryPermutation x) 1 := by
  unfold queryPermutation
  exact isWeightBound_query permutationCallCost _

theorem qcr_duplex (sp : Compile.Sponge) : QCR (Compile.duplex queryPermutation sp) 1 := by
  unfold Compile.duplex
  exact (qcr_queryPermutation _).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl

theorem qcr_absorb (sp : Compile.Sponge) (x : E) (tag : ℕ) : QCR (Compile.absorb queryPermutation sp x tag) 1 := by
  unfold Compile.absorb
  split
  · exact (qcr_duplex sp).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl
  · exact (qcr_pure _ 1).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl

theorem qcr_squeeze (sp : Compile.Sponge) : QCR (Compile.squeeze queryPermutation sp) 1 := by
  unfold Compile.squeeze
  exact (qcr_duplex sp).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl

/-- The claim's sponge: its bytes' `B` blocks and one permutation. -/
theorem qcr_pcsSpongeWith (c : Commitment) (claim : Claim) (B : ℕ) (hB : 82 + 24 * claim.point.length < 136 * B) :
    QCR (pcsSpongeWith queryPermutation c claim) (B + 1) := by
  rw [E2ECompleteness.Pcs.pcsSpongeWith_eqH, show keccak256With queryPermutation = implH implR from rfl,
    show queryPermutation = implF implR from rfl, ← E2ECompleteness.Pcs.simulateQ_pcsSpongeWithH]
  exact isWeightBound_simulateQ implR LeanVM.Rpm.hashBlocks permutationCallCost queryCost_implR
    (E2ECompleteness.Pcs.Cost.qc_pcsSpongeWithH c claim B hB)

theorem pcsSpongeWith_simPerm (c : Commitment) (claim : Claim) :
    pcsSpongeWith simPerm c claim = liftSim (pcsSpongeWith queryPermutation c claim) :=
  (pcsSpongeWith_hom (simHom progOracle) queryPermutation c claim).symm

theorem absorb_simPerm (sp : Compile.Sponge) (x : E) (tag : ℕ) :
    Compile.absorb simPerm sp x tag = liftSim (Compile.absorb queryPermutation sp x tag) :=
  (absorb_hom (simHom progOracle) queryPermutation sp x tag).symm

theorem squeeze_simPerm (sp : Compile.Sponge) : Compile.squeeze simPerm sp = liftSim (Compile.squeeze queryPermutation sp) :=
  (squeeze_hom (simHom progOracle) queryPermutation sp).symm

/-- **`lamPre`'s new edges**: at most `B + 4 + n` (the claim's `B` blocks, its seed, the root's two absorptions,
the `n` hashes of the point, `λ`'s squeeze), no programmed one. -/
theorem lamPre_len (root : Digest) (c : Commitment) (claim : Claim) (B : ℕ)
    (hB : 82 + 24 * claim.point.length < 136 * B) (s : SimState) :
    ∀ q ∈ support ((lamPre simPerm root c claim).run s),
      q.2.1.length ≤ s.1.length + (B + 4 + claim.point.length) ∧ q.2.2 = s.2 := by
  intro q hq
  unfold lamPre at hq
  simp only [StateT.run_bind, mem_support_bind_iff] at hq
  obtain ⟨a, ha, b, hb, d, hd, e, he, f, hf, hq⟩ := hq
  rw [pcsSpongeWith_simPerm] at ha
  rw [absorb_simPerm] at hb hd
  rw [GlueW.oodPointWith_simPerm] at he
  rw [squeeze_simPerm] at hf
  obtain ⟨ha1, ha2⟩ := GlueW.liftSim_len _ _ (qcr_pcsSpongeWith c claim B hB) s a ha
  obtain ⟨hb1, hb2⟩ := GlueW.liftSim_len _ _ (qcr_absorb _ _ _) a.2 b hb
  obtain ⟨hd1, hd2⟩ := GlueW.liftSim_len _ _ (qcr_absorb _ _ _) b.2 d hd
  obtain ⟨he1, he2⟩ := GlueW.liftSim_len _ _ (GlueW.queryCost_oodPointWith _ _) d.2 e he
  obtain ⟨hf1, hf2⟩ := GlueW.liftSim_len _ _ (qcr_squeeze _) e.2 f hf
  obtain ⟨⟨lam, sp⟩, st⟩ := f
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
  subst hq
  dsimp only at hf1 hf2 ⊢
  refine ⟨by omega, ?_⟩
  rw [hf2, he2, hd2, hb2, ha2]

end LamLen

/-- **PostLam's replay**: after a simulated commitment from `E₀` (at most `Qpre` edges) and any run of at most `Q`
calls, a claim of `L.n` coordinates on a commitment of the simulated root has `lamPre`'s out-of-domain point the
commitment's `z`, given `Qpre + 2^height n + n + Q < |KeccakState|`. -/
theorem simCommitPre_run_lamPre (L : V5zCore.Layout) {β : Type} (X : OracleComp RandomPermutationOracles β)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hX : QueryCostAtMost X permutationCallCost Q)
    (hsz : Qpre + (2 ^ height L.n + L.n) + Q < Fintype.card KeccakState) :
    ∀ ws ∈ support ((simCommitPre L.n).run (E₀, [])), ∀ y ∈ support ((liftSim X).run ws.2),
      ∀ (c : Commitment) (claim : Claim), c.root = ws.1.root → claim.point.length = L.n → ∀ (root : Digest),
        ∀ q ∈ support ((lamPre simPerm root c claim).run y.2), q.1.1 = ws.1.z := by
  intro ws hws y hy c claim hc hn root
  obtain ⟨hO, hw1, hw2⟩ := simCommitPre_ood L.n (E₀, []) ws hws
  dsimp only at hw1 hw2
  have hk := liftSim_keeps X Q hX ws.2 (by rw [hw2, List.length_nil]; omega) y hy
  have hR : OodRec L.n c.root ws.1.z y.2 := by
    rw [hc]
    exact OodRec.keeps hO hk
  exact lamPre_ood L ⟨ws.1.ys, ws.1.levels, ws.1.root, ws.1.z⟩ c claim y.2 hR hn root

/-- `simCommitPre_run_lamPre` at `W`, for `Qpre + Q < 2^1599`. -/
theorem simCommitPre_run_lamPre_W {β : Type} (X : OracleComp RandomPermutationOracles β)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hX : QueryCostAtMost X permutationCallCost Q)
    (hsz : Qpre + Q < 2 ^ 1599) :
    ∀ ws ∈ support ((simCommitPre wLayout.n).run (E₀, [])), ∀ y ∈ support ((liftSim X).run ws.2),
      ∀ (c : Commitment) (claim : Claim), c.root = ws.1.root → claim.point.length = wLayout.n → ∀ (root : Digest),
        ∀ q ∈ support ((lamPre simPerm root c claim).run y.2), q.1.1 = ws.1.z :=
  simCommitPre_run_lamPre wLayout X Q Qpre E₀ hE hX (size_W hsz)

/-- `simCommitPre_run_lamPre` at `T`, for `Qpre + Q < 2^1599`. -/
theorem simCommitPre_run_lamPre_T {β : Type} (X : OracleComp RandomPermutationOracles β)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hX : QueryCostAtMost X permutationCallCost Q)
    (hsz : Qpre + Q < 2 ^ 1599) :
    ∀ ws ∈ support ((simCommitPre tLayout.n).run (E₀, [])), ∀ y ∈ support ((liftSim X).run ws.2),
      ∀ (c : Commitment) (claim : Claim), c.root = ws.1.root → claim.point.length = tLayout.n → ∀ (root : Digest),
        ∀ q ∈ support ((lamPre simPerm root c claim).run y.2), q.1.1 = ws.1.z :=
  simCommitPre_run_lamPre tLayout X Q Qpre E₀ hE hX (size_T hsz)

end

end V5z.StepWT

/-- info: 'V5z.StepWT.preInv_oodAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.preInv_oodAt

/-- info: 'V5z.StepWT.cutSwapR_W_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapR_W_final

/-- info: 'V5z.StepWT.cutSwapR_T_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapR_T_final

/-- info: 'V5z.StepWT.preInv_oodAt_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.preInv_oodAt_W

/-- info: 'V5z.StepWT.preInv_oodAt_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.preInv_oodAt_T

/-- info: 'V5z.StepWT.oodPointWith_simPerm_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.oodPointWith_simPerm_rec

/-- info: 'V5z.StepWT.simCommit_oodRec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simCommit_oodRec

/-- info: 'V5z.StepWT.preOne_lamPre_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.preOne_lamPre_W

/-- info: 'V5z.StepWT.preOne_lamPre_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.preOne_lamPre_T

/-- info: 'V5z.StepWT.lamPre_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.lamPre_len

/-- info: 'V5z.StepWT.simCommitPre_run_lamPre_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simCommitPre_run_lamPre_W

/-- info: 'V5z.StepWT.simCommitPre_run_lamPre_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simCommitPre_run_lamPre_T
