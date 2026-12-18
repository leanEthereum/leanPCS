-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW` with `T` simulated first): `StartBoundW` (`NoConfW`) reduced to `T`'s prover's own calls
-- (`ProverStartT`). The edges made before `T`'s fake table is drawn are met by a leaf's first block with mass
-- `|E| · 2^-1088` each (`NoConfW.prEvent_start_le`, the fake table's mask uniform on its fibre, `blockFreeT`).
import ZK5End.NoConfW

/-!
# The opened leaves' first blocks: the environment's edges, and `T`'s prover's

`StartBoundW ρ` (`NoConfW`) bounds, in `W`'s single-table run `bodyX`, an opened leaf of `T` whose first input
`start (row i)` is an edge's input. The run ends with `T`'s opening before its leaves (`postPre`): `post₁`, then
`tOpenRun` (the fake table, then `T`'s prover on it with the committed levels). Split there (`bodyX_postPre`:
`bodyX … (postPre post₁) = bodyX … (postA post₁) >>= kT`), every edge of the final state is

* **an edge of the state `s'` before the fake table is drawn** (the environment's, `W`'s operations', `W`'s
  programmed leaves, `T`'s commitment's): the table is drawn after it, so every leaf's first block meets one with
  mass at most `|E| · 2^-1088` (`prEvent_tOpen_pre`, all `2^23` leaves, since the opened ones depend on the proof);
* **or a new edge**, made by `T`'s prover on the fake table: **`ProverStartT δ`**, the hypothesis left, a statement
  about `tOpenRun` alone: from any state of at most `Lb` edges, an opened leaf's first input is the input of an edge
  the run adds with probability at most `δ Lb`.

The state only grows (`liftSim_grow`), so `s'` has at most `Lb` edges when the final state does (`Good Lb`).

**`startBoundW_of_prover : ProverStartT δ → StartBoundW (ρW δ)`**, `ρW δ Lb = Lb · 2^23 · |E| · c64^17 + δ Lb`
(`ρW_le`: `≤ Lb · 2^-873 + δ Lb`), monotone with `δ` (`ρW_mono`); **`stepW_closed'`**: `StepW` from
`C5.WiringCheck5`, `AdaptOne wLayout` and `ProverStartT δ`, `δ` monotone.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (c64)
open MerkleHide.KeccakLeaf (keccakChain)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-! ### The state only grows -/

theorem progOracle_grow (t : RandomPermutationOracles.Domain) (s : SimState) :
    ∀ z ∈ support ((progOracle t).run s), s.1 <:+ z.2.1 ∧ z.2.2 = s.2 := by
  intro z hz
  rcases t with n | (x | y)
  · simp only [progOracle, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨List.suffix_refl _, rfl⟩
  · simp only [progOracle, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    simp only [MerkleHide.permWith, StateT.run_mk] at hp
    split at hp
    · simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨List.suffix_refl _, rfl⟩
    · simp only [support_map, Set.mem_image] at hp
      obtain ⟨y, -, rfl⟩ := hp
      exact ⟨List.suffix_cons _ _, rfl⟩
  · simp only [progOracle, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    simp only [MerkleHide.permWith, StateT.run_mk] at hp
    split at hp
    · simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨List.suffix_refl _, rfl⟩
    · simp only [support_map, Set.mem_image] at hp
      obtain ⟨x, -, rfl⟩ := hp
      exact ⟨List.suffix_cons _ _, rfl⟩

/-- **A model computation run in the simulator's model only adds edges** of its own, the programmed ones kept. -/
theorem liftSim_grow {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    ∀ (s : SimState), ∀ z ∈ support ((liftSim oa).run s), s.1 <:+ z.2.1 ∧ z.2.2 = s.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz
    simp only [liftSim, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨List.suffix_refl _, rfl⟩
  | query_bind t k ih =>
    intro s z hz
    simp only [liftSim, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨h1, h2⟩ := progOracle_grow t s w hw
    obtain ⟨h3, h4⟩ := ih w.1 w.2 z hz
    exact ⟨h1.trans h3, h4.trans h2⟩

/-! ### `T`'s opening before its leaves, split off the run -/

/-- **`T`'s opening before its leaves**: `T`'s fake table for the claim `clT` (its mask uniform on the fibre of the
answer `cT.ood` at `T`'s out-of-domain point), then `T`'s prover on it with the committed levels. -/
def tOpenRun (th : TH) (cT : Commitment) (clT : Claim) :
    StateT SimState ProbComp (Array K × Option Compile.Proof) := do
  let table ← liftSim (fakeTable tLayout clT th.2.2 cT.ood)
  let oT ← liftSim (proveClaimWith queryPermutation nonceFuel
    ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, th.2.1.toArray⟩ table cT clT)
  pure (table, oT)

/-- `postPre`'s last step: `T`'s opening before its leaves on `post₁`'s outcome. -/
def kT {σ₄ : Type} : Bool ⊕ (TH × σ₄ × Commitment × Claim) → StateT SimState ProbComp (Bool ⊕ TIn σ₄)
  | .inl b => pure (.inl b)
  | .inr a => (fun p ↦ .inr (a.1, a.2.1, a.2.2.1, a.2.2.2, p.1, p.2)) <$> tOpenRun a.1 a.2.2.1 a.2.2.2

variable {σ₃ σ₄ : Type}

/-- `postPre` before `T`'s opening: `post₁`, `T`'s handle carried. -/
def postA (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (q : σ₃ × TH) (o : Option Compile.Proof) : StateT SimState ProbComp (Bool ⊕ (TH × σ₄ × Commitment × Claim)) :=
  Sum.map id (fun r ↦ (q.2, r)) <$> liftSim (post₁ q.1 o)

variable (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))

theorem postPre_eq (q : σ₃ × TH) (o : Option Compile.Proof) : postPre post₁ q o = postA post₁ q o >>= kT := by
  unfold postPre postA
  rw [bind_map_left]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₄, cT, clT⟩
  · rfl
  · simp only [Sum.map_inr, kT, tOpenRun, map_bind, map_pure]

/-- **The run split before `T`'s opening.** -/
theorem bodyX_postPre {σ₁ σ₂ : Type} (simW : Bool) (D : Fin wLayout.dataDim → K)
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (st₁ : σ₁) :
    bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁) =
      bodyX simW D (midE mid₁ mid₂ st₁) (postA post₁) >>= kT := by
  rw [← bodyX_bindK simW D (midE mid₁ mid₂ st₁) (postA post₁) kT (fun _ ↦ rfl)]
  congr 1
  funext q o
  exact postPre_eq post₁ q o

/-- **Two model steps then a pair only grow the state**, the pair's first component the first step's. -/
theorem run_two_grow {α γ : Type} (X : OracleComp RandomPermutationOracles α)
    (f : α → OracleComp RandomPermutationOracles γ) (s : SimState) :
    ∀ z ∈ support ((liftSim X >>= fun a ↦ liftSim (f a) >>= fun b ↦
      (pure (a, b) : StateT SimState ProbComp (α × γ))).run s),
      (s.1 ++ s.2).length ≤ (z.2.1 ++ z.2.2).length := by
  intro z hz
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, w', hw', rfl⟩ := hz
  obtain ⟨h1, h2⟩ := liftSim_grow _ s w hw
  obtain ⟨h3, h4⟩ := liftSim_grow _ w.2 w' hw'
  have l1 := h1.length_le
  have l3 := h3.length_le
  simp only [List.length_append]
  rw [h4, h2]
  omega

/-- **One model step then a pair with a fixed first component.** -/
theorem run_pair_fst {γ : Type} (t : Array K) (Y : OracleComp RandomPermutationOracles γ) (s : SimState) :
    ∀ b ∈ support ((liftSim Y >>= fun oT ↦ (pure (t, oT) : StateT SimState ProbComp (Array K × γ))).run s),
      b.1.1 = t := by
  intro b hb
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hb
  obtain ⟨w, -, rfl⟩ := hb
  rfl

/-- A computation's mass on `False`. -/
theorem pr_false_le {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) : Pr{let _x ← mx}[False] ≤ c := by simp

/-- **`T`'s opening only grows the state.** -/
theorem tOpenRun_grow (th : TH) (cT : Commitment) (clT : Claim) (s : SimState) :
    ∀ z ∈ support ((tOpenRun th cT clT).run s), (s.1 ++ s.2).length ≤ (z.2.1 ++ z.2.2).length :=
  run_two_grow (fakeTable tLayout clT th.2.2 cT.ood) (fun table ↦ proveClaimWith queryPermutation nonceFuel
    ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, th.2.1.toArray⟩ table cT clT) s

/-! ### The edges before the fake table -/

/-- **An event of the first draw alone** is bounded by its probability there. -/
theorem prEvent_bind_le_of_imp {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (P : β → Prop) (Q : α → Prop)
    (h : ∀ a, ∀ b ∈ support (f a), P b → Q a) : Pr{let b ← mx >>= f}[P b] ≤ Pr{let a ← mx}[Q a] := by
  classical
  calc Pr{let b ← mx >>= f}[P b] = ∑' a, Pr{let x ← mx}[x = a] * Pr{let b ← f a}[P b] := prEvent_bind_eq_tsum _ _ _
    _ ≤ ∑' a, Pr{let x ← mx}[x = a] * Pr{let b ← (pure a : ProbComp α)}[Q b] := ENNReal.tsum_le_tsum fun a ↦ by
        gcongr
        by_cases hq : Q a
        · simp only [hq, prEvent_pure, ite_true]
          exact prEvent_le_one _
        · exact le_trans (prEvent_mono_of_support _ _ (fun _ ↦ False) fun b hb hP ↦ hq (h a b hb hP))
            (pr_false_le _ _)
    _ = Pr{let a ← mx >>= pure}[Q a] := (prEvent_bind_eq_tsum _ _ _).symm
    _ = Pr{let a ← mx}[Q a] := by rw [bind_pure]

theorem tLayout_n_le : tLayout.n ≤ 64 := by
  rw [V5zCore.tLayout_n]
  norm_num

/-- **The edges `l` before the fake table**: some leaf's first input is one's input with probability at most
`|l| · 2^23 · |E| · c64^17`. -/
theorem prEvent_tOpen_pre (th : TH) (cT : Commitment) (clT : Claim) (s : SimState)
    (l : List (KeccakState × KeccakState)) :
    Pr{let z ← (tOpenRun th cT clT).run s}[∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ e ∈ l,
      keccakChain.start (stackWordFast tLayout.n logInvRate z.1.1 i) = e.1] ≤
      l.length * ((2 ^ height tLayout.n : ℕ) * (Fintype.card E * c64 ^ 17)) := by
  set D := fakeData tLayout clT.point clT.value
  set tb : (Fin tLayout.maskDim → K) → Array K := fun r ↦ (tLayout.table D (fixMask tLayout D th.2.2 cT.ood r)).toArray
  have hrun : (tOpenRun th cT clT).run s = wordsDist tLayout.maskDim >>= fun r ↦
      (do
        let oT ← liftSim (proveClaimWith queryPermutation nonceFuel
          ⟨height tLayout.n, stackWordFast tLayout.n logInvRate (tb r), th.2.1.toArray⟩ (tb r) cT clT)
        pure (tb r, oT) : StateT SimState ProbComp _).run s := by
    unfold tOpenRun
    rw [StateT.run_bind, run_fakeTable, bind_map_left]
  rw [hrun]
  refine (prEvent_bind_le_of_imp _ _ _ (fun r ↦ ∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ e ∈ l,
    keccakChain.start (stackWordFast tLayout.n logInvRate (tb r) i) = e.1) fun r b hb hP ↦ ?_).trans ?_
  · rw [run_pair_fst (tb r) _ s b hb] at hP
    exact hP
  · calc _ ≤ ∑ i ∈ Finset.range (2 ^ height tLayout.n), Pr{let r ← wordsDist tLayout.maskDim}[∃ e ∈ l,
            keccakChain.start (stackWordFast tLayout.n logInvRate (tb r) i) = e.1] := prEvent_exists_finset_le _ _ _
      _ ≤ ∑ _i ∈ Finset.range (2 ^ height tLayout.n), (l.length : ℝ≥0∞) * (Fintype.card E * c64 ^ 17) := by
          refine Finset.sum_le_sum fun i hi ↦ prEvent_exists_mem_list_le _ _ _ fun e _ ↦ ?_
          have hi' : i < V5zCore.PlainZkTable.nLeaves tLayout := by
            rw [nLeaves_T]
            exact Finset.mem_range.1 hi
          exact prEvent_start_le tLayout tLayout_n_le D th.2.2 cT.ood hi'
            (V5zCore.PlainZkTable.blockFreeT ⟨i, hi'⟩) e.1
      _ = l.length * ((2 ^ height tLayout.n : ℕ) * (Fintype.card E * c64 ^ 17)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-! ### `T`'s prover's own edges: the hypothesis left -/

/-- **`T`'s prover does not make an opened leaf's first input** (the hypothesis left of `StartBoundW`): from any
state `s` of at most `Lb` edges (the run's and the programmed ones), `T`'s opening before its leaves (`tOpenRun`: the
fake table, its mask uniform on the fibre of the answer `cT.ood` at `T`'s out-of-domain point `th.2.2`, then `T`'s
prover with the committed levels `th.2.1`) adds an edge whose input is the first input `start (row i)` of a leaf `i`
its proof opens (`revOpen` against the committed levels), the run ending with at most `Lb` edges, with probability at
most `δ Lb`. -/
def ProverStartT (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (th : TH) (cT : Commitment) (clT : Claim) (s : SimState) (Lb : ℕ), (s.1 ++ s.2).length ≤ Lb →
    Pr{let z ← (tOpenRun th cT clT).run s}[(z.2.1 ++ z.2.2).length ≤ Lb ∧
      ∃ i ∈ revList tLayout (revOpen tLayout th.2.1.toArray (cT, clT) z.1.2),
      ∃ e ∈ z.2.1 ++ z.2.2, e ∉ s.1 ++ s.2 ∧
        keccakChain.start (stackWordFast tLayout.n logInvRate z.1.1 i) = e.1] ≤ δ Lb

/-- **`StartBoundW`'s bound from `T`'s prover's**: the edges before the fake table, at most `Lb`, each met by one of
the `2^23` leaves' first blocks with mass `|E| · c64^17`, and `T`'s prover's own (`δ Lb`). -/
def ρW (δ : ℕ → ℝ≥0∞) (Lb : ℕ) : ℝ≥0∞ :=
  Lb * ((2 ^ height tLayout.n : ℕ) * (Fintype.card E * c64 ^ 17)) + δ Lb

theorem ρW_mono {δ : ℕ → ℝ≥0∞} (hδ : Monotone δ) : Monotone (ρW δ) := fun a b hab ↦ by
  unfold ρW
  gcongr
  exact hδ hab

theorem add_mul_le {a b : ℕ} (h : a ≤ b) (C d : ℝ≥0∞) : (a : ℝ≥0∞) * C + d ≤ b * C + d := by
  gcongr

theorem good_le {σ₄ : Type} {Lb : ℕ} {z : (Bool ⊕ TIn σ₄) × SimState} (h : Good Lb z) :
    (z.2.1 ++ z.2.2).length ≤ Lb := h

/-- **From a state of more than `Lb` edges**, `T`'s opening never ends with at most `Lb`. -/
theorem tOpen_long (th : TH) (cT : Commitment) (clT : Claim) (s : SimState) (Lb : ℕ)
    (hs : ¬ (s.1 ++ s.2).length ≤ Lb) (c : ℝ≥0∞) (P : (Array K × Option Compile.Proof) × SimState → Prop)
    (hP : ∀ z, P z → (z.2.1 ++ z.2.2).length ≤ Lb) : Pr{let z ← (tOpenRun th cT clT).run s}[P z] ≤ c := by
  have hg := tOpenRun_grow th cT clT s
  generalize (tOpenRun th cT clT).run s = R at hg ⊢
  exact le_trans (prEvent_mono_of_support _ _ (fun _ ↦ False) fun z hz h ↦ hs ((hg z hz).trans (hP z h)))
    (pr_false_le _ _)

/-- **`StartBoundW` from `T`'s prover's own edges.** -/
theorem startBoundW_of_prover {δ : ℕ → ℝ≥0∞} (hP : ProverStartT δ) : StartBoundW (ρW δ) := by
  intro σ₁ σ₂ σ₃ σ₄ mid₁ mid₂ post₁ simW st₁ D s Lb
  rw [bodyX_postPre post₁, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w _ ↦ ?_
  rcases w with ⟨e, s'⟩
  rcases e with b | ⟨th, st₄, cT, clT⟩
  · refine le_trans (prEvent_mono_of_support _ _ (fun _ ↦ False) fun z hz h ↦ ?_) (pr_false_le _ _)
    simp only [kT, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨⟨x, hx, -⟩, -⟩ := h
    simp at hx
  · simp only [kT, StateT.run_map, prEvent_map]
    by_cases hs : (s'.1 ++ s'.2).length ≤ Lb
    · calc _ ≤ Pr{let z ← (tOpenRun th cT clT).run s'}[
              (∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ e ∈ s'.1 ++ s'.2,
                keccakChain.start (stackWordFast tLayout.n logInvRate z.1.1 i) = e.1) ∨
              ((z.2.1 ++ z.2.2).length ≤ Lb ∧ ∃ i ∈ revList tLayout (revOpen tLayout th.2.1.toArray (cT, clT) z.1.2),
                ∃ e ∈ z.2.1 ++ z.2.2, e ∉ s'.1 ++ s'.2 ∧
                  keccakChain.start (stackWordFast tLayout.n logInvRate z.1.1 i) = e.1)] := by
            refine prEvent_mono_of_support _ _ _ fun z _ h ↦ ?_
            obtain ⟨⟨x, hx, i, hi, e, he, heq⟩, hg⟩ := h
            have hx' := Sum.inr.inj hx
            subst hx'
            by_cases hes : e ∈ s'.1 ++ s'.2
            · exact Or.inl ⟨i, Finset.mem_range.2 (nLeaves_T ▸ lt_of_mem_revList hi), e, hes, heq⟩
            · exact Or.inr ⟨good_le hg, i, hi, e, he, hes, heq⟩
        _ ≤ _ + _ := prEvent_or_le _ _ _
        _ ≤ (s'.1 ++ s'.2).length * ((2 ^ height tLayout.n : ℕ) * (Fintype.card E * c64 ^ 17)) + δ Lb :=
            add_le_add (prEvent_tOpen_pre th cT clT s' _) (hP th cT clT s' Lb hs)
        _ ≤ ρW δ Lb := by
            unfold ρW
            exact add_mul_le hs _ _
    · exact tOpen_long th cT clT s' Lb hs _ _ fun z h ↦ good_le h.2

/-! ### In numbers, and `StepW` -/

/-- **`ρW δ Lb ≤ Lb · 2^-873 + δ Lb`**: `2^23 · 2^192 · 2^-1088 = 2^-873` an edge. -/
theorem ρW_le (δ : ℕ → ℝ≥0∞) (Lb : ℕ) : ρW δ Lb ≤ Lb * (2 : ℝ≥0∞)⁻¹ ^ 873 + δ Lb := by
  have hc : c64 = (2 : ℝ≥0∞)⁻¹ ^ 64 := by rw [PcsQuotient.EndToEnd.c64_eq, ENNReal.inv_pow]
  have hN : ((2 ^ height tLayout.n : ℕ) : ℝ≥0∞) = 2 ^ 23 := by
    simp only [height, V5zCore.tLayout_n, PcsQuotient.laneFold, logInvRate]
    norm_num
  have hE : (Fintype.card E : ℝ≥0∞) = 2 ^ 192 := by
    rw [Fintype.card_eq_nat_card, V5z.Values.card_E']
    norm_num
  have e2 : (2 : ℝ≥0∞) ^ 23 * (2 ^ 192 * ((2 : ℝ≥0∞)⁻¹ ^ 64) ^ 17) = (2 : ℝ≥0∞)⁻¹ ^ 873 := by
    rw [← pow_mul, show (2 : ℝ≥0∞) ^ 23 * (2 ^ 192 * (2 : ℝ≥0∞)⁻¹ ^ (64 * 17)) =
      2 ^ 215 * (2 : ℝ≥0∞)⁻¹ ^ (873 + 215) by ring_nf]
    exact E2ECompleteness.two_pow_mul_inv_pow _ _
  unfold ρW
  rw [hc, hN, hE, e2]

/-- **`StepW` from `C5.WiringCheck5`, `AdaptOne wLayout` and `T`'s prover's own edges' bound** (`δ` monotone):
`stepW_closed` at `ρW δ`. -/
theorem stepW_closed' (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞} (hA : ∀ Qpre, AdaptOne wLayout goodW ε Qpre)
    {δ : ℕ → ℝ≥0∞} (hP : ProverStartT δ) (hδ : Monotone δ) :
    StepW fun Q ↦ epsW ε (κW (ρW δ)) (4 * Q + QrWT) + δT :=
  stepW_closed hW hA (startBoundW_of_prover hP) (ρW_mono hδ)

/-- **`κW (ρW δ) Q ≤ δ (Q + cW) + (Q + 2^48) · (2^-873 + 2^-486)`.** -/
theorem κW_ρW_le (δ : ℕ → ℝ≥0∞) (Q : ℕ) :
    κW (ρW δ) Q ≤ δ (Q + cW) + ((Q : ℝ≥0∞) + 2 ^ 48) * ((2 : ℝ≥0∞)⁻¹ ^ 873 + (2 : ℝ≥0∞)⁻¹ ^ 486) := by
  have hW : ((Q + cW : ℕ) : ℝ≥0∞) ≤ (Q : ℝ≥0∞) + 2 ^ 48 := by
    push_cast
    gcongr
    exact_mod_cast cW_lt.le
  calc κW (ρW δ) Q ≤ ρW δ (Q + cW) + ((Q : ℝ≥0∞) + 2 ^ 48) * (2 : ℝ≥0∞)⁻¹ ^ 486 := κW_le _ _
    _ ≤ ((Q + cW : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 873 + δ (Q + cW) +
          ((Q : ℝ≥0∞) + 2 ^ 48) * (2 : ℝ≥0∞)⁻¹ ^ 486 := by gcongr; exact ρW_le δ _
    _ ≤ ((Q : ℝ≥0∞) + 2 ^ 48) * (2 : ℝ≥0∞)⁻¹ ^ 873 + δ (Q + cW) +
          ((Q : ℝ≥0∞) + 2 ^ 48) * (2 : ℝ≥0∞)⁻¹ ^ 486 := by gcongr
    _ = _ := by ring

end

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.prEvent_tOpen_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.prEvent_tOpen_pre

/-- info: 'V5z.StepWT.GlueW.startBoundW_of_prover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.startBoundW_of_prover

/-- info: 'V5z.StepWT.GlueW.ρW_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.ρW_le

/-- info: 'V5z.StepWT.GlueW.stepW_closed'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.stepW_closed'

/-- info: 'V5z.StepWT.GlueW.κW_ρW_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.κW_ρW_le
