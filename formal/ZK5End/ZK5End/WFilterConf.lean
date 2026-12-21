-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW` with `T` simulated first): `NoConfBoundWL` discharged, and `StepW` from `C5.WiringCheck5`
-- and `AdaptOne wLayout` alone (`stepW_final`). The capacities' and the first blocks' bounds are `NoConfW`'s
-- `capBad_le` and `NoConfStart`'s `prEvent_tOpen_pre`.
import ZK5End.WFilterGlue

/-!
# The lookups agree but with negligible probability

With `T`'s prover's log `lg` kept privately in front of `T`'s opened leaves `vOf x` (`WFilterGlue`), the lookups agree
(`Agree (vOf x) (lg ++ vOf x) W E`) as soon as (`agree_of`): every logged call is the state's forward answer, no
leaf's edge shares an output with an edge of the state, and an input only with an edge the prover made (logged).
A leaf's edge's input is its first block or a chain answer's capacity (`mem_vOf`, `NoConfW.cap_absorbIn`), so the
lookups disagree only if (`agree_vOf`)

* **a chain answer's capacity is an edge's** (`CapBad`): `capBad_le`, `2 · L · 2^-512` an answer;
* **an opened leaf's first block is the input of an edge made before `T`'s fake table** (the state `s'` then):
  `prEvent_tOpen_pre`, `|s'| · 2^23 · |E| · 2^-1088`. The edges `T`'s prover makes are logged (`logRun_facts`: every
  new edge has a logged input, the prover making no inverse call), so they cost nothing.

**`noConfBoundWL : NoConfBoundWL qoT (κW (ρW 0))`**, and **`stepW_final`**: `StepW (ζW ε)` from `C5.WiringCheck5`
and `AdaptOne wLayout goodW ε`, `ζW ε Q = epsW ε (κW (ρW 0)) (4 Q + QrWT) + δT`, with
`κW (ρW 0) Q ≤ (Q + 2^48) · (2^-873 + 2^-486)` (`κW_ρW0_le`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (c64)
open PcsQuotient.EndToEnd.Eager (forwardLookup_mem inverseLookup_mem)
open V5zCore.PlainZkTable.Emulate (PE Agree forwardLookup_append inverseLookup_append fl_none il_none_of)
open MerkleHide.KeccakLeaf (keccakChain)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-! ### The lookups' agreement from the edges -/

/-- **The lookups agree** when every logged edge is the state's forward answer, no edge of `V` shares an output
with an edge of the state, and an edge of `V` shares an input only with an edge of `E` whose input is logged. -/
theorem agree_of {V lg E W : PE} (L1 : ∀ e ∈ lg, forwardLookup (E ++ W) e.1 = some e.2)
    (hA : ∀ e ∈ V, ∀ e' ∈ E ++ W, e.2 ≠ e'.2)
    (hB : ∀ e ∈ V, ∀ e' ∈ E ++ W, e.1 = e'.1 → e' ∈ E ∧ e.1 ∈ lg.map Prod.fst) :
    Agree V (lg ++ V) W E := by
  refine ⟨fun p ↦ ?_, fun q ↦ ?_, fun e he ↦ ?_⟩
  · simp only [forwardLookup_append]
    cases hlg : forwardLookup lg p with
    | some y =>
      have h1 := L1 _ (forwardLookup_mem hlg)
      have hEW := forwardLookup_mem h1
      rw [forwardLookup_append] at h1
      cases hE : forwardLookup E p with
      | some y' =>
        rw [hE, Option.some_or] at h1
        rw [h1]
        rfl
      | none =>
        rw [hE, Option.none_or] at h1
        cases hV : forwardLookup V p with
        | none => rw [h1]; rfl
        | some y₀ =>
          exfalso
          have hB' := hB _ (forwardLookup_mem hV) _ hEW rfl
          exact fl_none hE _ hB'.1 rfl
    | none =>
      cases hV : forwardLookup V p with
      | none => rfl
      | some y₀ =>
        cases hE : forwardLookup E p with
        | none => rfl
        | some y' =>
          exfalso
          have hB' := hB _ (forwardLookup_mem hV) _ (List.mem_append_left _ (forwardLookup_mem hE)) rfl
          obtain ⟨e, he, he1⟩ := List.mem_map.1 hB'.2
          exact fl_none hlg e he he1
  · simp only [inverseLookup_append]
    cases hV : inverseLookup V q with
    | none => rfl
    | some a =>
      have hE : inverseLookup E q = none :=
        il_none_of fun e' he' h ↦ hA _ (inverseLookup_mem hV) e' (List.mem_append_left _ he') h.symm
      rw [hE]
      rfl
  · rcases List.mem_append.1 he with he | he
    · have h := forwardLookup_mem (L1 e he)
      simp only [List.map_append, List.mem_append, List.mem_map]
      rcases List.mem_append.1 h with h | h
      · exact Or.inl ⟨_, h, rfl⟩
      · exact Or.inr (Or.inr ⟨_, h, rfl⟩)
    · simp only [List.map_append, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl ⟨e, he, rfl⟩)

variable {σ₄ : Type}

/-- **An edge of `T`'s opened leaves**: leaf `i`'s chain's `k`-th call. -/
theorem mem_vOf {x : TIn σ₄} {e : KeccakState × KeccakState} (he : e ∈ vOf x) :
    ∃ i ∈ revList tLayout (revOpen tLayout x.1.2.1.toArray (x.2.2.1, x.2.2.2.1) x.2.2.2.2.2), ∃ k : Fin 4,
      e = (keccakChain.inp (stackWordFast tLayout.n logInvRate x.2.2.2.2.1 i) (ysAt x.1.1 i) k, ysAt x.1.1 i k) := by
  simp only [vOf, List.mem_flatMap] at he
  obtain ⟨i, hiR, he⟩ := he
  simp only [MerkleHide.Chain.edges, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at he
  obtain ⟨k, rfl⟩ := he
  exact ⟨i, hiR, k, rfl⟩

/-- **The lookups agree** unless a chain answer's capacity is an edge's, or an opened leaf's first block is the
input of an edge of `E'` (the state before the prover) or `W`, given the log's facts. -/
theorem agree_vOf (x : TIn σ₄) (lg E' : PE) (s : SimState)
    (L1 : ∀ e ∈ lg, forwardLookup (s.1 ++ s.2) e.1 = some e.2)
    (L2 : ∀ e ∈ s.1, e ∈ E' ∨ e.1 ∈ lg.map Prod.fst)
    (hcap : ¬ ∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4,
      CapBad i k ((.inr x : Bool ⊕ TIn σ₄), s))
    (hst : ¬ ∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ e ∈ E' ++ s.2,
      keccakChain.start (stackWordFast tLayout.n logInvRate x.2.2.2.2.1 i) = e.1) :
    Agree (vOf x) (lg ++ vOf x) s.2 s.1 := by
  refine agree_of L1 (fun e he e' he' h ↦ ?_) (fun e he e' he' h ↦ ?_)
  · obtain ⟨i, hiR, k, rfl⟩ := mem_vOf he
    have hi : i < 2 ^ height tLayout.n := nLeaves_T ▸ lt_of_mem_revList hiR
    exact hcap ⟨i, Finset.mem_range.2 hi, k, x, rfl, e', he', Or.inr (congrArg cap h)⟩
  · obtain ⟨i, hiR, k, rfl⟩ := mem_vOf he
    have hi : i < 2 ^ height tLayout.n := nLeaves_T ▸ lt_of_mem_revList hiR
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp only [MerkleHide.Chain.inp, Fin.cases_zero] at h ⊢
      rcases List.mem_append.1 he' with hE | hW
      · rcases L2 e' hE with hE' | hlg
        · exact absurd ⟨i, Finset.mem_range.2 hi, e', List.mem_append_left _ hE', h⟩ hst
        · exact ⟨hE, by rw [h]; exact hlg⟩
      · exact absurd ⟨i, Finset.mem_range.2 hi, e', List.mem_append_right _ hW, h⟩ hst
    · exfalso
      refine hcap ⟨i, Finset.mem_range.2 hi, k'.castSucc, x, rfl, e', he', Or.inl ?_⟩
      simp only [MerkleHide.Chain.inp, Fin.cases_succ] at h
      rw [← h]
      exact (cap_absorbIn _ _).symm

/-! ### `T`'s opening with its log, split off the run -/

/-- **`T`'s opening before its leaves, its prover logged.** -/
def tOpenRunL (th : TH) (cT : Commitment) (clT : Claim) :
    StateT SimState ProbComp (Array K × Option Compile.Proof × PE) := do
  let table ← liftSim (fakeTable tLayout clT th.2.2 cT.ood)
  let p ← liftSim (logRun (proveClaimWith queryPermutation nonceFuel
    ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, th.2.1.toArray⟩ table cT clT))
  pure (table, p.1, p.2)

/-- `postPreL`'s last step: `T`'s opening, logged, on `post₁`'s outcome. -/
def kTL : Bool ⊕ (TH × σ₄ × Commitment × Claim) → StateT SimState ProbComp (Bool ⊕ TInL σ₄)
  | .inl b => pure (.inl b)
  | .inr a => (fun p ↦ .inr ((a.1, a.2.1, a.2.2.1, a.2.2.2, p.1, p.2.1), p.2.2)) <$> tOpenRunL a.1 a.2.2.1 a.2.2.2

variable {σ₃ : Type}
  (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))

theorem postPreL_eq (q : σ₃ × TH) (o : Option Compile.Proof) : postPreL post₁ q o = postA post₁ q o >>= kTL := by
  unfold postPreL postA
  rw [bind_map_left]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₄, cT, clT⟩
  · rfl
  · simp only [Sum.map_inr, kTL, tOpenRunL, map_bind, map_pure]

theorem bodyX_postPreL {σ₁ σ₂ : Type} (simW : Bool) (D : Fin wLayout.dataDim → K)
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (st₁ : σ₁) :
    bodyX simW D (midE mid₁ mid₂ st₁) (postPreL post₁) =
      bodyX simW D (midE mid₁ mid₂ st₁) (postA post₁) >>= kTL := by
  rw [← bodyX_bindK simW D (midE mid₁ mid₂ st₁) (postA post₁) kTL (fun _ ↦ rfl)]
  congr 1
  funext q o
  exact postPreL_eq post₁ q o

/-- **The log dropped, `tOpenRunL` is `tOpenRun`.** -/
theorem tOpenRun_eq_mapL (th : TH) (cT : Commitment) (clT : Claim) :
    tOpenRun th cT clT = (fun p ↦ (p.1, p.2.1)) <$> tOpenRunL th cT clT := by
  unfold tOpenRun tOpenRunL
  simp only [map_bind, map_pure]
  refine bind_congr fun table ↦ ?_
  conv_lhs => rw [← fst_logRun (proveClaimWith queryPermutation nonceFuel _ table cT clT)]
  rw [liftSim_map', bind_map_left]

/-- **The log's facts after a free draw and a logged computation** making no inverse call: the programmed edges
kept, every logged edge the state's forward answer, every new edge with a logged input. -/
theorem tOpenG_facts {γ : Type} (F : OracleComp RandomPermutationOracles (Array K)) (hF : QCR F 0)
    (P : Array K → OracleComp RandomPermutationOracles γ) (hP : ∀ t, QueryCostAtMost (P t) invCost 0)
    (s : SimState) :
    ∀ z ∈ support ((do
      let table ← liftSim F
      let p ← liftSim (logRun (P table))
      pure (table, p.1, p.2) : StateT SimState ProbComp (Array K × γ × PE)).run s),
      z.2.2 = s.2 ∧ (∀ e ∈ z.1.2.2, forwardLookup (z.2.1 ++ z.2.2) e.1 = some e.2) ∧
        (∀ e ∈ z.2.1, e ∈ s.1 ∨ e.1 ∈ z.1.2.2.map Prod.fst) := by
  intro z hz
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, w', hw', rfl⟩ := hz
  obtain ⟨hl, hw2⟩ := liftSim_len F 0 hF s w hw
  have hw1 : w.2.1 = s.1 :=
    ((liftSim_grow F s w hw).1.eq_of_length (le_antisymm (liftSim_grow F s w hw).1.length_le
      (by simpa using hl))).symm
  obtain ⟨g1, g2, g3, -⟩ := logRun_facts (P w.1) (hP _) [] w.2 (by simp) w' hw'
  refine ⟨g1.trans hw2, g2, fun e he ↦ ?_⟩
  rcases g3 e he with h | h
  · exact Or.inl (hw1 ▸ h)
  · exact Or.inr h

/-- `fakeTable` makes no call, abstract in its arguments. -/
theorem qcr_fakeTable (L : V5zCore.Layout) (claim : Claim) (z : List E) (o : E) :
    QCR (fakeTable L claim z o) 0 :=
  queryCost_fakeTable rfl

/-- `tOpenRunL` at an arbitrary layout (so that proofs never meet the concrete `tLayout`). -/
def tOpenRunLG (L : V5zCore.Layout) (th : TH) (cT : Commitment) (clT : Claim) :
    StateT SimState ProbComp (Array K × Option Compile.Proof × PE) := do
  let table ← liftSim (fakeTable L clT th.2.2 cT.ood)
  let p ← liftSim (logRun (proveClaimWith queryPermutation nonceFuel
    ⟨height L.n, stackWordFast L.n logInvRate table, th.2.1.toArray⟩ table cT clT))
  pure (table, p.1, p.2)

set_option linter.constructorNameAsVariable false in
theorem tOpenRunLG_facts (L : V5zCore.Layout) (th : TH) (cT : Commitment) (clT : Claim) (s : SimState) :
    ∀ z ∈ support ((tOpenRunLG L th cT clT).run s),
      z.2.2 = s.2 ∧ (∀ e ∈ z.1.2.2, forwardLookup (z.2.1 ++ z.2.2) e.1 = some e.2) ∧
        (∀ e ∈ z.2.1, e ∈ s.1 ∨ e.1 ∈ z.1.2.2.map Prod.fst) := by
  intro z hz
  unfold tOpenRunLG at hz
  exact tOpenG_facts (fakeTable L clT th.2.2 cT.ood) (qcr_fakeTable L clT th.2.2 cT.ood)
    (fun table : Array K ↦ proveClaimWith queryPermutation nonceFuel
      ⟨height L.n, stackWordFast L.n logInvRate table, th.2.1.toArray⟩ table cT clT)
    (fun table : Array K ↦ fwdOnly_proveClaimWith ⟨height L.n, stackWordFast L.n logInvRate table, th.2.1.toArray⟩
      table cT clT) s z hz

theorem tOpenRunL_eq_G (th : TH) (cT : Commitment) (clT : Claim) :
    tOpenRunL th cT clT = tOpenRunLG tLayout th cT clT := by
  unfold tOpenRunL tOpenRunLG
  rfl

theorem tOpenRunL_facts (th : TH) (cT : Commitment) (clT : Claim) (s : SimState) :
    ∀ z ∈ support ((tOpenRunL th cT clT).run s),
      z.2.2 = s.2 ∧ (∀ e ∈ z.1.2.2, forwardLookup (z.2.1 ++ z.2.2) e.1 = some e.2) ∧
        (∀ e ∈ z.2.1, e ∈ s.1 ∨ e.1 ∈ z.1.2.2.map Prod.fst) := by
  rw [tOpenRunL_eq_G]
  exact tOpenRunLG_facts tLayout th cT clT s

/-! ### The bound -/

set_option linter.constructorNameAsVariable false in
/-- **The lookups disagree** with probability at most `κW (ρW 0) Q`, in either world. -/
theorem noConfBoundWL : NoConfBoundWL qoT (κW (ρW 0)) := by
  intro σ₁ σ₂ σ₃ σ₄ mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀
  have hqc : ∀ tt, QCR (tCommitM tt) qoT := fun tt ↦
    (queryCost_tCommitM tt).mono (tCommit_le_comCost.trans (le_max_left _ _))
  have hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qoT := fun tree t c cl hv ↦
    (queryCost_proveClaimWithT tree t c cl hv).mono (le_max_right _ _)
  have hI := inv_bodyX post₁ hqc hqo mid₁ mid₂ h₂ h₃ h₄ hs₂ hs₄ simW y.1 y.2
  unfold Inv at hI
  have hI2 := hI (E₀, [])
  set Lb := Qp + (E2ECompleteness.Pcs.Cost.comCost wLayout.n + (Q₂ + (qoT + Q₃)) +
    (V5zCore.PlainZkTable.qpo wLayout.n + (Q₄ + qoT))) + 4 * 2 ^ height wLayout.n with hLb
  have hLbQ : Lb ≤ Q + cW := by
    rw [hLb, cW]
    generalize E2ECompleteness.Pcs.Cost.comCost wLayout.n = a at *
    generalize V5zCore.PlainZkTable.qpo wLayout.n = b at *
    generalize 4 * 2 ^ height wLayout.n = c at *
    generalize 4 * 2 ^ height tLayout.n = d at *
    generalize qoT = e at *
    omega
  -- the capacities, on the run without the log
  have hcap : ∀ i ∈ Finset.range (2 ^ height tLayout.n), ∀ k : Fin 4,
      Pr{let z ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, [])}[CapBad i k z ∧ Good Lb z] ≤
        Lb * (2 * c64 ^ 8) := fun i hi k ↦
    capBad_le post₁ mid₁ mid₂ simW y.1 y.2 (E₀, []) _ rfl (Finset.mem_range.1 hi) k Lb
  -- the first blocks, on the run with the log
  have hstart : Pr{let z ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPreL post₁)).run (E₀, [])}[
      ConfTL z ∧ ¬ (∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4, CapBad i k (Prod.map outFst id z)) ∧
        Good Lb (Prod.map outFst id z)] ≤ ρW 0 Lb := by
    rw [bodyX_postPreL post₁, StateT.run_bind]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w _ ↦ ?_
    rcases w with ⟨e, s'⟩
    rcases e with b | ⟨th, st₄, cT, clT⟩
    · refine le_trans (prEvent_mono_of_support _ _ (fun _ ↦ False) fun z hz h ↦ ?_) (pr_false_le _ _)
      simp only [kTL, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨⟨x, hx, -⟩, -⟩ := h
      cases hx
    · simp only [kTL, StateT.run_map, prEvent_map]
      have hmapT : ∀ (Φ : Array K → SimState → Prop),
          Pr{let z ← (tOpenRunL th cT clT).run s'}[Φ z.1.1 z.2] =
            Pr{let z ← (tOpenRun th cT clT).run s'}[Φ z.1.1 z.2] := by
        intro Φ
        rw [tOpenRun_eq_mapL, StateT.run_map, prEvent_map]
      have hf := tOpenRunL_facts th cT clT s'
      generalize (tOpenRunL th cT clT).run s' = M at hf hmapT ⊢
      by_cases hs : (s'.1 ++ s'.2).length ≤ Lb
      · refine le_trans (prEvent_mono_of_support _ _ (fun z ↦ ∃ i ∈ Finset.range (2 ^ height tLayout.n),
          ∃ e ∈ s'.1 ++ s'.2, keccakChain.start (stackWordFast tLayout.n logInvRate z.1.1 i) = e.1)
          fun z hz h ↦ ?_) ?_
        · obtain ⟨⟨x, hx, hnA⟩, hnc, -⟩ := h
          have hx' := Sum.inr.inj hx
          subst hx'
          obtain ⟨f1, f2, f3⟩ := hf z hz
          by_contra hst
          refine hnA (agree_vOf _ z.1.2.2 s'.1 z.2 f2 f3 hnc ?_)
          rw [f1]
          exact hst
        · rw [hmapT (fun t _ ↦ ∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ e ∈ s'.1 ++ s'.2,
            keccakChain.start (stackWordFast tLayout.n logInvRate t i) = e.1)]
          refine (prEvent_tOpen_pre th cT clT s' _).trans ?_
          unfold ρW
          simp only [Pi.zero_apply, add_zero]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) zero_le
      · refine le_trans (prEvent_mono_of_support _ _ (fun z ↦ (z.2.1 ++ z.2.2).length ≤ Lb)
          fun z _ h ↦ h.2.2) ?_
        rw [hmapT (fun _ s ↦ (s.1 ++ s.2).length ≤ Lb)]
        exact tOpen_long th cT clT s' Lb hs _ _ fun z h ↦ h
  have hmap := run_bodyX_mapL post₁ simW y.2 (midE mid₁ mid₂ y.1) (E₀, [])
  generalize (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, []) = R' at hI2 hcap hmap
  generalize (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPreL post₁)).run (E₀, []) = X at hmap hstart ⊢
  subst hmap
  have hGood : ∀ z ∈ support X, Good Lb (Prod.map outFst id z) := by
    intro z hz
    obtain ⟨h1, h2, -⟩ := hI2 (Prod.map outFst id z) (mem_support_map_of_mem _ X z hz)
    simp only [List.length_nil, zero_add] at h1 h2
    simp only [Good, List.length_append]
    rw [hLb]
    generalize E2ECompleteness.Pcs.Cost.comCost wLayout.n + (Q₂ + (qoT + Q₃)) +
      (V5zCore.PlainZkTable.qpo wLayout.n + (Q₄ + qoT)) = A at h1 ⊢
    generalize 4 * 2 ^ height wLayout.n = B at h2 ⊢
    omega
  have hcapX : Pr{let z ← X}[∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4,
      CapBad i k (Prod.map outFst id z) ∧ Good Lb (Prod.map outFst id z)] ≤
      Lb * ((2 ^ height tLayout.n : ℕ) * (4 * (2 * c64 ^ 8))) := by
    calc _ = Pr{let z ← Prod.map outFst id <$> X}[∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4,
            CapBad i k z ∧ Good Lb z] :=
          (prEvent_map X (Prod.map outFst id) (fun z ↦ ∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4,
            CapBad i k z ∧ Good Lb z)).symm
      _ ≤ ∑ _i ∈ Finset.range (2 ^ height tLayout.n), ∑ _k : Fin 4, (Lb : ℝ≥0∞) * (2 * c64 ^ 8) :=
          (prEvent_exists_finset_le _ _ _).trans (Finset.sum_le_sum fun i hi ↦
            (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hcap i hi k))
      _ = Lb * ((2 ^ height tLayout.n : ℕ) * (4 * (2 * c64 ^ 8))) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          ring
  calc Pr{let z ← X}[ConfTL z]
      ≤ Pr{let z ← X}[(∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4,
            CapBad i k (Prod.map outFst id z) ∧ Good Lb (Prod.map outFst id z)) ∨
          (ConfTL z ∧ ¬ (∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4,
            CapBad i k (Prod.map outFst id z)) ∧ Good Lb (Prod.map outFst id z))] :=
        prEvent_mono_of_support _ _ _ fun z hz h ↦ by
          by_cases hc : ∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4, CapBad i k (Prod.map outFst id z)
          · obtain ⟨i, hi, k, hk⟩ := hc
            exact Or.inl ⟨i, hi, k, hk, hGood z hz⟩
          · exact Or.inr ⟨h, hc, hGood z hz⟩
    _ ≤ _ + _ := prEvent_or_le _ _ _
    _ ≤ Lb * ((2 ^ height tLayout.n : ℕ) * (4 * (2 * c64 ^ 8))) + ρW 0 Lb := add_le_add hcapX hstart
    _ ≤ κW (ρW 0) Q := by
        unfold κW
        rw [add_comm]
        exact add_le_add (ρW_mono (fun _ _ _ ↦ le_rfl) hLbQ)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hLbQ) zero_le)

/-! ### `StepW`, closed -/

/-- **`W`'s step's error**: `epsW` at `AdaptOne`'s `ε` and the leaves' conflicts `κW (ρW 0)`, at `4 Q + QrWT`
calls, plus `δT`. -/
def ζW (ε : ℕ → ℝ≥0∞) (Q : ℕ) : ℝ≥0∞ := epsW ε (κW (ρW 0)) (4 * Q + QrWT) + δT

/-- **`StepW` from `C5.WiringCheck5` and `AdaptOne wLayout goodW ε` alone.** -/
theorem stepW_final (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞} (hA : ∀ Qpre, AdaptOne wLayout goodW ε Qpre) :
    StepW (ζW ε) :=
  stepW_of_noConfL hW hA noConfBoundWL

/-- **`κW (ρW 0) Q ≤ (Q + 2^48) · (2^-873 + 2^-486)`.** -/
theorem κW_ρW0_le (Q : ℕ) :
    κW (ρW 0) Q ≤ ((Q : ℝ≥0∞) + 2 ^ 48) * ((2 : ℝ≥0∞)⁻¹ ^ 873 + (2 : ℝ≥0∞)⁻¹ ^ 486) := by
  have h := κW_ρW_le 0 Q
  simpa only [Pi.zero_apply, zero_add] using h

end

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.noConfBoundWL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.noConfBoundWL

/-- info: 'V5z.StepWT.GlueW.stepW_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.stepW_final

/-- info: 'V5z.StepWT.GlueW.κW_ρW0_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.κW_ρW0_le
