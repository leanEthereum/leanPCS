-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW` with `T` simulated first): a log of a computation's forward calls of `π`, and what it
-- records when run in the simulator's model, for `T`'s prover (`WFilterGlue.lean`).
import ZK5End.AdaptGlueW
import ZK5End.EmulateShadow

/-!
# A log of the forward calls

`logImpl` answers every call by the model and records each forward call `π x = y` as the edge `(x, y)`, the last
first; `logRun X` is `X` with its log. The log changes nothing (`fst_logRun`: `X` is `logRun X`'s first
component) and costs nothing (`qcr_logRun`).

**`logRun_facts`**: run in the simulator's model (`liftSim`) from a state `s`, a computation making no inverse call
(`QueryCostAtMost X invCost 0`) ends with the programmed edges unchanged, every logged edge the state's forward
answer (`forwardLookup (E ++ W) x = some y`), and every edge of the final state one of `s`'s or with a logged input.
**`fwdOnly_proveClaimWith`**: mumbai's prover makes no inverse call.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open V5zCore.PlainZkTable.Emulate (PE permWith_fwd_some permWith_fwd_none fl_none)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-! ### The log -/

/-- **Every call answered by the model, each forward call `π x = y` recorded** as the edge `(x, y)`. -/
def logImpl : QueryImpl RandomPermutationOracles (StateT PE (OracleComp RandomPermutationOracles))
  | .inl n => StateT.mk fun l ↦ (fun u ↦ (u, l)) <$> liftM (RandomPermutationOracles.query (.inl n))
  | .inr (.forward x) => StateT.mk fun l ↦
      (fun y ↦ (y, (x, y) :: l)) <$> liftM (RandomPermutationOracles.query (.inr (.forward x)))
  | .inr (.inverse y) => StateT.mk fun l ↦
      (fun u ↦ (u, l)) <$> liftM (RandomPermutationOracles.query (.inr (.inverse y)))

/-- **A computation with the log of its forward calls.** -/
def logRun {α : Type} (X : OracleComp RandomPermutationOracles α) : OracleComp RandomPermutationOracles (α × PE) :=
  (simulateQ logImpl X).run []

theorem run_qb_log {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp RandomPermutationOracles α) (l : PE) :
    (simulateQ logImpl (liftM (RandomPermutationOracles.query t) >>= k)).run l =
      (logImpl t).run l >>= fun p ↦ (simulateQ logImpl (k p.1)).run p.2 := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    StateT.run_bind]

/-- A step of the log: the query, its answer, the log moved by a function of the answer. -/
theorem logImpl_run (t : RandomPermutationOracles.Domain) (l : PE) :
    ∃ g : RandomPermutationOracles.Range t → PE,
      (logImpl t).run l = (fun u ↦ (u, g u)) <$> liftM (RandomPermutationOracles.query t) := by
  rcases t with n | (x | y)
  · exact ⟨fun _ ↦ l, rfl⟩
  · exact ⟨fun y ↦ (x, y) :: l, rfl⟩
  · exact ⟨fun _ ↦ l, rfl⟩

/-- **The log changes nothing.** -/
theorem fst_run_log {α : Type} (X : OracleComp RandomPermutationOracles α) :
    ∀ l : PE, Prod.fst <$> (simulateQ logImpl X).run l = X := by
  induction X using OracleComp.inductionOn with
  | pure a => intro l; simp
  | query_bind t k ih =>
    intro l
    rw [run_qb_log]
    obtain ⟨g, hg⟩ := logImpl_run t l
    rw [hg, bind_map_left, map_bind]
    exact bind_congr fun u ↦ ih u (g u)

theorem fst_logRun {α : Type} (X : OracleComp RandomPermutationOracles α) : Prod.fst <$> logRun X = X :=
  fst_run_log X []

/-- **The log costs nothing.** -/
theorem qcr_run_log {α : Type} (X : OracleComp RandomPermutationOracles α) :
    ∀ (Q : ℕ) (l : PE), QueryCostAtMost X permutationCallCost Q →
      QueryCostAtMost ((simulateQ logImpl X).run l) permutationCallCost Q := by
  induction X using OracleComp.inductionOn with
  | pure a => intro Q l _; simp only [simulateQ_pure, StateT.run_pure]; exact qcr_pure _ _
  | query_bind t k ih =>
    intro Q l hQ
    rw [isWeightBound_query_bind_iff] at hQ
    rw [run_qb_log]
    obtain ⟨g, hg⟩ := logImpl_run t l
    rw [hg, bind_map_left, isWeightBound_query_bind_iff]
    exact ⟨hQ.1, fun u ↦ ih u _ (g u) (hQ.2 u)⟩

theorem qcr_logRun {α : Type} {X : OracleComp RandomPermutationOracles α} {Q : ℕ} (h : QCR X Q) :
    QCR (logRun X) Q :=
  qcr_run_log X Q [] h

/-! ### No inverse call -/

/-- **The cost that counts inverse calls.** -/
def invCost : RandomPermutationOracles.Domain → ℕ
  | .inr (.inverse _) => 1
  | _ => 0

/-- Any computation is bounded by the zero weight. -/
theorem qcr_zero_weight {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (X : OracleComp spec α) :
    QueryCostAtMost X (fun _ ↦ 0) 0 := by
  induction X using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff]
    exact ⟨le_rfl, fun u ↦ ih u⟩

open LeanVM.Protocol.Compile.Rom (implH implF)
open V5zCore.PlainZkTable (implR)

theorem invCost_absorbWith (n : ℕ) : ∀ (s : KeccakState) (d : List UInt8),
    QueryCostAtMost (absorbWith queryPermutation n s d) invCost 0 := by
  induction n with
  | zero =>
    intro s d
    simp only [absorbWith]
    unfold absorbBlockWith queryPermutation
    exact isWeightBound_query invCost _
  | succ n ih =>
    intro s d
    simp only [absorbWith]
    refine (QueryCostAtMost.bind (a := 0) (b := 0)
      (?_ : QueryCostAtMost (absorbBlockWith queryPermutation s (List.take rate d)) invCost 0)
      fun s' ↦ ih s' (List.drop rate d)).mono le_rfl
    unfold absorbBlockWith queryPermutation
    exact isWeightBound_query invCost _

theorem invCost_implR (t : LeanVM.KeccakCalls.Domain) : QueryCostAtMost (implR t) invCost 0 := by
  rcases t with x | s
  · simp only [implR, KeccakHash.keccak256With]
    exact ((invCost_absorbWith _ _ _).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono le_rfl
  · exact isWeightBound_query invCost _

/-- **Mumbai's prover makes no inverse call.** -/
theorem fwdOnly_proveClaimWith (tree : Tree) (t : Array K) (c : Commitment) (cl : Claim) :
    QueryCostAtMost (proveClaimWith queryPermutation nonceFuel tree t c cl) invCost 0 := by
  rw [E2ECompleteness.Pcs.proveClaimWith_eqH, show keccak256With queryPermutation = implH implR from rfl,
    show queryPermutation = implF implR from rfl, ← E2ECompleteness.Pcs.simulateQ_proveClaimWithH]
  exact isWeightBound_simulateQ implR (fun _ ↦ 0) invCost invCost_implR (qcr_zero_weight _)

/-! ### What the log records, run in the simulator's model -/

section GenericFwd

variable {S : Type} [DecidableEq S] [Fintype S] [SampleableType S]

/-- **`π`'s forward step**, at any state type (so that the proof never meets `KeccakState`). -/
theorem permWith_fwd_facts (V E : PermutationEdges S) (x : S) :
    ∀ z ∈ support ((MerkleHide.permWith V (.forward x)).run E),
      forwardLookup (z.2 ++ V) x = some z.1 ∧
      (∀ e : S × S, forwardLookup (E ++ V) e.1 = some e.2 → forwardLookup (z.2 ++ V) e.1 = some e.2) ∧
      ∀ e ∈ z.2, e ∈ E ∨ e.1 = x := by
  intro z hz
  rcases hfl : forwardLookup (E ++ V) x with _ | y
  · simp only [MerkleHide.permWith, StateT.run_mk, hfl, support_map, Set.mem_image] at hz
    obtain ⟨y, -, rfl⟩ := hz
    refine ⟨?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
    · simp [forwardLookup]
    · have hne : x ≠ e.1 := by
        rintro rfl
        rw [hfl] at he
        cases he
      simp only [List.cons_append, forwardLookup, hne, ↓reduceIte]
      exact he
    · rcases List.mem_cons.1 he with rfl | he
      · exact Or.inr rfl
      · exact Or.inl he
  · simp only [MerkleHide.permWith, StateT.run_mk, hfl, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hfl, fun e he ↦ he, fun e he ↦ Or.inl he⟩

end GenericFwd

/-- **A forward call in the simulator's model**: the programmed edges kept, the answer the new state's lookup, the
state's answers kept, and a new edge only at the input. -/
theorem progOracle_fwd (x : KeccakState) (s : SimState) :
    ∀ z ∈ support ((progOracle (.inr (.forward x))).run s), z.2.2 = s.2 ∧
      forwardLookup (z.2.1 ++ z.2.2) x = some z.1 ∧
      (∀ e : KeccakState × KeccakState, forwardLookup (s.1 ++ s.2) e.1 = some e.2 →
        forwardLookup (z.2.1 ++ z.2.2) e.1 = some e.2) ∧
      ∀ e ∈ z.2.1, e ∈ s.1 ∨ e.1 = x := by
  intro z hz
  simp only [progOracle, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact ⟨rfl, permWith_fwd_facts s.2 s.1 x p hp⟩

/-- **The log's facts**: run in the simulator's model from `s` with the log `l` (every logged edge the state's
forward answer), a computation making no inverse call ends with the programmed edges unchanged, every logged edge
the final state's forward answer, every edge of the final state one of `s`'s or with a logged input, and the
starting log a suffix of the final one. -/
theorem logRun_facts {α : Type} (X : OracleComp RandomPermutationOracles α) (hF : QueryCostAtMost X invCost 0) :
    ∀ (l : PE) (s : SimState), (∀ e ∈ l, forwardLookup (s.1 ++ s.2) e.1 = some e.2) →
      ∀ z ∈ support ((liftSim ((simulateQ logImpl X).run l)).run s), z.2.2 = s.2 ∧
        (∀ e ∈ z.1.2, forwardLookup (z.2.1 ++ z.2.2) e.1 = some e.2) ∧
        (∀ e ∈ z.2.1, e ∈ s.1 ∨ e.1 ∈ z.1.2.map Prod.fst) ∧ l <:+ z.1.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro l s hl z hz
    simp only [simulateQ_pure, StateT.run_pure, liftSim, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, hl, fun e he ↦ Or.inl he, List.suffix_refl _⟩
  | query_bind t k ih =>
    intro l s hl z hz
    rw [isWeightBound_query_bind_iff] at hF
    rw [run_qb_log] at hz
    rcases t with n | (x | y)
    · simp only [logImpl, StateT.run_mk, bind_map_left, liftSim, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      simp only [progOracle, StateT.run_mk, support_map, Set.mem_image] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact ih u (by simpa [invCost] using hF.2 u) l s hl z hz
    · simp only [logImpl, StateT.run_mk, bind_map_left, liftSim, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      obtain ⟨h1, h2, h3, h4⟩ := progOracle_fwd x s w hw
      have hl' : ∀ e ∈ (x, w.1) :: l, forwardLookup (w.2.1 ++ w.2.2) e.1 = some e.2 := by
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact h2
        · exact h3 e (hl e he)
      obtain ⟨g1, g2, g3, g4⟩ := ih w.1 (by simpa [invCost] using hF.2 w.1) ((x, w.1) :: l) w.2 hl' z hz
      refine ⟨g1.trans h1, g2, fun e he ↦ ?_, (List.suffix_cons _ _).trans g4⟩
      rcases g3 e he with he | he
      · rcases h4 e he with he | he
        · exact Or.inl he
        · refine Or.inr ?_
          rw [he]
          exact List.mem_map.2 ⟨(x, w.1), g4.subset List.mem_cons_self, rfl⟩
      · exact Or.inr he
    · exact absurd hF.1 (by simp [invCost])

end

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.logRun_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.logRun_facts

/-- info: 'V5z.StepWT.GlueW.fwdOnly_proveClaimWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.fwdOnly_proveClaimWith
