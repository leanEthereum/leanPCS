-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `hflag`, the honest prover's facts on a feed).
import PlainZkTable.FlagShape

/-!
# The honest prover's facts on the feed

Fix a table `t₀`, a function `F` and the run's answers `ys`, `F` answering the stream along the run of `t₀`
(`Consistent`). The feed `W` of `F`'s answers to the calls of `t₀`'s run over `F` extends `ys` (`ys_prefix`), and
`t₀`'s run on it is its run over `F` (`run_W`): the coins of the feed's path are `idCoins` (`coins_W`).
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open PcsQuotient E2ECompleteness.Pcs WhirView
open LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

noncomputable section

/-! ## Tables' values -/

/-- **`tableEval` is `Table.eval`.** -/
theorem tableEval_ofFn {n : ℕ} (t : Table n) (x : Fin n → E) : tableEval t.toArray (List.ofFn x) = t.eval x := by
  rw [PcsQuotient.tableEval, LeanVM.Prover.mleK_eq, Table.toArray, Array.toList_ofFn,
    LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum n _ _ (by simp) (by simp), Table.eval,
    Finset.sum_range (fun i ↦ ((List.ofFn t).map ofK).getD i 0 *
      eqEval (LeanVM.Protocol.EndToEnd.boolPoint n i) (List.ofFn x))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, LeanVM.Protocol.Whir.Complete.eqEval_comm]
  simp [List.getD_eq_getElem?_getD]

theorem tableEval_eq_eval {n : ℕ} (t : Table n) (z : List E) (hz : z.length = n) :
    tableEval t.toArray z = t.eval fun i ↦ z.getD i 0 := by
  have e : z = List.ofFn fun i : Fin n ↦ z.getD i 0 := by
    refine List.ext_getElem (by simp [hz]) fun i h₁ h₂ ↦ ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]
  conv_lhs => rw [e]
  exact tableEval_ofFn t _

/-! ## Heads through maps -/

section Map

variable {α β : Type} (F : KeccakState → KeccakState)

theorem callsF_query (x : KeccakState) (κ : KeccakState → OracleComp (KeccakState →ₒ KeccakState) α) :
    callsF F ((liftM ((KeccakState →ₒ KeccakState).query x) : OracleComp (KeccakState →ₒ KeccakState) KeccakState)
      >>= κ) = x :: callsF F (κ (F x)) := by
  have e : (simulateQ (logImpl F) ((liftM ((KeccakState →ₒ KeccakState).query x) :
      OracleComp (KeccakState →ₒ KeccakState) KeccakState) >>= κ)).run [] =
      (simulateQ (logImpl F) (κ (F x))).run [x] := by
    rw [simulateQ_bind, simulateQ_spec_query]
    rfl
  unfold callsF
  rw [e, run_logImpl]
  rfl

/-- **The answers a run is given, answered by `F` along it, are `F`'s answers to its calls.** -/
theorem calls_prefix (c : OracleComp (KeccakState →ₒ KeccakState) α) :
    ∀ ys : List KeccakState,
      (∀ j (hj : j < ys.length), ∃ x, head (advance c (ys.take j)) = .inl x ∧ F x = ys[j]) →
      ys.length ≤ (callsF F c).length ∧ ys = ((callsF F c).map F).take ys.length := by
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro ys h
    rcases ys with _ | ⟨y, ys⟩
    · simp
    · obtain ⟨x, hx, -⟩ := h 0 (by simp)
      simp [advance_pure, head_pure] at hx
  | query_bind x κ ih =>
    intro ys h
    rcases ys with _ | ⟨y, ys⟩
    · simp
    · obtain ⟨x', hx', hF⟩ := h 0 (by simp)
      have hxx : x' = x := by
        have : head (liftM ((KeccakState →ₒ KeccakState).query x) >>= κ) = Sum.inl x := rfl
        simp only [List.take_zero] at hx'
        exact (Sum.inl.inj (hx'.symm.trans this))
      subst hxx
      simp only [List.getElem_cons_zero] at hF
      subst hF
      have h' : ∀ j (hj : j < ys.length), ∃ x, head (advance (κ (F x')) (ys.take j)) = .inl x ∧ F x = ys[j] := by
        intro j hj
        obtain ⟨u, hu, hFu⟩ := h (j + 1) (by simp; omega)
        refine ⟨u, ?_, by simpa using hFu⟩
        rw [List.take_succ_cons, advance_cons, feed_query_bind] at hu
        exact hu
      obtain ⟨h1, h2⟩ := ih (F x') ys h'
      rw [callsF_query]
      refine ⟨by simp; omega, ?_⟩
      simp only [List.map_cons, List.length_cons, List.take_succ_cons]
      rw [← h2]

end Map

variable (L : Layout)

/-! ## The prover over a function -/

/-- The honest prover with its path over a function, its points and path. -/
theorem postA_id (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t : Table L.n)
    (dg : Fin (nLeaves L) → Digest) :
    (postA (m := Id) (KeccakHash.keccak256With (m := Id) F) F L p t (Array.ofFn dg)).2 =
      (oodPoint F L.n ⟨(hybTree F L.n t (Array.ofFn dg)).root, 0⟩,
        oodPoint F (List.ofFn (L.point p)).length ⟨(hybTree F L.n t (Array.ofFn dg)).root, 0⟩,
        openTrace F nonceFuel (hybTree F L.n t (Array.ofFn dg)) t.toArray
          ⟨(hybTree F L.n t (Array.ofFn dg)).root,
            tableEval t.toArray (oodPoint F L.n ⟨(hybTree F L.n t (Array.ofFn dg)).root, 0⟩)⟩
          ⟨List.ofFn (L.point p), tableEval t.toArray (List.ofFn (L.point p))⟩) := by
  have ht : hybTree F L.n t (Array.ofFn dg) = ⟨L.n - laneFold + logInvRate, stackWordFast L.n logInvRate t.toArray,
      (levelsWithHash (m := Id) (KeccakHash.keccak256With F) (L.n - laneFold + logInvRate) (Array.ofFn dg)).toArray⟩ := by
    unfold hybTree treeOfLeaves
    rw [LeanVM.Prover.levelsM_eq_withHash]
    rfl
  unfold openTrace
  rw [ht, ← snd_runFromTH_id]
  rfl

/-! ## The feed of `F`'s answers -/

/-- **The feed of `F`'s answers** to the calls of the run of `t₀` over `F`. -/
def Wf (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t₀ : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    List KeccakState :=
  (callsF F (postA' L p t₀ dg)).map F

/-- The run of the prover with its path on a feed. -/
def runA (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) :
    (OpenOut × List E × List E × List TEv) × FS :=
  (postA Hf fpop L p t (Array.ofFn dg)).run (W, [])

/-- **On the feed of `F`'s answers, `t₀`'s run is its run over `F`.** -/
theorem run_W (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t₀ : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    runA L p t₀ dg (Wf L p F t₀ dg) = (valF F (postA' L p t₀ dg), ([], callsF F (postA' L p t₀ dg))) := by
  unfold runA Wf
  rw [← postA'_feed]
  have h := feed_bridge F (postA' L p t₀ dg) [] []
  simp only [List.append_nil, List.nil_append] at h
  exact h

/-- **The heads on a feed** are its run's calls, then its output. -/
theorem hd_run (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (W : List KeccakState) (k : ℕ)
    (hk : k ≤ W.length) :
    hd L p t dg (W.take k) =
      if h : k < (runA L p t dg W).2.2.length then .inl ((runA L p t dg W).2.2[k]) else .inr (runA L p t dg W).1.1 := by
  unfold hd
  rw [head_advance_run _ W [] k hk, post_eq_map, simulateQ_map, StateT.run_map, postA'_feed]
  simp only [List.length_nil, Nat.zero_add]
  rfl

/-- **`F`'s answers extend the run's**: the feed of `F`'s answers begins with `ys`. -/
theorem ys_prefix (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t₀ : Table L.n)
    (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) (hC : Consistent L p F t₀ dg ys) :
    ys.length ≤ (Wf L p F t₀ dg).length ∧ ys = (Wf L p F t₀ dg).take ys.length := by
  have h := calls_prefix F (post L p t₀ dg) ys hC
  rw [post_eq_map, callsF_map] at h
  unfold Wf
  simpa using h

/-- **The coins over `F` are the feed's path's.** -/
theorem coins_W (nq : ℕ) (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t₀ : Table L.n)
    (dg : Fin (nLeaves L) → Digest) :
    idCoins L nq p F t₀ dg = pathCoins L.n nq (runA L p t₀ dg (Wf L p F t₀ dg)).1.2.1
      (runA L p t₀ dg (Wf L p F t₀ dg)).1.2.2.2 := by
  rw [run_W, idCoins_eq]

/-! ## Tables with one view make one run -/

/-- A traced run's relation from agreeing along the path. -/
theorem runFromTH_corrF {γ α β : Type} (strict : Bool) (P : Prog γ) (S₁ : Option (Script α))
    (S₂ : Option (Script β)) (sp : Sponge) (cs₁ cs₂ : List Tree) (st : FS)
    (h : CorrF nonceFuel strict P S₁ S₂ sp cs₁ cs₂ st) :
    ((runFromTH Hf fpop nonceFuel P S₁ sp cs₁).run st).2 = ((runFromTH Hf fpop nonceFuel P S₂ sp cs₂).run st).2 ∧
    ((runFromTH Hf fpop nonceFuel P S₁ sp cs₁).run st).1.1.isNone =
      ((runFromTH Hf fpop nonceFuel P S₂ sp cs₂).run st).1.1.isNone ∧
    (strict = true → (runFromTH Hf fpop nonceFuel P S₁ sp cs₁).run st = (runFromTH Hf fpop nonceFuel P S₂ sp cs₂).run st) ∧
    ((runFromTH Hf fpop nonceFuel P S₁ sp cs₁).run st).1.2 = ((runFromTH Hf fpop nonceFuel P S₂ sp cs₂).run st).1.2 := by
  rw [runFromTH_run_feed, runFromTH_run_feed]
  obtain ⟨h1, h2, h3, h4⟩ := runFrom_corrF nonceFuel strict P S₁ S₂ sp cs₁ cs₂ st h
  exact ⟨h1, h2, fun hs ↦ by rw [h3 hs, h4], h4⟩

/-- Two trees of one height and levels open alike where their words agree. -/
theorem opening_word (ht : ℕ) (w₁ w₂ : Word) (lv : Array (Array Digest)) (q : ℕ) (h : w₁ (q % 2 ^ ht) = w₂ (q % 2 ^ ht)) :
    (⟨ht, w₁, lv⟩ : Tree).opening q = (⟨ht, w₂, lv⟩ : Tree).opening q := by
  simp only [Tree.opening, h]

end

end V5zCore.PlainZkTable
