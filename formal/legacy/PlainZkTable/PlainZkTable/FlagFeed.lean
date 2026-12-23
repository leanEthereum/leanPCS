-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `hflag`, the prover's heads as a run on a feed). The simulation lemmas
-- are leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `simulateQ_levelsM`, `Common.simulateQ_keccak256With`)
-- and this repository's (`E2ECompleteness.Pcs`: `simulateQ_oodPointWithH`, `simulateQ_proveClaimWithH`).
import PlainZkTable.FlagDefs
import WhirView.PrefixRun

/-!
# The prover's heads are a run on a feed

`hd L p t dg ys`, the prover's next call or output when its calls so far were answered `ys`, is read off one run of
the prover in the feed monad (`WhirView.FM`: `π` answered by the feed, the calls logged): run on any feed `W`
extending `ys`, the head after `k` answers is the `k`-th call of the log, or the output if there are no more
(`head_advance_run`). The prover over the feed is mumbai's code with `π` the feed (`post_feed`).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open PcsQuotient E2ECompleteness.Pcs WhirView
open LeanVM.Prover (Tree levelsWithHash stackWordFast)
open LeanVM.Protocol.Compile.Rom (implH implF)

noncomputable section

/-- `π` answered by the feed, as an implementation. -/
def fimpl : QueryImpl (KeccakState →ₒ KeccakState) FM := fun x ↦ fpop x

section Feed

variable {α : Type}

theorem advance_pure (a : α) : ∀ l : List KeccakState,
    advance (pure a : OracleComp (KeccakState →ₒ KeccakState) α) l = pure a
  | [] => rfl
  | y :: l => by
    show advance (feed (pure a) y) l = pure a
    exact advance_pure a l

theorem advance_cons (c : OracleComp (KeccakState →ₒ KeccakState) α) (y : KeccakState) (l : List KeccakState) :
    advance c (y :: l) = advance (feed c y) l := rfl

theorem run_query_bind_fimpl (x : KeccakState) (κ : KeccakState → OracleComp (KeccakState →ₒ KeccakState) α)
    (s : FS) :
    (simulateQ fimpl ((liftM ((KeccakState →ₒ KeccakState).query x) :
        OracleComp (KeccakState →ₒ KeccakState) KeccakState) >>= κ)).run s =
      (simulateQ fimpl (κ (s.1.headD default))).run (s.1.tail, s.2 ++ [x]) := by
  rw [simulateQ_bind, simulateQ_spec_query]
  rfl

/-- A run's log extends its start. -/
theorem log_extends (c : OracleComp (KeccakState →ₒ KeccakState) α) :
    ∀ s : FS, ∃ L, ((simulateQ fimpl c).run s).2.2 = s.2 ++ L := by
  induction c using OracleComp.inductionOn with
  | pure a => intro s; exact ⟨[], by rw [List.append_nil]; rfl⟩
  | query_bind x κ ih =>
    intro s
    rw [run_query_bind_fimpl]
    obtain ⟨L, hL⟩ := ih _ (s.1.tail, s.2 ++ [x])
    exact ⟨x :: L, by rw [hL]; simp⟩

/-- **The head after `k` answers is read off the run on a feed** extending them: the `k`-th call after the start's
log, or the output. -/
theorem head_advance_run (c : OracleComp (KeccakState →ₒ KeccakState) α) :
    ∀ (W log : List KeccakState) (k : ℕ), k ≤ W.length →
      head (advance c (W.take k)) =
        if h : log.length + k < ((simulateQ fimpl c).run (W, log)).2.2.length then
          .inl (((simulateQ fimpl c).run (W, log)).2.2[log.length + k])
        else .inr ((simulateQ fimpl c).run (W, log)).1 := by
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro W log k _
    rw [advance_pure]
    show Sum.inr a = if h : log.length + k < log.length then Sum.inl (log[log.length + k]'h) else Sum.inr a
    split
    · omega
    · rfl
  | query_bind x κ ih =>
    intro W log k hk
    rw [run_query_bind_fimpl]
    rcases k with _ | k
    · obtain ⟨L, hL⟩ := log_extends (κ (W.headD default)) (W.tail, log ++ [x])
      simp only [List.take_zero, hL]
      split
      · show Sum.inl x = _
        simp
      · rename_i h
        exact absurd (by simp) h
    · rcases W with _ | ⟨w, W⟩
      · simp at hk
      · simp only [List.length_cons] at hk
        rw [List.take_succ_cons, advance_cons, feed_query_bind]
        have := ih w W (log ++ [x]) k (by omega)
        simp only [List.headD_cons, List.tail_cons] at this ⊢
        rw [this]
        simp only [List.length_append, List.length_singleton]
        have e : log.length + 1 + k = log.length + (k + 1) := by omega
        simp only [e]
        rfl

end Feed

/-! ## The prover over the feed -/

/-- Keccak-256 and Keccak-f[1600] over the feed. -/
def fimplK : QueryImpl KeccakCalls FM := fun q ↦ simulateQ fimpl (implP q)

theorem simulateQ_fimpl_implP {α : Type} (X : OracleComp KeccakCalls α) :
    simulateQ fimpl (simulateQ implP X) = simulateQ fimplK X := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q κ ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    rfl

theorem implH_fimplK : implH fimplK = KeccakHash.keccak256With fpop := by
  funext x
  show simulateQ fimpl (KeccakHash.keccak256With _ x) = _
  rw [Common.simulateQ_keccak256With]
  congr 1

theorem implF_fimplK : implF fimplK = fpop := rfl

variable (L : Layout)

/-- **The honest prover after the leaf digests, over the feed**: mumbai's code with `π` the feed. -/
def postF (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) : FM OpenOut := do
  let levels ← levelsWithHash (KeccakHash.keccak256With fpop) (L.n - laneFold + logInvRate) (Array.ofFn dg)
  let tree : Tree := ⟨L.n - laneFold + logInvRate, stackWordFast L.n logInvRate t.toArray, levels.toArray⟩
  let z ← oodPointWith fpop L.n tree.root
  let com : Commitment := ⟨tree.root, tableEval t.toArray z⟩
  let point := List.ofFn (L.point p)
  let o ← proveClaimWith fpop nonceFuel tree t.toArray com ⟨point, tableEval t.toArray point⟩
  pure (com, o)

theorem post_feed (p : Fin L.dv → E) (t : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    simulateQ fimpl (post L p t dg) = postF L p t dg := by
  unfold post postF
  rw [simulateQ_fimpl_implP]
  simp only [postH, simulateQ_bind, LeanVM.Protocol.Compile.simulateQ_levelsM, simulateQ_oodPointWithH,
    simulateQ_proveClaimWithH, simulateQ_pure, implH_fimplK, implF_fimplK, proveClaimWith_eqH]
  rfl

end

end V5zCore.PlainZkTable
