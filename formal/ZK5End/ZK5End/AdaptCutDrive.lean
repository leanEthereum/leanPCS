-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StaticSwap`): Lemma 2's coupling along an opening and the frozen oracle's swap, in the
-- simulator's world; after `PlainZkTable`'s `CoupleTrace.sum_run_eq` and `CoupleBad` (WP-H's hybrid, `formal/MerkleHide`).
import ZK5End.AdaptCutStatic

/-!
# Driving a move function in the simulator's world: the coupling and the frozen swap

An opening is a computation over `π` whose **moves** after the answers `h` so far are a function of the table:
`nxt h`, the next call's input (`.inl x`) or the output (`.inr o`) (`PlainZkTable.head (advance c h)` for the honest
prover `c`). **`drv nxt k h`** drives it at most `k` more calls through the simulator's `π` (`simPerm`) and returns
the output (if any) and the final answers.

* **`sum_drv_eq`** (Lemma 2 along the opening, the simulator's world's `sum_run_eq`): two families of move functions,
  on masks `Ω` and `Ω'` weighted by `μ`, `μ'`, and a relation `R H H' h` between sets of masks at the answers `h`,
  kept when both sets are refined by the next move (`hstep`) and when an answer to a common call is appended
  (`hnext`), whose final continuations have equal weighted sums on related sets with a common move (`hfin`), give
  equal weighted sums of the whole runs, from any state.
* **`until_bad`** (the frozen oracle's swap, `CoupleBad`'s `real_le_freeze_add`): the run of `nxt` is within the run
  of the **frozen** moves `frz bad nxt0 nxt` (`nxt` until some prefix of the answers is `bad`, then `nxt0`, a move
  function read off no mask) plus the probability that the run's final answers have a bad prefix (`anyBad`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable {Out : Type}

/-- **Driving a move function** at most `k` calls of the simulator's `π` from the answers `h`: the output (none if
out of calls) and the final answers. -/
def drv (nxt : List KeccakState → KeccakState ⊕ Out) :
    ℕ → List KeccakState → StateT SimState ProbComp (Option Out × List KeccakState)
  | 0, h => pure ((nxt h).getRight?, h)
  | k + 1, h =>
    match nxt h with
    | .inr o => pure (some o, h)
    | .inl x => simPerm x >>= fun y ↦ drv nxt k (h ++ [y])

theorem drv_zero (nxt : List KeccakState → KeccakState ⊕ Out) (h : List KeccakState) :
    drv nxt 0 h = pure ((nxt h).getRight?, h) := rfl

theorem drv_succ_out (nxt : List KeccakState → KeccakState ⊕ Out) (k : ℕ) (h : List KeccakState) (o : Out)
    (hn : nxt h = .inr o) : drv nxt (k + 1) h = pure ((nxt h).getRight?, h) := by
  simp only [drv, hn, Sum.getRight?_inr]

theorem drv_succ_call (nxt : List KeccakState → KeccakState ⊕ Out) (k : ℕ) (h : List KeccakState)
    (x : KeccakState) (hn : nxt h = .inl x) :
    drv nxt (k + 1) h = simPerm x >>= fun y ↦ drv nxt k (h ++ [y]) := by
  simp only [drv, hn]

/-- The weighted run of a step and a continuation. -/
theorem prEvent_run'_bind {α : Type} (m : StateT SimState ProbComp α) (g : α → StateT SimState ProbComp Bool)
    (s : SimState) :
    Pr{let b ← (m >>= g).run' s}[b = true] =
      ∑' p, Pr{let x ← m.run s}[x = p] * Pr{let b ← (g p.1).run' p.2}[b = true] := by
  rw [run'_bind_eq, prEvent_bind_eq_tsum]

/-! ### The coupling along the opening -/

section Couple

variable [DecidableEq Out] {Ω Ω' : Type} (μ : Ω → ℝ≥0∞) (μ' : Ω' → ℝ≥0∞)
  (nxt : Ω → List KeccakState → KeccakState ⊕ Out) (nxt' : Ω' → List KeccakState → KeccakState ⊕ Out)
  (fin : Ω → Option Out × List KeccakState → StateT SimState ProbComp Bool)
  (fin' : Ω' → Option Out × List KeccakState → StateT SimState ProbComp Bool)
  (R : Finset Ω → Finset Ω' → List KeccakState → Prop)

/-- **Lemma 2 along the opening**: related sets of masks give equal weighted runs. -/
theorem sum_drv_eq
    (hstep : ∀ H H' h, R H H' h → ∀ a : KeccakState ⊕ Out,
      R (H.filter fun ω ↦ nxt ω h = a) (H'.filter fun ω ↦ nxt' ω h = a) h)
    (hnext : ∀ H H' h (x y : KeccakState), R H H' h → (∀ ω ∈ H, nxt ω h = .inl x) →
      (∀ ω ∈ H', nxt' ω h = .inl x) → R H H' (h ++ [y]))
    (hfin : ∀ H H' h (a : KeccakState ⊕ Out), R H H' h → (∀ ω ∈ H, nxt ω h = a) → (∀ ω ∈ H', nxt' ω h = a) →
      ∀ s, ∑ ω ∈ H, μ ω * Pr{let b ← (fin ω (a.getRight?, h)).run' s}[b = true] =
        ∑ ω ∈ H', μ' ω * Pr{let b ← (fin' ω (a.getRight?, h)).run' s}[b = true]) :
    ∀ (k : ℕ) (H : Finset Ω) (H' : Finset Ω') (h : List KeccakState) (s : SimState), R H H' h →
      ∑ ω ∈ H, μ ω * Pr{let b ← (drv (nxt ω) k h >>= fin ω).run' s}[b = true] =
        ∑ ω ∈ H', μ' ω * Pr{let b ← (drv (nxt' ω) k h >>= fin' ω).run' s}[b = true] := by
  intro k
  induction k with
  | zero =>
    intro H H' h s hR
    set A := H.image (nxt · h) ∪ H'.image (nxt' · h)
    rw [← Finset.sum_fiberwise_of_maps_to (s := H) (t := A) (g := (nxt · h))
        (fun ω hω ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hω)),
      ← Finset.sum_fiberwise_of_maps_to (s := H') (t := A) (g := (nxt' · h))
        (fun ω hω ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hω))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have e : ∀ {Θ : Type} (n : Θ → List KeccakState → KeccakState ⊕ Out)
        (f : Θ → Option Out × List KeccakState → StateT SimState ProbComp Bool) (ν : Θ → ℝ≥0∞) (G : Finset Θ),
        ∑ ω ∈ G.filter (fun ω ↦ n ω h = a), ν ω * Pr{let b ← (drv (n ω) 0 h >>= f ω).run' s}[b = true] =
          ∑ ω ∈ G.filter (fun ω ↦ n ω h = a), ν ω * Pr{let b ← (f ω (a.getRight?, h)).run' s}[b = true] := by
      intro Θ n f ν G
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      rw [drv_zero, (Finset.mem_filter.1 hω).2, pure_bind]
    rw [e, e]
    exact hfin _ _ h a (hstep H H' h hR a) (fun ω hω ↦ (Finset.mem_filter.1 hω).2)
      (fun ω hω ↦ (Finset.mem_filter.1 hω).2) s
  | succ k ih =>
    intro H H' h s hR
    set A := H.image (nxt · h) ∪ H'.image (nxt' · h)
    rw [← Finset.sum_fiberwise_of_maps_to (s := H) (t := A) (g := (nxt · h))
        (fun ω hω ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hω)),
      ← Finset.sum_fiberwise_of_maps_to (s := H') (t := A) (g := (nxt' · h))
        (fun ω hω ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hω))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hR' := hstep H H' h hR a
    rcases a with x | o
    · -- a call: the step is common, then the induction on the answers
      have e : ∀ {Θ : Type} (n : Θ → List KeccakState → KeccakState ⊕ Out)
          (f : Θ → Option Out × List KeccakState → StateT SimState ProbComp Bool) (ν : Θ → ℝ≥0∞)
          (G : Finset Θ),
          ∑ ω ∈ G.filter (fun ω ↦ n ω h = .inl x), ν ω *
              Pr{let b ← (drv (n ω) (k + 1) h >>= f ω).run' s}[b = true] =
            ∑' p, Pr{let q ← (simPerm x).run s}[q = p] * ∑ ω ∈ G.filter (fun ω ↦ n ω h = .inl x), ν ω *
              Pr{let b ← (drv (n ω) k (h ++ [(show KeccakState from p.1)]) >>= f ω).run' p.2}[b = true] := by
        intro Θ n f ν G
        rw [← V5zCore.PlainZkTable.sum_tsum_swap]
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        rw [drv_succ_call _ k h x (Finset.mem_filter.1 hω).2, bind_assoc, prEvent_run'_bind]
      rw [e, e]
      refine tsum_congr fun p ↦ ?_
      congr 1
      exact ih _ _ (h ++ [(show KeccakState from p.1)]) p.2 (hnext _ _ h x p.1 hR' (fun ω hω ↦ (Finset.mem_filter.1 hω).2)
        (fun ω hω ↦ (Finset.mem_filter.1 hω).2))
    · -- the output
      have e : ∀ {Θ : Type} (n : Θ → List KeccakState → KeccakState ⊕ Out)
          (f : Θ → Option Out × List KeccakState → StateT SimState ProbComp Bool) (ν : Θ → ℝ≥0∞)
          (G : Finset Θ),
          ∑ ω ∈ G.filter (fun ω ↦ n ω h = .inr o), ν ω *
              Pr{let b ← (drv (n ω) (k + 1) h >>= f ω).run' s}[b = true] =
            ∑ ω ∈ G.filter (fun ω ↦ n ω h = .inr o), ν ω *
              Pr{let b ← (f ω ((Sum.inr o : KeccakState ⊕ Out).getRight?, h)).run' s}[b = true] := by
        intro Θ n f ν G
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        rw [drv_succ_out _ k h o (Finset.mem_filter.1 hω).2, (Finset.mem_filter.1 hω).2, pure_bind]
      rw [e, e]
      exact hfin _ _ h _ hR' (fun ω hω ↦ (Finset.mem_filter.1 hω).2) (fun ω hω ↦ (Finset.mem_filter.1 hω).2) s

end Couple

/-! ### The frozen moves -/

section Frozen

variable (bad : List KeccakState → Prop)

/-- **Some prefix of the answers is bad.** -/
def anyBad (h : List KeccakState) : Prop := ∃ j ≤ h.length, bad (h.take j)

theorem anyBad_append {h : List KeccakState} (hb : anyBad bad h) (t : List KeccakState) :
    anyBad bad (h ++ t) := by
  obtain ⟨j, hj, hb⟩ := hb
  exact ⟨j, by simp; omega, by rwa [List.take_append_of_le_length hj]⟩

open Classical in
/-- **The frozen moves**: `nxt` until some prefix of the answers is bad, then `nxt0`. -/
def frz (nxt0 nxt : List KeccakState → KeccakState ⊕ Out) (h : List KeccakState) : KeccakState ⊕ Out :=
  if anyBad bad h then nxt0 h else nxt h

open Classical in
/-- The run's flag: its final answers have a bad prefix. -/
def flagEnd (p : Option Out × List KeccakState) : StateT SimState ProbComp Bool := pure (decide (anyBad bad p.2))

/-- Once a prefix is bad, the flag is raised. -/
theorem drv_flag_one (nxt : List KeccakState → KeccakState ⊕ Out) :
    ∀ (k : ℕ) (h : List KeccakState) (s : SimState), anyBad bad h →
      Pr{let b ← (drv nxt k h >>= flagEnd bad).run' s}[b = true] = 1 := by
  classical
  intro k
  induction k with
  | zero =>
    intro h s hb
    simp [drv_zero, flagEnd, hb]
  | succ k ih =>
    intro h s hb
    rcases hn : nxt h with x | o
    · rw [drv_succ_call nxt k h x hn, bind_assoc, prEvent_run'_bind]
      simp_rw [ih _ _ (anyBad_append bad hb _), mul_one]
      exact tsum_prEvent_eq_one _
    · simp [drv_succ_out nxt k h o hn, flagEnd, hb]

/-- **The frozen swap**: the run of `nxt` is within the run of the frozen moves plus the flag's probability, when
the continuations agree off a bad prefix. -/
theorem until_bad (nxt0 nxt : List KeccakState → KeccakState ⊕ Out)
    (fin finF : Option Out × List KeccakState → StateT SimState ProbComp Bool)
    (hfin : ∀ p, ¬ anyBad bad p.2 → finF p = fin p) :
    ∀ (k : ℕ) (h : List KeccakState) (s : SimState),
      Pr{let b ← (drv nxt k h >>= fin).run' s}[b = true] ≤
        Pr{let b ← (drv (frz bad nxt0 nxt) k h >>= finF).run' s}[b = true] +
          Pr{let b ← (drv nxt k h >>= flagEnd bad).run' s}[b = true] := by
  classical
  intro k
  induction k with
  | zero =>
    intro h s
    by_cases hb : anyBad bad h
    · rw [drv_flag_one bad nxt 0 h s hb]
      exact (prEvent_le_one _).trans le_add_self
    · have hf : frz bad nxt0 nxt h = nxt h := by simp [frz, hb]
      rw [drv_zero, drv_zero, hf, pure_bind, pure_bind, hfin ((nxt h).getRight?, h) hb]
      exact le_self_add
  | succ k ih =>
    intro h s
    by_cases hb : anyBad bad h
    · rw [drv_flag_one bad nxt (k + 1) h s hb]
      exact (prEvent_le_one _).trans le_add_self
    · have hf : frz bad nxt0 nxt h = nxt h := by simp [frz, hb]
      rcases hn : nxt h with x | o
      · rw [drv_succ_call nxt k h x hn, drv_succ_call _ k h x (hf.trans hn), bind_assoc, bind_assoc, bind_assoc,
          prEvent_run'_bind, prEvent_run'_bind, prEvent_run'_bind, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun p ↦ ?_
        rw [← mul_add]
        gcongr
        exact ih _ _
      · rw [drv_succ_out nxt k h o hn, drv_succ_out _ k h o (hf.trans hn), hf, pure_bind, pure_bind, hfin ((nxt h).getRight?, h) hb]
        exact le_self_add

/-- **The frozen swap, the other way**: the frozen run is within the run of `nxt` plus the flag's probability. -/
theorem until_bad_symm (nxt0 nxt : List KeccakState → KeccakState ⊕ Out)
    (fin finF : Option Out × List KeccakState → StateT SimState ProbComp Bool)
    (hfin : ∀ p, ¬ anyBad bad p.2 → finF p = fin p) :
    ∀ (k : ℕ) (h : List KeccakState) (s : SimState),
      Pr{let b ← (drv (frz bad nxt0 nxt) k h >>= finF).run' s}[b = true] ≤
        Pr{let b ← (drv nxt k h >>= fin).run' s}[b = true] +
          Pr{let b ← (drv nxt k h >>= flagEnd bad).run' s}[b = true] := by
  classical
  intro k
  induction k with
  | zero =>
    intro h s
    by_cases hb : anyBad bad h
    · rw [drv_flag_one bad nxt 0 h s hb]
      exact (prEvent_le_one _).trans le_add_self
    · have hf : frz bad nxt0 nxt h = nxt h := by simp [frz, hb]
      rw [drv_zero, drv_zero, hf, pure_bind, pure_bind, hfin ((nxt h).getRight?, h) hb]
      exact le_self_add
  | succ k ih =>
    intro h s
    by_cases hb : anyBad bad h
    · rw [drv_flag_one bad nxt (k + 1) h s hb]
      exact (prEvent_le_one _).trans le_add_self
    · have hf : frz bad nxt0 nxt h = nxt h := by simp [frz, hb]
      rcases hn : nxt h with x | o
      · rw [drv_succ_call nxt k h x hn, drv_succ_call _ k h x (hf.trans hn), bind_assoc, bind_assoc, bind_assoc,
          prEvent_run'_bind, prEvent_run'_bind, prEvent_run'_bind, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun p ↦ ?_
        rw [← mul_add]
        gcongr
        exact ih _ _
      · rw [drv_succ_out nxt k h o hn, drv_succ_out _ k h o (hf.trans hn), hf, pure_bind, pure_bind,
          hfin ((nxt h).getRight?, h) hb]
        exact le_self_add

end Frozen

end

end V5z.StepWT

/-- info: 'V5z.StepWT.sum_drv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.sum_drv_eq

/-- info: 'V5z.StepWT.until_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.until_bad
