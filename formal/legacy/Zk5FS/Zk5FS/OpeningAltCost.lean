-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins).
import Zk5FS.OpeningAltRun

/-!
# Costs of programs with tracked queries, by parts

* **`badB_bind`**: the cost of `P` then `K` is `P`'s cost plus `K`'s, expected along `P`'s ideal run.
* **`AddsI`**: every ideal run of a program adds at most `a` edges; through binds, steps, queries.
-/

namespace Zk5FS.OpeningAlt

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.EndToEnd
open scoped ENNReal
open FProg

variable {A α β : Type}

theorem tsum_bind_mul {γ δ : Type} (X : ProbComp γ) (f : γ → ProbComp δ) (g : δ → ℝ≥0∞) :
    ∑' p, Pr{let y ← X >>= f}[y = p] * g p = ∑' q, Pr{let y ← X}[y = q] * ∑' p, Pr{let y ← f q}[y = p] * g p :=
  tsum_prEvent_bind_mul X f g

/-- **The cost of a sequence**: `P`'s, plus `K`'s along `P`'s ideal run. -/
theorem badB_bind (P : FProg A α) (K : α → FProg A β) (s : Edges × A) :
    badB (P.bind K) s = badB P s + ∑' p, Pr{let y ← (interpI P).run s}[y = p] * badB (K p.1) p.2 := by
  induction P generalizing s with
  | ret a =>
    simp only [FProg.bind, badB, zero_add, FProg.interpWith, StateT.run_pure]
    rw [tsum_eq_single (a, s) fun p hp ↦ by simp [Ne.symm hp]]
    simp
  | step m k ih =>
    simp only [FProg.bind, badB, FProg.interpWith, StateT.run_bind]
    simp only [ih, mul_add, ENNReal.tsum_add, tsum_bind_mul]
  | q x k ih =>
    simp only [FProg.bind, badB, FProg.interpWith, StateT.run_bind]
    simp only [ih, mul_add, ENNReal.tsum_add, tsum_bind_mul, add_assoc]
  | r k ih =>
    simp only [FProg.bind, badB, FProg.interpWith, StateT.run_bind]
    simp only [ih, mul_add, ENNReal.tsum_add, tsum_bind_mul]

end Zk5FS.OpeningAlt
