-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O), after `formal/EndToEnd/ZK/PcsPhi.lean`.
import Zk5FS.Phase

/-!
# The ideal challenges of v5z's phase are elements of the stream

Run with the stream `es` (`interpS`), every tracked query of `phaseF5` reads its answer's element back as the
challenge or out-of-domain coordinate it computes, so the challenges and the revealed scalars are fixed positions of
the stream (`phaseF5_outputs`: `Φ5 mv es`, `Aof5 mv es`); `phaseF5` has `2 m + 18` tracked queries and draws
(`countQ_phaseF5`; `66` at the membership circuit's `m = 24`): `W`'s point `m + 2`, its answer, `α`, `T`'s point
`m + 4`, its answer, `s`, `C, Y, V, X`, `c₀` (two blocks), `c₂₃`, `r`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient.EndToEnd PcsQuotient5
open scoped ENNReal

namespace Zk5FS

open FProg

variable {A : Type}

theorem absorbValues_pending (ch : Chain) (vals : Fin 4 → E) (nx : E × E) :
    (absorbValues ch vals nx).pending = ch.pending ++ [vals 0, vals 1, vals 2, vals 3, nx.1, nx.2] := by
  simp [absorbValues, Chain.absorb, List.ofFn_succ]

/-- **The phase's tracked queries and draws**: `2 m + 18`. -/
theorem countQ_phaseF5 (c : HalfCircuit) (stmt : Statement) :
    CountQ (phaseF5 (A := A) c stmt) (2 * c.cellVars + 18) := by
  simp only [phaseF5]
  intro ix rW
  refine CountQ.congr (CountQ.bind (b := c.cellVars + 16) (countQ_oodF _ _) fun zW ↦ ?_) (by ring)
  intro d
  refine ⟨c.cellVars + 15, by omega, fun oW ↦ ?_⟩
  refine CountQ.congr (CountQ.bind (b := c.cellVars + 14) ((countQ_squeezeF _).congr (b := 1)
    (by simp [Chain.absorbCommitment, Chain.absorb, rate])) fun pα ↦ ?_) (by ring)
  intro rT
  refine CountQ.congr (CountQ.bind (b := 10) (countQ_oodF _ _) fun zT ↦ ?_) (by ring)
  refine ⟨9, rfl, fun oT ↦ ?_⟩
  refine CountQ.congr (CountQ.bind (b := 8) ((countQ_squeezeF _).congr (b := 1)
    (by simp [Chain.absorbCommitment, Chain.absorb, rate])) fun ps ↦ ?_) rfl
  refine ⟨7, rfl, fun vC ↦ ?_⟩
  refine ⟨6, rfl, fun vY ↦ ?_⟩
  refine ⟨5, rfl, fun vV ↦ ?_⟩
  refine ⟨4, rfl, fun vX ↦ ?_⟩
  refine CountQ.congr (CountQ.bind (b := 2) ((countQ_squeezeF _).congr (b := 2)
    (by simp [absorbValues_pending, rate])) fun p0 ↦ ?_) rfl
  refine CountQ.congr (CountQ.bind (b := 1) ((countQ_squeezeF _).congr (b := 1) (by simp [rate]))
    fun p23 ↦ ?_) rfl
  refine CountQ.congr (CountQ.bind (b := 0) ((countQ_squeezeF _).congr (b := 1) (by simp [rate]))
    fun pr ↦ ?_) rfl
  rfl

/-- **The positions of the challenges in the stream**: `W`'s point, `α` (after `W`'s answer), `T`'s point, `s`
(after `T`'s answer), `c₀` (the last of its two calls, after `C, Y, V, X`), `c₂₃`, `r`. -/
def Φ5 (mv : ℕ) (es : List E) : Challenges5 :=
  ⟨(List.range (mv + 2)).map fun j ↦ es.getD j 0, es.getD (mv + 3) 0,
    (List.range (mv + 4)).map fun j ↦ es.getD (mv + 4 + j) 0, es.getD (2 * mv + 9) 0, es.getD (2 * mv + 15) 0,
    es.getD (2 * mv + 16) 0, es.getD (2 * mv + 17) 0⟩

/-- **The positions of the revealed scalars in the stream**, in the order of `answersOf5`: `W`'s answer, `T`'s,
then `C, Y, V, X`. -/
def Aof5 (mv : ℕ) (es : List E) : List E :=
  [es.getD (mv + 2) 0, es.getD (2 * mv + 8) 0, es.getD (2 * mv + 10) 0, es.getD (2 * mv + 11) 0,
    es.getD (2 * mv + 12) 0, es.getD (2 * mv + 13) 0]

/-- **The ideal challenges and revealed scalars are the stream's elements at `Φ5` and `Aof5`.** -/
theorem phaseF5_outputs (c : HalfCircuit) (stmt : Statement) (es : List E) (s : Edges × A)
    (o : (Challenges5 × PhaseOut5) × (Edges × A)) (ho : o ∈ support ((interpS (phaseF5 c stmt) es).run s)) :
    o.1.1 = Φ5 c.cellVars es ∧ answersOf5 o.1.2 = Aof5 c.cellVars es := by
  simp only [phaseF5] at ho
  obtain ⟨p1, -, ho⟩ := mem_step ho
  obtain ⟨p2, -, ho⟩ := mem_step ho
  obtain ⟨p3, h3, ho⟩ := mem_bind (countQ_oodF _ _) ho
  obtain ⟨p4, -, ho⟩ := mem_step ho
  have ho := mem_r ho
  obtain ⟨p6, h6, ho⟩ := mem_bind (countQ_squeezeF _) ho
  obtain ⟨p9, -, ho⟩ := mem_step ho
  obtain ⟨p10, h10, ho⟩ := mem_bind (countQ_oodF _ _) ho
  have ho := mem_r ho
  obtain ⟨p12, h12, ho⟩ := mem_bind (countQ_squeezeF _) ho
  have ho := mem_r ho
  have ho := mem_r ho
  have ho := mem_r ho
  have ho := mem_r ho
  obtain ⟨p16, h16, ho⟩ := mem_bind (countQ_squeezeF _) ho
  obtain ⟨p17, h17, ho⟩ := mem_bind (countQ_squeezeF _) ho
  obtain ⟨p18, h18, ho⟩ := mem_bind (countQ_squeezeF _) ho
  simp only [interpS, StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
  subst ho
  have e3 := out_oodF _ _ _ _ _ h3
  have e6 := (out_squeezeF _ _ _ _ h6).1
  have e10 := out_oodF _ _ _ _ _ h10
  have e12 := (out_squeezeF _ _ _ _ h12).1
  have e16 := (out_squeezeF _ _ _ _ h16).1
  have e17 := (out_squeezeF _ _ _ _ h17).1
  have e18 := (out_squeezeF _ _ _ _ h18).1
  simp only [Chain.absorbCommitment, Chain.absorb, absorbValues_pending, List.length_append, List.length_nil,
    List.length_cons, rate] at e6 e12 e16 e17 e18
  refine ⟨?_, ?_⟩
  · simp only [e3, e6, e10, e12, e16, e17, e18, Φ5, getD_drop, headD_drop, tail_drop, List.drop_drop, rate]
    simp only [Chain.absorbCommitment, Chain.absorb, List.length_append, List.length_nil, List.length_cons,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    ring_nf
  · simp only [answersOf5, phaseOut5, CommitmentScalars.of, vals5, Aof5, headD_drop, tail_drop, List.drop_drop,
      rate, Chain.absorbCommitment, Chain.absorb, List.length_append, List.length_nil, List.length_cons,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.zero_add]
    simp only [List.cons.injEq, and_true]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp; ring_nf)

end Zk5FS
