-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O), after `formal/EndToEnd/ZK/PcsBadPhase.lean`.
import Zk5FS.Ideal

/-!
# The cost of v5z's challenge phase

**`phase_bound5`**: at the membership circuit's size (`m = 24`), the phase's `59` tracked queries cost at most
`59 · δq L ≤ 60 · δq L`, `L = 5 · 2^19 + 90` (`phaseL`) the edges any of them can see (the index's commitment's `5 · 2^19 + 24`,
the chain's seed's one, the phase's own `60`): each input is injective in a value drawn just before it (a root, a
revealed scalar drawn last, the previous answer).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient.EndToEnd PcsQuotient5
open scoped ENNReal

namespace Zk5FS

open FProg

variable {A : Type}

theorem protocolName5_length : protocolName5.length = 14 := by
  have h : "membership-v5c".toUTF8.size = 14 := by
    simp only [String.toUTF8, String.size_toByteArray]
    decide
  simp only [protocolName5, ByteArray.toList]
  rw [loop_length _ _ 0 [] rfl, h]
  rfl

theorem label5_length (index : Commitment) (stmt : Statement) : (label5 index stmt).length = 134 := by
  unfold label5
  simp only [List.length_append, Vector.length_toList, elementBytes, beBytes, List.length_reverse,
    LeanVM.Rpm.wordBytes_len, digestBytes_len]
  rw [protocolName5_length]

theorem absorbValues_eq (d : Digest) (vX vC vS : E) (nx : E × E) :
    absorbValues ⟨d, []⟩ (vals5 vX vC vS) nx = ⟨d, [vX, vC, vS, nx.1, nx.2]⟩ := by
  simp [absorbValues, vals5, Chain.absorb, List.ofFn_succ]

/-- `t`'s first block is injective in `X`, the value drawn last (after `C, S`). -/
theorem inj_c0 (d : Digest) (vC vS : E) (nx : E × E) : Function.Injective fun vX ↦
    blockIn zeroSt (List.take rate (chainMsg (absorbValues ⟨d, []⟩ (vals5 vX vC vS) nx))) := by
  intro x x' h
  apply inj_mid d [] [vC, vS, nx.1, nx.2] (by norm_num) (by norm_num)
  simpa [absorbValues_eq] using h

theorem FProg.bind_ret' {α : Type} : ∀ P : FProg A α, P.bind FProg.ret = P
  | .ret _ => rfl
  | .step m k => by simp only [FProg.bind, FProg.bind_ret' (k _)]
  | .q x k => by simp only [FProg.bind, FProg.bind_ret' (k _)]
  | .r k => by simp only [FProg.bind, FProg.bind_ret' (k _)]

/-- **The phase's cost, then a continuation's**, at `m = 24`, from no edge: `59 · δq L` and the continuation's cost
`B` at any state of at most `L` edges (the phase leaves at most `5 · 2^19 + 85`). -/
theorem phase_bound5_bind' {β : Type} (c : HalfCircuit) (hc : c.cellVars = 24) (stmt : Statement) (s : Edges × A)
    (hs : s.1.length = 0) (k : Challenges5 × PhaseOut5 → FProg A β) (B : ℝ≥0∞)
    (hk : ∀ o (s' : Edges × A), s'.1.length ≤ phaseL → badB (k o) s' ≤ B) :
    badB ((phaseF5 (A := A) c stmt).bind k) s ≤ 59 * δq phaseL + B := by
  simp only [phaseF5, hc, squeezeF_bind, FProg.bind, FProg.bind_assoc]
  simp (disch := simp [chainMsg_length, Chain.absorbCommitment, Chain.absorb, absorbValues_pending, rate]) only
    [keccakF_bind_one, keccakF_bind_two]
  refine badB_step_le _ _ _ _ fun p1 hp1 ↦ ?_
  have h1 := addsS_setup _ s p1 hp1
  rw [hs] at h1
  refine (badB_oodBlock phaseL (24 + 2) (by norm_num) _ p1.2 (by unfold phaseL; omega) (33 * δq phaseL + B)
    fun rW zW s2 hs2 ↦ ?_).trans (le_of_eq (by push_cast; ring))
  refine badB_step_le _ _ _ _ fun p3 hp3 ↦ ?_
  have h3 := addsS_keccak_le (A := A) (label5 p1.1.2 stmt) 1 (by rw [label5_length]; rfl) s2 p3 hp3
  -- `α`: `W`'s out-of-domain answer drawn last.
  rw [badB_r]
  refine (badB_ent phaseL _ eDist rDraw_indep _
    (fun z ↦ prEvent_inj_le _ _ (inj_alpha p3.1 rW) _ (fun e ↦ (prEvent_eDist e).le) z) _ p3.2
    (by unfold phaseL; omega) (32 * δq phaseL + B) fun oW ↦ ?_).trans (le_of_eq (by ring))
  refine badB_last _ _ p3.2 _ fun yα ↦ ?_
  -- `T`'s out-of-domain point.
  refine (badB_oodBlock phaseL (24 + 4) (by norm_num) _ _ (by simp; unfold phaseL; omega) (4 * δq phaseL + B)
    fun rT zT s5 hs5 ↦ ?_).trans (le_of_eq (by push_cast; ring))
  -- `s`: `T`'s out-of-domain answer drawn last.
  rw [badB_r]
  refine (badB_ent phaseL _ eDist rDraw_indep _
    (fun z ↦ prEvent_inj_le _ _ (inj_alpha _ rT) _ (fun e ↦ (prEvent_eDist e).le) z) _ s5
    (by simp at hs5 ⊢; unfold phaseL; omega) (3 * δq phaseL + B) fun oT ↦ ?_).trans (le_of_eq (by ring))
  refine badB_last _ _ s5 _ fun ys ↦ ?_
  -- `C, S` drawn.
  rw [badB_r]
  refine badB_step_le _ _ _ _ fun p10 hp10 ↦ ?_
  have h10 := addsS_indep rDraw_indep _ p10 hp10
  rw [badB_r]
  refine badB_step_le _ _ _ _ fun p11 hp11 ↦ ?_
  have h11 := addsS_indep rDraw_indep _ p11 hp11
  -- `t`: `X` drawn last, then its two blocks.
  rw [badB_r]
  refine (badB_ent phaseL _ eDist rDraw_indep _ (prEvent_eDist_inj _ (inj_c0 _ _ _ _)) _ p11.2
    (by simp at hs5 h10 h11 ⊢; unfold phaseL; omega) (2 * δq phaseL + B) fun vX ↦ ?_).trans
    (le_of_eq (by ring))
  refine (badB_chain phaseL _ _ (prEvent_state_inj _) _ p11.2
    (by simp at hs5 h10 h11 ⊢; unfold phaseL; omega) (1 * δq phaseL + B) fun y0 ↦ ?_).trans
    (le_of_eq (by ring))
  -- `r`, after the previous answer.
  refine (badB_chain phaseL _ (fun y ↦ blockIn zeroSt (padBlock (chainMsg ⟨digestOf y, []⟩)))
    (fun z ↦ prEvent_uState_digest _ inj_digest z) _ (_ :: p11.2.1, p11.2.2)
    (by simp at hs5 h10 h11 ⊢; unfold phaseL; omega) B fun y1 ↦ ?_).trans (le_of_eq (by ring))
  refine badB_last _ _ (_ :: _ :: p11.2.1, p11.2.2) _ fun y2 ↦ ?_
  exact hk _ _ (by simp at hs5 h10 h11 ⊢; unfold phaseL; omega)

/-- **The phase's cost, then a continuation's**, `60 · δq L` (the weaker form the callers use). -/
theorem phase_bound5_bind {β : Type} (c : HalfCircuit) (hc : c.cellVars = 24) (stmt : Statement) (s : Edges × A)
    (hs : s.1.length = 0) (k : Challenges5 × PhaseOut5 → FProg A β) (B : ℝ≥0∞)
    (hk : ∀ o (s' : Edges × A), s'.1.length ≤ phaseL → badB (k o) s' ≤ B) :
    badB ((phaseF5 (A := A) c stmt).bind k) s ≤ 60 * δq phaseL + B :=
  (phase_bound5_bind' c hc stmt s hs k B hk).trans (by gcongr; norm_num)

/-- **The phase's cost** at `m = 24`, from no edge. -/
theorem phase_bound5 (c : HalfCircuit) (hc : c.cellVars = 24) (stmt : Statement) (s : Edges × A)
    (hs : s.1.length = 0) : badB (phaseF5 (A := A) c stmt) s ≤ 60 * δq phaseL := by
  have := phase_bound5_bind c hc stmt s hs FProg.ret 0 fun o s' _ ↦ by rw [badB]
  rwa [FProg.bind_ret', add_zero] at this

end Zk5FS
