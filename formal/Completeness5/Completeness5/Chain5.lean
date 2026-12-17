-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsChain.lean` (today's protocol's four challenges) to v5z's two (`stagedV`);
-- leanerVM (https://github.com/Verified-zkEVM/leanerVM, branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0): the
-- two calls `KeccakCalls` and their random oracles, `|Digest| = 2^256`; VCVio's lazy random oracle.
import Completeness5.Defs
import E2ECompleteness.Regular

/-!
# v5z's two challenges in the random-oracle model

v5z's reduction draws the two challenges that can make the honest prover fail as Keccak-256 answers:
`s₁ = H(s₀ ‖ W)` (`α`) after `W`'s commitment and `s₂ = H(s₁ ‖ T)` (`s`) after `T`'s, both `128`-byte inputs
(`in3`). In the two-call random-oracle model they are uniform when fresh: `s₁`'s input is fresh when nothing hashed
before it has `128` bytes (`Good5`), `s₂`'s when nothing hashed between them has (stage `B`) and `s₁ ≠ s₀` (inputs
of `in3` agree only if their states do, `in3_state`), probability `2^-256`.

**`prEvent_stagedV_le`**: for a computation of the shape `stagedV chal A B C`, `A` and `B` hashing no `128`-byte
input, from a cache with no `128`-byte input, with a regular challenge map (fibres of at most `2^64` digests), the
challenges are degenerate (`BadV Aset S`: `α ∈ Aset`, or `s ∈ S α`, `|S α| ≤ Bnd`) with probability at most
`|Aset| / 2^192 + Bnd / 2^192 + 1 / 2^256`.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open PcsQuotient PcsQuotient.Transcript
open E2ECompleteness (ro Cache HashOK cache_of_hashOK prEvent_fresh prEvent_final_le Regular
  simulateQ_callKeccak256)
open E2ECompleteness.Pcs (in3 length_in3 in3_state avg_ite_add avg_add_const)
open scoped ENNReal

set_option autoImplicit false

namespace PcsQuotient5

attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest
  LeanVM.Protocol.Compile.instFintypeKState

/-- **No input of the chain's length**: `s₁`'s and `s₂`'s inputs (`in3`) have `128` bytes. -/
def Good5 (m : Bytes) : Prop := m.length ≠ 128

/-! ## Counting -/

/-- **A regular map's preimage of a set** has at most `2^64` digests a point. -/
theorem card_filter_chal_mem_le (chal : Digest → E) (hreg : Regular chal) (T : Finset E) :
    (Finset.univ.filter fun d : Digest ↦ chal d ∈ T).card ≤ 2 ^ 64 * T.card := by
  classical
  set P := Finset.univ.filter fun d : Digest ↦ chal d ∈ T
  have himg : P.image chal ⊆ T := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hx).2
  refine (Finset.card_le_mul_card_image P (2 ^ 64) fun e _ ↦ ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card himg))
  refine (Finset.card_le_card fun x hx ↦ ?_).trans (hreg e)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩

/-- The same, as an average over the digests. -/
theorem card_filter_chal_mem_div (chal : Digest → E) (hreg : Regular chal) (T : Finset E) :
    ((Finset.univ.filter fun d : Digest ↦ chal d ∈ T).card : ℝ≥0∞) / 2 ^ 256 ≤ (T.card : ℝ≥0∞) / 2 ^ 192 := by
  have h : ((Finset.univ.filter fun d : Digest ↦ chal d ∈ T).card : ℝ≥0∞) ≤ 2 ^ 64 * (T.card : ℝ≥0∞) := by
    exact_mod_cast card_filter_chal_mem_le chal hreg T
  calc _ ≤ 2 ^ 64 * (T.card : ℝ≥0∞) / (2 ^ 64 * 2 ^ 192) := by
        rw [← pow_add]; exact ENNReal.div_le_div_right h _
    _ = (T.card : ℝ≥0∞) / 2 ^ 192 := ENNReal.mul_div_mul_left _ _ (by simp) (by simp)

/-! ## The shape -/

section Shape

variable {α β : Type}

/-- `stagedV` after `B`. -/
def tailV (chal : Digest → E) (C : α → β → Digest → Digest → OracleComp KeccakCalls Bool) (a : α)
    (s₁ : Digest) : Option (β × CommitmentScalars) → OracleComp KeccakCalls (Bool × (E × Option E))
  | none => return (false, (chal s₁, none))
  | some y => do
    let s₂ ← callKeccak256 (in3 s₁ y.2)
    let v ← C a y.1 s₁ s₂
    return (v, (chal s₁, some (chal s₂)))

theorem stagedV_eq (chal : Digest → E) (A : OracleComp KeccakCalls (α × Digest × CommitmentScalars))
    (B : α → Digest → OracleComp KeccakCalls (Option (β × CommitmentScalars)))
    (C : α → β → Digest → Digest → OracleComp KeccakCalls Bool) :
    stagedV chal A B C = A >>= fun x ↦ callKeccak256 (in3 x.2.1 x.2.2) >>= fun s₁ ↦
      B x.1 s₁ >>= tailV chal C x.1 s₁ := by
  rfl

/-! ## The bound -/

/-- **v5z's two challenges in the random-oracle model.** For a computation of the shape `stagedV` whose stages
`A` and `B` hash no `128`-byte input, run from a cache with no `128`-byte input, with a regular challenge map: `α`
lies in `Aset` or `s` in `S α` (`|S α| ≤ Bnd`) with probability at most `|Aset| / 2^192 + Bnd / 2^192 + 1 / 2^256`
(the last for `s₁ = s₀`). -/
theorem prEvent_stagedV_le (chal : Digest → E) (hreg : Regular chal) (Aset : Finset E) (S : E → Finset E)
    (Bnd : ℕ) (hS : ∀ a, (S a).card ≤ Bnd)
    (A : OracleComp KeccakCalls (α × Digest × CommitmentScalars))
    (B : α → Digest → OracleComp KeccakCalls (Option (β × CommitmentScalars)))
    (C : α → β → Digest → Digest → OracleComp KeccakCalls Bool)
    (hA : HashOK Good5 A) (hB : ∀ a s₁, HashOK Good5 (B a s₁)) (c₀ : Cache)
    (hc₀ : ∀ m, c₀ (.inl m) ≠ none → Good5 m) :
    Pr{let z ← (simulateQ ro (stagedV chal A B C)).run c₀}[BadV Aset S z.1.2] ≤
      (Aset.card : ℝ≥0∞) / 2 ^ 192 + (Bnd : ℝ≥0∞) / 2 ^ 192 + 1 / 2 ^ 256 := by
  classical
  rw [stagedV_eq]
  simp only [simulateQ_bind, simulateQ_callKeccak256, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p hp ↦ ?_
  have hc₁ : ∀ m, p.2 (.inl m) ≠ none → Good5 m := fun m hm ↦
    (cache_of_hashOK hA c₀ hp m hm).elim (hc₀ m) id
  have f₁ : p.2 (.inl (in3 p.1.2.1 p.1.2.2)) = none := by
    by_contra h
    exact hc₁ _ h (length_in3 _ _)
  rw [prEvent_fresh _ _ f₁]
  -- The `α` query: `chal s₁ ∈ Aset` or `s₁ = s₀` charged `1`, otherwise `Bnd / 2^192`.
  set g : Digest → ℝ≥0∞ := fun s₁ ↦ (if s₁ = p.1.2.1 then 1 else 0) +
    ((if chal s₁ ∈ Aset then 1 else 0) + (Bnd : ℝ≥0∞) / 2 ^ 192) with hg
  have htot : (∑ u, g u) / 2 ^ 256 ≤ (Aset.card : ℝ≥0∞) / 2 ^ 192 + (Bnd : ℝ≥0∞) / 2 ^ 192 + 1 / 2 ^ 256 := by
    rw [hg, avg_ite_add, avg_add_const, Finset.sum_boole]
    have h := card_filter_chal_mem_div chal hreg Aset
    calc 1 / 2 ^ 256 + (((Finset.univ.filter fun d : Digest ↦ chal d ∈ Aset).card : ℝ≥0∞) / 2 ^ 256 +
          (Bnd : ℝ≥0∞) / 2 ^ 192)
        ≤ 1 / 2 ^ 256 + ((Aset.card : ℝ≥0∞) / 2 ^ 192 + (Bnd : ℝ≥0∞) / 2 ^ 192) := by gcongr
      _ = _ := by ring
  refine le_trans (ENNReal.div_le_div_right (Finset.sum_le_sum fun s₁ _ ↦ ?_) _) htot
  by_cases hbad : s₁ = p.1.2.1 ∨ chal s₁ ∈ Aset
  · rcases hbad with h | h
    · rw [hg]; simp only [ite_eq_left h]
      exact (prEvent_le_one _).trans le_self_add
    · rw [hg]; simp only [ite_eq_left h]
      exact (prEvent_le_one _).trans (le_add_left (le_add_right le_rfl))
  obtain ⟨hs₀, hα⟩ := not_or.mp hbad
  rw [hg]; simp only [ite_eq_right hs₀, ite_eq_right hα, zero_add]
  set c₂ := p.2.cacheQuery (.inl (in3 p.1.2.1 p.1.2.2)) s₁ with hc₂
  have hc₂' : ∀ m, c₂ (.inl m) ≠ none → Good5 m ∨ m = in3 p.1.2.1 p.1.2.2 := by
    intro m hm
    by_cases hx : m = in3 p.1.2.1 p.1.2.2
    · exact Or.inr hx
    · rw [hc₂, QueryCache.cacheQuery_of_ne _ _ (Sum.inl_injective.ne hx)] at hm
      exact Or.inl (hc₁ m hm)
  -- Stage `B`.
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun y hy ↦ ?_
  have hc₃ : ∀ m, y.2 (.inl m) ≠ none → Good5 m ∨ m = in3 p.1.2.1 p.1.2.2 :=
    fun m hm ↦ (cache_of_hashOK (hB _ _) _ hy m hm).elim (hc₂' m) Or.inl
  rcases y with ⟨_ | b, c₃⟩
  · -- `B` fails: `α ∉ Aset` and no `s`.
    simp only [tailV, simulateQ_pure, StateT.run_pure]
    refine le_of_eq_of_le ?_ zero_le
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rintro (h | ⟨s, hs, -⟩)
    · exact hα h
    · cases hs
  · simp only [tailV, simulateQ_bind, simulateQ_callKeccak256, simulateQ_pure, StateT.run_bind,
      StateT.run_pure]
    have f₃ : c₃ (.inl (in3 s₁ b.2)) = none := by
      by_contra h
      rcases hc₃ _ h with h' | h'
      · exact h' (length_in3 _ _)
      · exact hs₀ (in3_state h')
    rw [prEvent_fresh _ _ f₃]
    -- The `s` query: degenerate only for `chal s₂ ∈ S (chal s₁)`.
    calc (∑ u : Digest, Pr{let z ← ((simulateQ ro (C p.1.1 b.1 s₁ u)).run
            (c₃.cacheQuery (.inl (in3 s₁ b.2)) u) >>= fun v ↦
              pure ((v.1, (chal s₁, some (chal u))), v.2))}[BadV Aset S z.1.2]) / 2 ^ 256
        ≤ (∑ u : Digest, if chal u ∈ S (chal s₁) then 1 else 0) / 2 ^ 256 := by
          refine ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ ?_) _
          refine (prEvent_final_le _ (chal s₁, some (chal u)) (BadV Aset S)).trans ?_
          have e : BadV Aset S (chal s₁, some (chal u)) ↔ chal u ∈ S (chal s₁) := by
            constructor
            · rintro (h | ⟨s, hs, hm⟩)
              · exact absurd h hα
              · cases hs; exact hm
            · exact fun h ↦ Or.inr ⟨_, rfl, h⟩
          by_cases h : chal u ∈ S (chal s₁)
          · simp only [ite_eq_left h, ite_eq_left (e.2 h), le_refl]
          · simp only [ite_eq_right h, ite_eq_right (mt e.1 h), le_refl]
      _ ≤ (Bnd : ℝ≥0∞) / 2 ^ 192 := by
          rw [Finset.sum_boole]
          refine (card_filter_chal_mem_div chal hreg _).trans ?_
          exact ENNReal.div_le_div_right (by exact_mod_cast hS _) _

end Shape

/-- info: 'PcsQuotient5.prEvent_stagedV_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prEvent_stagedV_le

end PcsQuotient5
