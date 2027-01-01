/-
  LeanPcs.Protocol.Verifier.Cost

  The query cost of the verifier's sumcheck rounds and WHIR query sampling, in the calculus of
  `LeanPcs.Protocol.Compile.Cost`.
-/

module

public import LeanPCS.Spec.Verifier.Lib
public import LeanPcs.Common.FieldLaws
public import LeanPcs.Protocol.EndToEnd.Claims
public import LeanPcs.Protocol.Compile.Cost
import LeanPCS.Spec.Verifier.Transcript
public import LeanPcs.Protocol.WithHash
public import LeanPCS.Spec.Verifier.Keccak
import LeanVM.ToMathlib.List
import LeanPCS.Spec.Verifier.Layout

/-!
# The query cost of the verifier's sumchecks and query sampling

Costed in the calculus of `LeanPcs.Protocol.Compile.Cost`, in quarters of a query: a scalar read
costs `1` (the sponge permutes once per four absorptions), a challenge `4` (one permutation).

* `roundCost count`: a round polynomial of `count` coefficients reads `count - 1` of them (at
  least one), then draws a challenge (`costs_sumcheckRoundPoly`); a sumcheck of `k` rounds costs
  `k · roundCost count` and returns `k` challenges (`costs_sumcheck`).
* `queryRounds depth count`: WHIR's query sampling draws one challenge per `192 / depth`
  positions (`queryRounds_step`, `costs_sampleQueriesAux`, `costs_sampleQueries`).
* `glueLevel_alphas`: gluing a level's claims keeps the `α`s; `openCost_mono`: an opening of more
  positions costs more.
-/

open LeanPCS


open Spec.Verifier

namespace LeanPcs.Protocol.Verifier

open Spec.Field LeanPcs.Protocol.Compile Spec.Verifier.Compile
open LeanPcs.Protocol.Compile.Rom
open OracleComp OracleSpec

@[expose] public section

/-! ## Cost functions -/

/-- The cost of one round of a sumcheck whose round polynomial has `count` coefficients: the
polynomial's reads (one fewer than its coefficients, at least one), the challenge. -/
def roundCost (count : ℕ) : ℕ := max count 2 - 1 + 4

/-- The rounds of `sample_queries` for `count` positions of `depth` bits: one challenge yields
`192 / depth` positions. -/
def queryRounds (depth count : ℕ) : ℕ :=
  if 192 / depth = 0 then count else (count + 192 / depth - 1) / (192 / depth)

/-! ## Sumcheck rounds -/

section Phases

variable {height : ℕ}

/-- A round polynomial of `count` coefficients reads `count - 1` of them (at least one). -/
theorem costs_sumcheckRoundPoly (count : ℕ) (claim : E) (eq : Option E) :
    VerifierProgram.Costs height (sumcheckRoundPoly count claim eq) (max count 2 - 1)
      fun _ ↦ True := by
  cases eq with
  | none =>
    refine VerifierProgram.Costs.seq VerifierProgram.Costs.readE (fun _ _ ↦
        VerifierProgram.Costs.seq (VerifierProgram.Costs.readN _) (fun _ _ ↦ trivial) ?_) ?_ <;>
      omega
  | some r =>
    exact VerifierProgram.Costs.seq (VerifierProgram.Costs.readN _) (fun _ _ ↦ trivial) (by omega)

/-- A sumcheck of `k` rounds costs `k · roundCost count`, and returns `k` challenges. -/
theorem costs_sumcheck (count : ℕ) : ∀ (claim : E) (eqs : List (Option E)),
    VerifierProgram.Costs height (sumcheck claim count eqs) (eqs.length * roundCost count)
      fun r ↦ r.1.length = eqs.length
  | _, [] => rfl
  | claim, e :: es => by
    refine VerifierProgram.Costs.seq (costs_sumcheckRoundPoly count claim e) (fun msg _ ↦
      VerifierProgram.Costs.seq VerifierProgram.Costs.sampleE (fun c _ ↦
        VerifierProgram.Costs.seq (costs_sumcheck count _ es) (fun r hr ↦ ?_) ?_) ?_) ?_
    · obtain ⟨point, final⟩ := r
      show (c :: point).length = (e :: es).length
      simpa using hr
    all_goals simp only [List.length_cons, Nat.succ_mul, roundCost]; omega

end Phases

/-! ## WHIR -/

section Whir

variable {height : ℕ}

/-- One challenge of the query sampling loop: the positions it leaves take one round less. -/
theorem queryRounds_step {depth remaining : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 64)
    (hr : remaining ≠ 0) :
    queryRounds depth (remaining - min (192 / depth) remaining) + 1 ≤
      queryRounds depth remaining := by
  have hper : 2 ≤ 192 / depth := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  simp only [queryRounds, show 192 / depth ≠ 0 by omega, ↓reduceIte]
  generalize 192 / depth = d at hper ⊢
  rcases le_total d remaining with h | h
  · rw [min_eq_left h, show remaining - d + d - 1 = remaining - 1 by omega,
      show remaining + d - 1 = (remaining - 1) + d * 1 by omega,
      Nat.add_mul_div_left _ _ (by omega)]
  · rw [min_eq_right h, Nat.sub_self, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- The query sampling loop: one challenge per `192 / depth` positions, and at most `remaining`
positions. -/
theorem costs_sampleQueriesAux (depth : ℕ) (hd1 : 1 ≤ depth) (hd : depth ≤ 64) :
    ∀ (fuel remaining : ℕ),
    VerifierProgram.Costs height (sampleQueriesAux depth fuel remaining) (4 * queryRounds depth
        remaining)
      fun qs ↦ qs.length ≤ remaining
  | 0, _ => Nat.zero_le _
  | fuel + 1, remaining => by
    refine VerifierProgram.Costs.ite (fun _ ↦ Nat.zero_le _) fun hr ↦ VerifierProgram.Costs.seq
        VerifierProgram.Costs.sampleE
      (fun c _ ↦ VerifierProgram.Costs.seq (costs_sampleQueriesAux depth hd1 hd fuel _) (fun qs hqs
          ↦ ?_) ?_)
      ?_
    · show (List.map _ (List.range (min (192 / depth) remaining)) ++ qs).length ≤ remaining
      simp only [List.length_append, List.length_map, List.length_range]
      omega
    · have := queryRounds_step hd1 hd hr
      omega
    · have := queryRounds_step hd1 hd hr
      omega

theorem costs_sampleQueries (depth count : ℕ) (hd : 1 ≤ depth ∧ depth ≤ 64) :
    VerifierProgram.Costs height (sampleQueries depth count) (4 * queryRounds depth count)
      fun qs ↦ qs.length ≤ count :=
  costs_sampleQueriesAux depth hd.1 hd.2 count count

/-- Gluing a level's claims keeps the `α`s. -/
theorem glueLevel_alphas (s : WhirState) (lam : E) (mu : ℕ) (oodPoint : List E)
    (oodValue : E) (queries : List ℕ) (queryWeights : List E) (batched : E) :
    (glueLevel s lam mu oodPoint oodValue queries queryWeights batched).alphas = s.alphas := rfl

theorem openCost_mono {height : ℕ} {k k' : ℕ} (h : k ≤ k') :
    VerifierProgram.openCost height k ≤ VerifierProgram.openCost height k' := by
  unfold VerifierProgram.openCost; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

end Whir

end
end LeanPcs.Protocol.Verifier
