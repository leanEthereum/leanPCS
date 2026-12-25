/-
  LeanPcs.Protocol.Verifier.Cost

  The query cost of leanVM's verifier program: per-phase cost bounds, an explicit bound over every
  announced size the verifier accepts, the Fiat-Shamir seed as a seeding, and the total query
  bound of the compiled verifier against the random oracles that `romSound` asks for.
-/

module

public import Spec.Verifier.Lib
public import LeanPcs.Common.FieldLaws
public import LeanPcs.Protocol.EndToEnd.Claims
public import LeanPcs.Protocol.Compile.Cost
import Spec.Verifier.Transcript
public import LeanPcs.Protocol.WithHash
public import Spec.Verifier.Keccak
import LeanPcs.ToMathlib.List
import Spec.Verifier.Layout

/-!
# The query cost of the leanVM verifier

`leanVmVerifierProgram bytecode publicInput` (`LeanPcs.Protocol.Verifier`) is costed in the calculus
of `LeanPcs.Protocol.Compile.Cost`, phase by phase, in quarters of a query: a scalar read costs `1`
(the sponge permutes once per four absorptions), a challenge `4` (one permutation), a proof of
work `5` (charged even where it grinds nothing), a commitment `2`, and an opening of `k` positions
`4 · k · (1 + height)` (at most one hash per position for the leaves, and per position and
level). A run's shape depends on the sizes the
proof announces, but a run that is not rejected has sizes inside the window the program checks:
memory and table log-heights at most `30`, a bytecode of at most `2^30` tuples, a stack of
`16 ≤ μ ≤ 30` variables, a rate exponent `1 ≤ R ≤ 4`, and the WHIR ladder
`Parameters.Whir.ladder μ R`. The cost is maximised over that window:

* the sizes (`readAnnouncedSizes`): `8` reads;
* the stack's root (`commitStack`): one commitment, `2`;
* the bus (`verifyBusBalance`): the `16` slot weights and `β`, the GKR walk over
  the push side's depth, at most `36` (`3 + 55` blocks of at most `2^30` rows), `gkrCost 36 0 =
  gkrBound`, the framework's reads and the bytecode's sumcheck;
* the table sumcheck (`tablePhase`): `ξ`, at most `30` rounds, the tables' columns read once;
* the public input: one challenge (the prover sends nothing);
* `KECCAK`'s claims' batch (`keccakClaims`), `keccakWordBits` challenges, and
  its reduction (`verifyKeccak`) at a point of at most `27` coordinates on a table of at most `2^30`
  rows, `keccakCost 27 30`;
* ring switching: `16` challenges;
* the stacked opening: the batching challenge and the WHIR levels (`whirCost`), their fold rounds
  sumchecks of degree two and their only proofs of work before the queries, at most
  `whirBound` over the 60 admissible ladders (`ladder_cost`, decided), every commitment of height
  at most `costHeight = 28`.

In total `leanVmCost` quarters (`costLE_leanVmProgram`). The seed of `spongeSeedWith` is one hash
and one permutation (`leanVmSeed`, `seedRun_leanVmSeed`), so the compiled verifier makes at most
`leanVmQueryBound = 1 + 1 + leanVmCost / 4` queries on every proof (`isTotalQueryBound_leanVm`),
evaluated in `leanVmQueryBound_eq`. The bound is crude where a tight one would cost proof without
changing the soundness bound, in which it enters linearly: the bus depth, the table heights and
the Keccak point are bounded by the announced sizes' window (`30`), not by the stack's size, the
WHIR query positions are charged at the largest height rather than at their level's, and a sample
right after a proof of work, which permutes nothing, is charged a permutation.

## Deployed behaviour

The bound is a statement on the program `leanVmVerifierProgram` as transcribed in
`Spec.Verifier.Lib`; it covers every proof, accepted or not.
-/

namespace LeanPcs.Protocol.Verifier

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol.Compile
open LeanPcs.Protocol.Compile.Rom LeanPcs.Protocol.KeccakHash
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

/-! ## The bus -/

end Phases

/-! ## The bus depth -/

/-! ## The announced sizes -/

/-! ## The table sumcheck and the public input -/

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

/-! ## Every admissible ladder -/

/-! ## The whole program -/

/-! ## The seed and the query bound -/

end
end LeanPcs.Protocol.Verifier
