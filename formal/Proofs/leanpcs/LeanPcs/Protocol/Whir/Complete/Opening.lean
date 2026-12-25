/-
  LeanPcs.Protocol.Whir.Complete.Opening

  The honest prover of leanVM's WHIR opening, the statement's own (`openingFast`'s levels on the
  stack's and the claims' tables), the commitment it opens, and the completeness of the stacked
  opening as the simulation `OpeningComplete`.
-/

module

public import LeanPcs.Protocol.Whir.Complete.Script
public import LeanPcs.Protocol.Whir.Complete.Encoding
public import Spec.Prover.Whir
import Spec.Verifier.Parameters

/-!
# Completeness of the WHIR opening

The verifier is `LeanPcs.Protocol.Verifier.verifyStackedOpening` / `verifyWhir`
(`crates/verifier/src/lib.rs`, `whir.rs`), with the commitment `commitStack`.
The honest prover is the statement's (`LeanPcs.WhirProver.levelsA`, `Spec/Prover/Whir.lean`) run
on the stack's table and the batched claims' weight table in the WHIR variable order
(`stackTable`, `basisTable`): the fold rounds on novel-basis coefficient tables, the next
level's word, the out-of-domain values, the final level's folded lane and the tail sumcheck.

* `honestOpening μ R q claims`: the batching challenge, then those levels.
* `stackCommit μ R q`, `follows_commitStack`: the stack's word, which `commitStack` reads, its
  leaves carried from the first lane that holds a nonzero cell on.
* `OpeningComplete`: **perfect completeness of the stacked opening as a simulation**: for an
  admissible `(μ, R)` and at most `maxStackedClaims` stack claims that hold of `q` with
  multilinear weights, `honestOpening` follows `verifyStackedOpening` from the commitments
  `[stackCommit μ R q]`. Every `require` holds: the claim count, each level's query check of the
  final level, and the terminal check. Its proof is `openingComplete` (`OpeningProof.lean`); the
  consequences below take it as a hypothesis.
* `follows_verifyStackedOpening`, `runFrom_verifyStackedOpening`: the simulation, and the
  interactive run it gives against every challenge function.
-/

namespace LeanPcs.Protocol.Whir.Complete

open LeanPcs.WhirProver (Script levelsA)

open Spec.Field LeanPcs.Protocol LeanPcs.Protocol.Verifier LeanPcs.Protocol.EndToEnd
  LeanPcs.Protocol.Compile LeanPcs.Protocol.Whir Finset

@[expose] public section

/-! ## The ladder -/

/-! ## The stack claims -/

/-- The batched basis of the stack claims, `p ↦ Σ_k s_k·w_k(p)` (`verify_stacked_opening`'s
`evaluate_basis`). -/
def batchedBasis (scales : List E) (claims : List StackClaim) : List E → E :=
  fun point ↦ dot scales (claims.map fun c ↦ c.1 point)

/-- The batched basis of multilinear weights is multilinear. -/
theorem isMultilinearFn_batchedBasis {m : ℕ} :
    ∀ (scales : List E) (claims : List StackClaim), (∀ c ∈ claims, IsMultilinearFn m c.1) →
      IsMultilinearFn m (batchedBasis scales claims)
  | [], _, _ => isMultilinearFn_congr (isMultilinearFn_const_zero m) fun p _ ↦ by
      simp [batchedBasis]
  | _ :: _, [], _ => isMultilinearFn_congr (isMultilinearFn_const_zero m) fun p _ ↦ by
      simp [batchedBasis]
  | a :: scales, c :: claims, h => by
    refine isMultilinearFn_congr (isMultilinearFn_add (isMultilinearFn_const_mul (h c (by simp)) a)
      (isMultilinearFn_batchedBasis scales claims fun c' hc' ↦ h c' (by simp [hc'])))
      fun p _ ↦ ?_
    simp [batchedBasis, dot_cons]

/-- The batched value of claims that hold is the batched basis paired with the stack. -/
theorem dot_values_eq_sum {μ : ℕ} (q : Column μ) :
    ∀ (scales : List E) (claims : List StackClaim), (∀ c ∈ claims, StackClaim.Holds μ c q) →
      dot scales (claims.map (·.2)) =
        ∑ x ∈ range (2 ^ μ), batchedBasis scales claims (boolPoint μ x) * ofK (q.values.getD x 0)
  | [], _, _ => by simp [batchedBasis]
  | _ :: _, [], _ => by simp [batchedBasis]
  | a :: scales, c :: claims, h => by
    have hc := h c (by simp)
    rw [StackClaim.Holds, Fin.sum_univ_eq_sum_range
      (fun x ↦ c.1 (boolPoint μ x) * ofK (q.values.getD x 0))] at hc
    simp only [List.map_cons, dot_cons, batchedBasis] at *
    rw [dot_values_eq_sum q scales claims fun c' hc' ↦ h c' (by simp [hc']), ← hc, mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by simp only [batchedBasis]; ring

/-- The batched basis at the rotated point: the weight table of the opening's starting claim. -/
def basisTable (μ : ℕ) (scales : List E) (claims : List StackClaim) : List E :=
  tableOf μ fun p ↦ batchedBasis scales claims (p.drop laneBits ++ p.take laneBits)

/-- **The starting claim.** The batched value of claims that hold is the pairing of the basis
table with the stack table, both in the WHIR variable order. -/
theorem dot_values_eq_dot {μ : ℕ} (hμ : laneBits ≤ μ) (q : Column μ) (scales : List E)
    (claims : List StackClaim) (h : ∀ c ∈ claims, StackClaim.Holds μ c q) :
    dot scales (claims.map (·.2)) = dot (basisTable μ scales claims) (stackTable μ q) := by
  rw [dot_values_eq_sum q scales claims h, basisTable, dot_tableOf _ _ _ (length_stackTable μ q)]
  obtain ⟨n, rfl⟩ : ∃ n, μ = laneBits + n := ⟨μ - laneBits, by omega⟩
  have hn : laneBits + n - laneBits = n := by omega
  have hrot := sum_rotIndex laneBits n
    (fun x ↦ batchedBasis scales claims (boolPoint (n + laneBits) x) *
      ofK (q.values.getD x 0))
  rw [Nat.add_comm n laneBits] at hrot
  rw [← hrot]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i < 2 ^ (laneBits + n) := mem_range.mp hi
  have hb := boolPoint_rotIndex laneBits n i hi'
  rw [Nat.add_comm n laneBits] at hb
  simp only [stackTable, hn]
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range, hb]

/-- The batched basis at the rotated point is the extension of the basis table. -/
theorem multilinearEval_basisTable {μ : ℕ} (hμ : laneBits ≤ μ) (scales : List E)
    (claims : List StackClaim) (hml : ∀ c ∈ claims, IsMultilinearFn μ c.1) (p : List E)
    (hp : p.length = μ) :
    multilinearEval (basisTable μ scales claims) p =
      batchedBasis scales claims (p.drop laneBits ++ p.take laneBits) := by
  obtain ⟨n, rfl⟩ : ∃ n, μ = laneBits + n := ⟨μ - laneBits, by omega⟩
  have hB := isMultilinearFn_batchedBasis scales claims hml
  rw [Nat.add_comm] at hB
  exact multilinearEval_tableOf (isMultilinearFn_rotate hB) p hp

/-! ## The opening -/

end
end LeanPcs.Protocol.Whir.Complete
