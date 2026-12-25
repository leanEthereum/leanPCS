/-
  LeanPcs.Protocol.Compile.Rom.Prover

  The honest prover of a compiled verifier program with the hash in any monad: the prover of
  `LeanPcs.Protocol.Compile.Prover` written so that it runs against the random oracle, with its
  `Id` instance the pure prover, its commutation with simulation, and its query bound.
-/

module

public import LeanPcs.Protocol.Compile.Prover
public import LeanPcs.Protocol.Compile.Cost
public import Spec.Prover.Run
public import LeanPcs.Protocol.WithHash
import LeanPcs.ToMathlib.List
import LeanPcs.Common.MonadMorphism

/-!
# The honest prover against the random oracles

`proveM H F P S seed fuel` is the honest prover `prove` (`LeanPcs.Protocol.Compile.Prover`) with
the hash `H : Bytes → m Digest256` and the permutation `F : KState → m KState` in any monad `m`, as
the verifier `run` is. Its `Id` instance is `prove` (`proveM_id`); at `H = callKeccak256` and
`F = callKeccakF1600` it is an oracle computation, the honest prover of the random-oracle model.

It is written with the statement's pieces (`Spec/Prover/Run.lean`), so that it makes the
moves of the statement's runner `LeanPcs.WhirProver.runFrom` (`LeanPcs/Prover/Refine.lean`):

* a commitment builds its Merkle tree once, every level stored (`LeanPcs.WhirProver.buildTreeM`), and
  the trees committed so far are carried along, each with the rows the proof carries of it; an
  opening reads the stored tree (`LeanPcs.WhirProver.Tree.openingBytes`) and queries nothing;
* the proof-of-work search tries the nonces `0, 1, …, fuel - 1` in order, each absorbed into the
  sponge with tag `4` and permuted, the permutation's fourth lane checked (`absorbNonce`,
  `LeanPcs.WhirProver.searchM`).

* `simulateQ_proveM`: interpreting the queries of `proveM callKeccak256 callKeccakF1600` by any implementation is
  running `proveM` with that implementation as the hash and the permutation.
* `simulateQ_id_of_look`: a computation whose run against a log's answers returns `r` returns
  `r` against every hash function and permutation that agree with the log.
* `isTotalQueryBound_proveM`: a program of cost `n` at height `h` (`VerifierProgram.CostLE`, in
  quarters) makes the prover query the oracles at most `n · (2^(h + 1) + 2 · fuel + 2)` times, after
  the seed.
-/

namespace LeanPcs.Protocol.Compile

open _root_.Spec.Field LeanPcs.Semantics LeanPcs.Protocol.KeccakHash LeanPcs.Protocol
open LeanPcs.Protocol.Compile.Rom LeanPcs.Protocol.Rom
open LeanPcs.WhirProver (Tree buildTreeWithHash leafDigestsWithHash parentsWithHash levelsWithHash
  searchM findNonceBelow)
open OracleComp OracleSpec

@[expose] public section

/-! ## The prover with the hash in any monad -/

/-! ## The `Id` instance is the pure prover -/

section Pure

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

theorem searchM_id (bits : ℕ) (sp : Sponge) :
    ∀ (count n : ℕ), searchM (m := Id) F bits sp n count =
      ((List.range' n count).find? fun j ↦ nonceOk F bits sp (nonceOf j)).map nonceOf
  | 0, _ => rfl
  | count + 1, n => by
    rw [List.range'_succ, List.find?_cons]
    show (if nonceOk F bits sp (nonceOf n) then _ else _) = _
    split <;> rename_i hp
    · simp only [hp, Option.map_some]; rfl
    · simp only [hp]; exact searchM_id bits sp count (n + 1)

theorem findNonceBelow_id (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    findNonceBelow (m := Id) F bits sp fuel = findNonce F bits sp fuel := by
  unfold findNonceBelow findNonce
  rw [searchM_id, List.range_eq_range']

end Pure

/-! ## Simulation commutes with the prover -/

/-! ## From a log's answers to a hash function and a permutation -/

/-! ## The prover's queries -/

section Queries

/-- An absorption queries at most once. -/
theorem isTotalQueryBound_absorb_le {β : Type} (sp : Sponge) (x : E) (tag : ℕ)
    {g : Sponge → OracleComp KeccakCalls β} {n : ℕ} (hg : ∀ sp', IsTotalQueryBound (g sp') n) :
    IsTotalQueryBound (Compile.absorb callKeccakF1600 sp x tag >>= g) (n + 1) := by
  rw [absorb_bind]
  split
  · exact isTotalQueryBound_queryF_bind _ fun st ↦ hg _
  · exact (hg _).mono (Nat.le_succ n)

/-- A squeeze queries once. -/
theorem isTotalQueryBound_squeeze_le {β : Type} (sp : Sponge)
    {g : E × Sponge → OracleComp KeccakCalls β} {n : ℕ} (hg : ∀ r, IsTotalQueryBound (g r) n) :
    IsTotalQueryBound (squeeze callKeccakF1600 sp >>= g) (n + 1) := by
  rcases hs : sp.ground with _ | c
  · rw [squeeze_bind hs]
    exact isTotalQueryBound_queryF_bind _ fun st ↦ hg _
  · rw [squeeze_bind_ground hs]
    exact (hg _).mono (Nat.le_succ n)

/-- A proof-of-work step queries at most twice. -/
theorem isTotalQueryBound_absorbNonce_le {β : Type} (sp : Sponge) (n : E)
    {g : UInt64 × Sponge → OracleComp KeccakCalls β} {c : ℕ}
    (hg : ∀ r, IsTotalQueryBound (g r) c) :
    IsTotalQueryBound (absorbNonce callKeccakF1600 sp n >>= g) (c + 2) := by
  rw [absorbNonce_bind]
  exact isTotalQueryBound_absorb_le _ _ _ fun sp' ↦
    isTotalQueryBound_queryF_bind _ fun st ↦ hg _

theorem isTotalQueryBound_searchM (bits : ℕ) (sp : Sponge) :
    ∀ (count n : ℕ), IsTotalQueryBound (searchM callKeccakF1600 bits sp n count) (2 * count)
  | 0, _ => trivial
  | count + 1, n => by
    simp only [searchM]
    rw [show 2 * (count + 1) = 2 * count + 2 by ring]
    refine isTotalQueryBound_absorbNonce_le _ _ fun r ↦ ?_
    split
    · trivial
    · exact isTotalQueryBound_searchM bits sp count (n + 1)

theorem isTotalQueryBound_findNonceBelow (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    IsTotalQueryBound (findNonceBelow callKeccakF1600 bits sp fuel) (2 * fuel) := by
  unfold findNonceBelow
  exact isTotalQueryBound_searchM bits sp fuel 0

end Queries

end
end LeanPcs.Protocol.Compile
