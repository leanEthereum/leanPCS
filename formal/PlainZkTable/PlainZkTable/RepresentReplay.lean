-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `Game.Sound.represents`, `Game.Sound.queries`). The game's oracles are
-- WP-H's (`formal/MerkleHide`: `worldImpl`, `fwd`, `permWith`), the permutation leanerVM `mumbai`'s lazily sampled
-- one (6175f1a0, MIT OR Apache-2.0: `Statement/RandomPermutation.lean`).
import PlainZkTable.Compose
import Common.Rerun

/-!
# The prover as a data oracle: replaying a computation

A computation `c` over one function `S → S` (here Keccak-f[1600], the honest prover's calls after level 0's leaf
digests) is a tree: a next call `head c` (or its output) and, for each answer `y`, the rest `feed c y`. Its run after
the answers `l` is `advance c l`.

**The replay oracle** (`replayOracle post rev`): a deterministic data oracle whose state is the leaf digests `dg` it
was started with and the answers `hist` so far. Started with `dg` (query `.inl dg`) it answers the first call of
`post ω dg`; given the answer `y` to its last call (query `.inr y`) it answers the next call of `post ω dg` after
`hist ++ [y]`, or its output. It is a function of the secret `ω` (the mask) and its queries only: the game that drives
it (`replayGame`) does not see the table.

**The game** (`replayGame Qp fin dg`): start the oracle on `dg`, then at most `Qp` rounds of: call `π` at the input it
names, hand it the answer (`drive`); on its output `o`, run `fin o` (the distinguisher), lifted into the game.

* **`run_drive`**: if `c` makes at most `k` calls, driving the oracle `k` rounds from a state at `c` is running `c`
  against the lazily sampled permutation (`lazyFwd`), the data oracle's state aside.
* **`run_replayGame`**: the game, run from any state, is `post ω dg` against the permutation then `fin` against the
  model's oracles, when every `post ω dg` makes at most `Qp` calls.
* **`queryCost_replayGame`**: the game makes at most `Q + Qp` calls of `π`, `π⁻¹` when every `fin o` makes at most `Q`.
-/

namespace V5zCore.PlainZkTable

open LeanVM.Semantics LeanVM.Protocol
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

noncomputable section

/-! ## The tree of a computation over one function -/

section Replay

variable {S α : Type}

/-- **The next call** of a computation over a function `S → S`, or its output. -/
def head : OracleComp (S →ₒ S) α → S ⊕ α
  | .pure a => .inr a
  | .queryBind t _ => .inl t

/-- **The computation after the answer `y`** to its next call (an output stays). -/
def feed : OracleComp (S →ₒ S) α → S → OracleComp (S →ₒ S) α
  | .pure a, _ => pure a
  | .queryBind _ k, y => k y

/-- The computation after the answers `l`, in order. -/
def advance (c : OracleComp (S →ₒ S) α) (l : List S) : OracleComp (S →ₒ S) α := l.foldl feed c

theorem head_pure (a : α) : head (pure a : OracleComp (S →ₒ S) α) = .inr a := rfl

theorem head_query_bind (t : S) (k : S → OracleComp (S →ₒ S) α) :
    head ((liftM ((S →ₒ S).query t) : OracleComp (S →ₒ S) S) >>= k) = .inl t := rfl

theorem feed_query_bind (t : S) (k : S → OracleComp (S →ₒ S) α) (y : S) :
    feed ((liftM ((S →ₒ S).query t) : OracleComp (S →ₒ S) S) >>= k) y = k y := rfl

theorem advance_concat (c : OracleComp (S →ₒ S) α) (l : List S) (y : S) :
    advance c (l ++ [y]) = feed (advance c l) y := by
  simp [advance, List.foldl_append]

end Replay

/-! ## The replay oracle and its game -/

section Oracle

variable {Ω Out : Type} {N : ℕ}

/-- The replay oracle's queries: start on leaf digests, or the answer to the last call. -/
abbrev RDQ (N : ℕ) : Type := (Fin N → Digest) ⊕ KeccakState

/-- The replay oracle's answers: the next call's input, or the output. -/
abbrev RDA (Out : Type) : Type := KeccakState ⊕ Out

/-- The replay oracle's state: the leaf digests it was started with, the answers so far, its output once made. -/
abbrev RDS (N : ℕ) (Out : Type) : Type := (Fin N → Digest) × List KeccakState × Option Out

/-- The game's oracles with the replay oracle. -/
abbrev RSpec (N : ℕ) (Out : Type) := GSpec KeccakState (RDQ N) (RDA Out)

/-- **The replay oracle** of `post` (for each secret and leaf digests, a computation over `π`), the leaves an output
reveals `rev`. -/
def replayOracle (post : Ω → (Fin N → Digest) → OracleComp (KeccakState →ₒ KeccakState) Out)
    (rev : Out → Finset (Fin N)) : DataOracle Ω (RDS N Out) (RDQ N) (RDA Out) N where
  step ω s q :=
    let dg : Fin N → Digest := match q with
      | .inl dg => dg
      | .inr _ => s.1
    let hist : List KeccakState := match q with
      | .inl _ => []
      | .inr y => s.2.1 ++ [y]
    let a := head (advance (post ω dg) hist)
    (a, (dg, hist, a.getRight?))
  revealed s := match s.2.2 with
    | some o => rev o
    | none => ∅

/-- The replay oracle's start state: nothing started, nothing revealed. -/
def rs₀ : RDS N Out := (fun _ ↦ default, [], none)

theorem replayOracle_revealed_rs₀ (post : Ω → (Fin N → Digest) → OracleComp (KeccakState →ₒ KeccakState) Out)
    (rev : Out → Finset (Fin N)) : (replayOracle post rev).revealed rs₀ = ∅ := rfl

/-- A query of the data oracle. -/
def dataQ (q : RDQ N) : OracleComp (RSpec N Out) (RDA Out) :=
  liftM ((RSpec N Out).query (.inr q))

/-- **Driving the oracle** at most `k` rounds: call `π` where it says, hand it the answer; `none` if out of rounds. -/
def drive : ℕ → RDA Out → OracleComp (RSpec N Out) (Option Out)
  | _, .inr o => pure (some o)
  | 0, .inl _ => pure none
  | k + 1, .inl x => do
    let y ← fwd x
    let a ← dataQ (N := N) (.inr y)
    drive k a

/-- The distinguisher on the oracle's output, lifted into the game; `false` without one. -/
def finish (fin : Out → OracleComp RandomPermutationOracles Bool) : Option Out → OracleComp (RSpec N Out) Bool
  | some o => liftComp (fin o) (RSpec N Out)
  | none => pure false

/-- **The game**: start the oracle on the leaf digests `dg`, drive it at most `Qp` rounds, then `fin` of its output
(lifted into the game's oracles); `false` if it made no output. -/
def replayGame (Qp : ℕ) (fin : Out → OracleComp RandomPermutationOracles Bool) (dg : Fin N → Digest) :
    OracleComp (RSpec N Out) Bool := do
  let a ← dataQ (Out := Out) (.inl dg)
  let r ← drive Qp a
  finish fin r

/-- `π` alone, the lazily sampled permutation: the computations over one function run against it. -/
def lazyFwd : QueryImpl (KeccakState →ₒ KeccakState) (StateT (PermutationEdges KeccakState) ProbComp) :=
  fun x ↦ lazyRandomPermutation (.forward x)

variable (post : Ω → (Fin N → Digest) → OracleComp (KeccakState →ₒ KeccakState) Out)
  (rev : Out → Finset (Fin N)) (ω : Ω)

/-- **Driving the oracle is running the computation**: from a state at `c` (`c` the computation after the answers
`hist`), `k` rounds, `c` making at most `k` calls. -/
theorem run_drive :
    ∀ (c : OracleComp (KeccakState →ₒ KeccakState) Out) (k : ℕ), QueryCostAtMost c (fun _ ↦ 1) k →
      ∀ (dg : Fin N → Digest) (hist : List KeccakState) (o : Option Out) (E : PermutationEdges KeccakState),
        advance (post ω dg) hist = c →
        Prod.map id Prod.fst <$>
            (simulateQ (worldImpl (replayOracle post rev) ω fun _ ↦ []) (drive k (head c))).run (E, (dg, hist, o)) =
          (fun p ↦ (some p.1, p.2)) <$> (simulateQ lazyFwd c).run E := by
  intro c
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro k _ dg hist o E _
    cases k <;> simp [head_pure, drive]
  | query_bind t κ ih =>
    intro k hk dg hist o E hc
    rw [isWeightBound_query_bind_iff] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : ∀ u, QueryCostAtMost (κ u) (fun _ ↦ 1) k := fun u ↦ by simpa using hk.2 u
    rw [head_query_bind]
    simp only [drive, fwd]
    rw [run_query_bind, run_query_bind]
    change (Prod.map id Prod.fst <$> (((fun p ↦ (p.1, (p.2, (dg, hist, o)))) <$>
        (permWith [] (.forward t)).run E) >>= _)) = _
    erw [permWith_nil]
    simp only [bind_map_left, map_bind]
    refine bind_congr fun p ↦ ?_
    simp only [dataQ]
    rw [run_query_bind]
    have hstep : advance (post ω dg) (hist ++ [p.1]) = κ p.1 := by
      rw [advance_concat, hc, feed_query_bind]
    change Prod.map id Prod.fst <$> (pure (head (advance (post ω dg) (hist ++ [p.1])),
        (p.2, (dg, hist ++ [p.1], (head (advance (post ω dg) (hist ++ [p.1]))).getRight?))) >>= _) = _
    rw [pure_bind]
    simp only [hstep]
    exact ih p.1 k (hk2 p.1) dg (hist ++ [p.1]) _ p.2 hstep

/-- **The game run** from any state: `post ω dg` against the permutation, then `fin` of its output against the
model's oracles, when every `post ω dg` makes at most `Qp` calls. -/
theorem run_replayGame (Qp : ℕ) (fin : Out → OracleComp RandomPermutationOracles Bool)
    (hQ : ∀ dg, QueryCostAtMost (post ω dg) (fun _ ↦ 1) Qp) (dg : Fin N → Digest)
    (E : PermutationEdges KeccakState) (s : RDS N Out) :
    (simulateQ (worldImpl (replayOracle post rev) ω fun _ ↦ []) (replayGame Qp fin dg)).run' (E, s) =
      (simulateQ lazyFwd (post ω dg)).run E >>= fun p ↦
        (simulateQ lazyRandomPermutationOracles (fin p.1)).run' p.2 := by
  let g : Option Out → PermutationEdges KeccakState → ProbComp Bool := fun r E' ↦ match r with
    | some o => (simulateQ lazyRandomPermutationOracles (fin o)).run' E'
    | none => pure false
  have hfin : ∀ (r : Option Out) (E' : PermutationEdges KeccakState) (s' : RDS N Out),
      Prod.fst <$> (simulateQ (worldImpl (S := KeccakState) (replayOracle post rev) ω fun _ ↦ []) (finish fin r)).run (E', s') = g r E' := by
    intro r E' s'
    cases r with
    | none => simp [g, finish]
    | some o =>
      simp only [g, finish]
      erw [run_liftComp_worldImpl]
      rw [Functor.map_map]
      rfl
  unfold replayGame
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind]
  simp only [dataQ]
  rw [simulateQ_spec_query]
  change Prod.fst <$> (pure (head (advance (post ω dg) []), (E, (dg, [], (head (advance (post ω dg) [])).getRight?)))
    >>= _) = _
  rw [pure_bind, simulateQ_bind, StateT.run_bind, map_bind]
  simp only [hfin]
  have hd := run_drive post rev ω (post ω dg) Qp (hQ dg) dg [] (head (advance (post ω dg) [])).getRight? E rfl
  have : (simulateQ (worldImpl (S := KeccakState) (replayOracle post rev) ω fun _ ↦ []) (drive Qp (head (advance (post ω dg) [])))).run
        (E, (dg, [], (head (advance (post ω dg) [])).getRight?)) >>= (fun p ↦ g p.1 p.2.1) =
      (Prod.map id Prod.fst <$> (simulateQ (worldImpl (S := KeccakState) (replayOracle post rev) ω fun _ ↦ []) (drive Qp (head (post ω dg)))).run
        (E, (dg, [], (head (advance (post ω dg) [])).getRight?))) >>= fun q ↦ g q.1 q.2 := by
    rw [bind_map_left]
    rfl
  rw [this, hd, bind_map_left]

/-! ## The game's calls of `π`, `π⁻¹` -/

/-- A lifted computation of the model makes as many calls of `π`, `π⁻¹` in the game. -/
theorem queryCost_liftComp {DQ DA α : Type} (oa : OracleComp RandomPermutationOracles α) {Q : ℕ}
    (h : QueryCostAtMost oa permutationCallCost Q) :
    QueryCostAtMost (liftComp oa (GSpec KeccakState DQ DA)) (permCost (S := KeccakState) (DQ := DQ) (DA := DA))
      Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    have hq : liftComp (liftM (RandomPermutationOracles.query t) : OracleComp RandomPermutationOracles _)
        (GSpec KeccakState DQ DA) =
        (liftM ((GSpec KeccakState DQ DA).query (Sum.inl t)) : OracleComp (GSpec KeccakState DQ DA) _) := by
      rw [liftComp_liftM_query]
      rcases t with n | q <;> rfl
    rw [liftComp_bind, hq, isWeightBound_query_bind_iff]
    have hc : permCost (S := KeccakState) (DQ := DQ) (DA := DA) (Sum.inl t) = permutationCallCost t := by
      rcases t with n | q <;> rfl
    rw [hc]
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- Driving the oracle `k` rounds makes at most `k` calls of `π`. -/
theorem queryCost_drive : ∀ (k : ℕ) (a : RDA Out),
    QueryCostAtMost (drive (N := N) k a) (permCost (S := KeccakState) (DQ := RDQ N) (DA := RDA Out)) k
  | _, .inr o => by simp only [drive]; trivial
  | 0, .inl _ => by simp only [drive]; trivial
  | k + 1, .inl x => by
    simp only [drive, fwd, dataQ]
    rw [isWeightBound_query_bind_iff]
    refine ⟨le_add_self, fun y ↦ ?_⟩
    rw [isWeightBound_query_bind_iff]
    refine ⟨Nat.zero_le _, fun a ↦ ?_⟩
    exact (queryCost_drive k a).mono (by simp [permCost])

/-- **The game makes at most `Q + Qp` calls of `π`, `π⁻¹`** when every `fin o` makes at most `Q`. -/
theorem queryCost_replayGame (Qp : ℕ) (fin : Out → OracleComp RandomPermutationOracles Bool) {Q : ℕ}
    (hfin : ∀ o, QueryCostAtMost (fin o) permutationCallCost Q) (dg : Fin N → Digest) :
    QueryCostAtMost (replayGame Qp fin dg) (permCost (S := KeccakState) (DQ := RDQ N) (DA := RDA Out)) (Q + Qp) := by
  unfold replayGame
  simp only [dataQ]
  rw [isWeightBound_query_bind_iff]
  refine ⟨Nat.zero_le _, fun a ↦ ?_⟩
  refine ((queryCost_drive Qp a).bind (b := Q) fun r ↦ ?_).mono (by simp [permCost]; omega)
  cases r with
  | none => trivial
  | some o => exact queryCost_liftComp (fin o) (hfin o)

end Oracle

end

end V5zCore.PlainZkTable
