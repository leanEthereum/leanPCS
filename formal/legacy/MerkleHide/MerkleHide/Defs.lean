-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H; `docs/ZK_PLAIN_WHIR.md` §3, "(V5)"). The lazily sampled permutation is
-- leanerVM's (`mumbai`, 6175f1a0, MIT OR Apache-2.0: `Statement/RandomPermutation.lean`).
import MerkleHide.CloseSim

/-!
# Level 0's Merkle tree in the random-permutation model: the games

The permutation acts on a finite type `S` (Keccak-f[1600]'s state, `MerkleHide.Keccak`). A committed table has `N`
leaves (`Fin N`), each hashed by a **chain** of `L + 1` calls of `π` (`Chain`): the first input `start r` is a
function of the leaf `r` (for Keccak-256 of a 512-byte leaf, its first absorbed block, 17 words, in the zero state),
each next input `next k y r` a function of the previous output `y` and the leaf (the next block absorbed), and the
digest `out y` a function of the last output (its first four lanes).

**The game** after the commitment is any computation `G ds` of the leaf digests `ds`, with the model's coins, `π`,
`π⁻¹`, and a **data oracle** (`DataOracle`): the secret `ω` (the mask) is reached only through it, a deterministic
stateful oracle whose state says which leaves it has **revealed** (the opened rows). The honest opening is such a
computation: its moves after the commitment are functions of the view and the opened rows (WP-G), which the data
oracle answers; the distinguisher, after the proof, is part of `G`.

* **The real game** (`realExp`): the leaves hashed by `π` (`leaves`), then `G`.
* **The hybrid** (`hybExp`): the chains' answers are fresh uniform states `ys`, the digests `out (ys i L)`; `π` is
  the lazily sampled permutation with, besides its own edges, the chains of the **revealed** leaves only
  (`hybImpl`): an opened leaf's hash is answered as committed (the hybrid's programming of the opened leaves), an
  unopened leaf's is not in the permutation at all. The hybrid depends on `ω` only through the data oracle's
  answers and the revealed leaves.
* **The ideal game** (`idealImpl`), between them: fresh answers, every chain in the permutation.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace MerkleHide

/-- **The game's oracles**: the model's coins, `π` and `π⁻¹` on `S`, and a data oracle, queries `DQ`, answers
`DA`. -/
abbrev GSpec (S DQ DA : Type) := (unifSpec + permutationOracleSpec S) + (DQ →ₒ DA)

section Perm

variable {S : Type} [DecidableEq S] [Fintype S] [SampleableType S]

/-- **The lazily sampled permutation with fixed edges `V`** behind its own: lookups in `E ++ V`, new edges consed
onto `E`. With `V = []` it is `lazyRandomPermutation`; run on `E` it is `lazyRandomPermutation` run on `E ++ V`. -/
noncomputable def permWith (V : PermutationEdges S) :
    QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S) ProbComp)
  | .forward x => StateT.mk fun E =>
      match forwardLookup (E ++ V) x with
      | some y => pure (y, E)
      | none => (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding ((E ++ V).map Prod.snd)
  | .inverse y => StateT.mk fun E =>
      match inverseLookup (E ++ V) y with
      | some x => pure (x, E)
      | none => (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding ((E ++ V).map Prod.fst)

end Perm

/-- **A data oracle** on the secret `Ω`: a deterministic step on its state `DS`, and the leaves a state has
revealed. -/
structure DataOracle (Ω DS DQ DA : Type) (N : ℕ) where
  step : Ω → DS → DQ → DA × DS
  revealed : DS → Finset (Fin N)

/-- **A leaf's hash**, a chain of `L + 1` calls of `π`: the first input from the leaf, each next one from the
previous output and the leaf, the digest from the last output. -/
structure Chain (S Row Dg : Type) (L : ℕ) where
  start : Row → S
  next : Fin L → S → Row → S
  out : S → Dg

/-- **What level 0's hiding is about**: the chain, the leaves of a secret, the data oracle. -/
structure Setup (S Ω DS DQ DA Row Dg : Type) (N L : ℕ) where
  chain : Chain S Row Dg L
  row : Ω → Fin N → Row
  data : DataOracle Ω DS DQ DA N

/-- The chains' answers, `L + 1` states for each leaf. -/
abbrev Ys (N L : ℕ) (S : Type) := Fin N → Fin (L + 1) → S

variable {S Ω DS DQ DA Row Dg : Type} {N L : ℕ}

namespace Chain

variable (c : Chain S Row Dg L)

/-- **The inputs of a leaf's chain** given its answers `y`: `start r`, then `next k (y k) r`. -/
def inp (r : Row) (y : Fin (L + 1) → S) : Fin (L + 1) → S :=
  Fin.cases (c.start r) fun k ↦ c.next k (y k.castSucc) r

/-- **A leaf's chain as edges**, the last first (as the lazily sampled permutation records them). -/
def edges (r : Row) (y : Fin (L + 1) → S) : PermutationEdges S :=
  (List.finRange (L + 1)).reverse.map fun k ↦ (c.inp r y k, y k)

/-- **The chains of the leaves in `R`**, the last leaf first. -/
def chains (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N)) : PermutationEdges S :=
  ((List.finRange N).reverse.filter (· ∈ R)).flatMap fun i ↦ c.edges (row i) (ys i)

/-- **The digests** of the answers. -/
def digests (ys : Ys N L S) : Fin N → Dg := fun i ↦ c.out (ys i (Fin.last L))

end Chain

section Games

variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- **The game's oracles answered**, on the state (the permutation's own edges, the data oracle's state): coins
forwarded, `π` the lazily sampled permutation with the fixed edges `V ds` behind its own, the data oracle at `ω`. -/
noncomputable def worldImpl (D : DataOracle Ω DS DQ DA N) (ω : Ω) (V : DS → PermutationEdges S) :
    QueryImpl (GSpec S DQ DA) (StateT (PermutationEdges S × DS) ProbComp)
  | .inl (.inl n) => StateT.mk fun s ↦ (fun u ↦ (u, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inl (.inr q) => StateT.mk fun s ↦ (fun p ↦ (p.1, (p.2, s.2))) <$> (permWith (V s.2) q).run s.1
  | .inr d => StateT.mk fun s ↦ pure ((D.step ω s.2 d).1, (s.1, (D.step ω s.2 d).2))

/-- A forward call of `π` in the game. -/
def fwd (x : S) : OracleComp (GSpec S DQ DA) S :=
  liftM ((GSpec S DQ DA).query (.inl (.inr (.forward x))))

/-- **A leaf hashed** by `π`: its chain's last output. -/
def chainHash (c : Chain S Row Dg L) (r : Row) : OracleComp (GSpec S DQ DA) S := do
  let y ← fwd (c.start r)
  (List.finRange L).foldlM (fun y k ↦ fwd (c.next k y r)) y

/-- **The leaves hashed** by `π`, leaf `0` first: the digests. -/
def leaves [Inhabited Dg] (c : Chain S Row Dg L) (row : Fin N → Row) :
    OracleComp (GSpec S DQ DA) (Fin N → Dg) :=
  (List.finRange N).foldlM (fun acc i ↦ do
    let y ← chainHash c (row i)
    pure (Function.update acc i (c.out y))) fun _ ↦ default

variable (X : Setup S Ω DS DQ DA Row Dg N L) {α : Type}
  (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (E₀ : PermutationEdges S) (d₀ : DS)

/-- **The real game at the secret `ω`**: the leaves hashed by `π`, then `G`, from the edges `E₀` and the data
oracle's state `d₀`. -/
noncomputable def realRun [Inhabited Dg] (ω : Ω) : ProbComp α :=
  (simulateQ (worldImpl X.data ω fun _ ↦ []) (leaves X.chain (X.row ω) >>= G)).run' (E₀, d₀)

/-- **The ideal game's oracles**: every leaf's chain behind the permutation's edges. -/
noncomputable def idealImpl (ω : Ω) (ys : Ys N L S) :
    QueryImpl (GSpec S DQ DA) (StateT (PermutationEdges S × DS) ProbComp) :=
  worldImpl X.data ω fun _ ↦ X.chain.chains (X.row ω) ys Finset.univ ++ E₀

/-- **The hybrid's oracles**: only the revealed leaves' chains behind the permutation's edges. -/
noncomputable def hybImpl (ω : Ω) (ys : Ys N L S) :
    QueryImpl (GSpec S DQ DA) (StateT (PermutationEdges S × DS) ProbComp) :=
  worldImpl X.data ω fun ds ↦ X.chain.chains (X.row ω) ys (X.data.revealed ds) ++ E₀

/-- The ideal game at `ω` and the answers `ys`. -/
noncomputable def idealRun (ω : Ω) (ys : Ys N L S) : ProbComp α :=
  (simulateQ (idealImpl X E₀ ω ys) (G (X.chain.digests ys))).run' ([], d₀)

/-- The hybrid at `ω` and the answers `ys`. -/
noncomputable def hybRun (ω : Ω) (ys : Ys N L S) : ProbComp α :=
  (simulateQ (hybImpl X E₀ ω ys) (G (X.chain.digests ys))).run' ([], d₀)

/-- **The real experiment**: the secret drawn by `samp`, then the real game. -/
noncomputable def realExp [Inhabited Dg] (samp : ProbComp Ω) : ProbComp α := do
  let ω ← samp
  realRun X G E₀ d₀ ω

/-- **The ideal experiment**: the secret, uniform answers, the ideal game. -/
noncomputable def idealExp (samp : ProbComp Ω) : ProbComp α := do
  let ω ← samp
  let ys ← $ᵗ (Ys N L S)
  idealRun X G E₀ d₀ ω ys

/-- **The hybrid experiment**: the secret, uniform answers, the hybrid. -/
noncomputable def hybExp (samp : ProbComp Ω) : ProbComp α := do
  let ω ← samp
  let ys ← $ᵗ (Ys N L S)
  hybRun X G E₀ d₀ ω ys

end Games

end MerkleHide
