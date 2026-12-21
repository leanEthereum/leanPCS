-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I/WP-P: Theorems 1 and 5 with the claim point chosen after the commitment).
-- The game's oracles are WP-H's (`formal/MerkleHide`: `worldImpl`, `fwd`); the commitment and opening are the
-- Statement's (`commitmentWith`, `proveClaimWith`) in leanerVM `mumbai`'s random-permutation model (6175f1a0, MIT OR
-- Apache-2.0), written with Keccak-256 a call as in `RepresentRun.lean` (`E2ECompleteness.Pcs`).
import PlainZkTable.RepresentRun

/-!
# The adaptive opening of one table as a table game

**The adaptive experiment** (`adaptOpenExp`): from the permutation's edges `E₀` (the environment's run before the
commitment), the mask uniform, the table `L.table D r` committed (`commitmentWith`); the environment's `mid` sees the
commitment and returns a verdict or its state and **an input `i`** (the claim to open, chosen after the commitment);
the honest prover opens `op t com i` (`proveClaimWith`); `post` sees the opening and gives the verdict. The opening's
input is generic: `op` maps the table, the commitment and the input to the commitment and claim opened; two forms
(`AdaptRep.lean`): the environment's own commitment and claim (`claimOp`, as `ZK5End.StepWT`'s world opens them), and
a point whose value the prover reads off the table (`pointOp`, as `openExp` opens it).

**The adaptive table game** (`adaptTGame`): a `TGame` (its claim point `p` and distinguisher `A` dummies, the
environment a parameter) whose data oracle **replays the honest prover in two phases** after the leaf digests
(`adaptOracle`):

* **commit** (`commitH`): level 0's nodes, the out-of-domain point and answer; its output `(tree, com)` answered as
  the commitment `com` only;
* **open** (`openH`), on the input `i` (query `.inr (.inr i)`): `proveClaimWithH` at `op t com i`; its output the
  opening.

Each phase is replayed call by call as `replayOracle` does (`RepresentReplay.lean`: the next call's input, or the
output), its state the leaf digests and the phase (`APh`): the answers so far, or the phase's output. The game
(`adaptG`) starts the oracle on the leaf digests, drives it until it shows the commitment (`driveA`, at most `Q₁`
calls), runs `mid` on it, hands the oracle the input, drives it until the opening (at most `Q₂ i` calls) and runs
`post`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Tree levelsWithHash leafDigestsWithHash stackWordFast)
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient E2ECompleteness.Pcs
open scoped ENNReal

noncomputable section

/-! ## A two-phase replay oracle -/

section TwoPhase

/-- **The phase** of the two-phase replay oracle: not started; the first phase's answers so far; its output `a`
(waiting for the input); the second phase's answers so far, on the input `i`; its output `o`. -/
inductive APh (A I Out : Type) where
  | idle
  | commit (h : List KeccakState)
  | asked (a : A)
  | opening (a : A) (i : I) (h : List KeccakState)
  | done (a : A) (i : I) (o : Out)

variable {Ω A I P Out : Type} {N : ℕ}

/-- The oracle's queries: start on leaf digests, the answer to the last call, the second phase's input. -/
abbrev ADQ (N : ℕ) (I : Type) : Type := (Fin N → Digest) ⊕ (KeccakState ⊕ I)

/-- The oracle's answers: the next call's input, the first phase's public output, the second phase's output. -/
abbrev ADA (P Out : Type) : Type := KeccakState ⊕ (P ⊕ Out)

/-- The oracle's state: the leaf digests it was started with, and the phase. -/
abbrev ADS (N : ℕ) (A I Out : Type) : Type := (Fin N → Digest) × APh A I Out

/-- The game's oracles with the two-phase oracle. -/
abbrev ASpec (N : ℕ) (I P Out : Type) := GSpec KeccakState (ADQ N I) (ADA P Out)

/-- **One replay step** of a computation `c` over `π` (the computation after the answers so far): its next call
`x` (answer `.inl x`, state `run`), or its output `b` (answer `.inr (g b)`, state `stop b`). -/
def rstep {β R DS : Type} (c : OracleComp (KeccakState →ₒ KeccakState) β) (g : β → R) (run : DS)
    (stop : β → DS) : (KeccakState ⊕ R) × DS :=
  match head c with
  | .inl x => (.inl x, run)
  | .inr b => (.inr (g b), stop b)

/-- **The two-phase step** at the secret `ω`: the first phase `c₁` (its public part `pub`), the second `c₂` on the
first's output and the input. A query out of turn is answered `default`, the state kept. -/
def astep (c₁ : Ω → (Fin N → Digest) → OracleComp (KeccakState →ₒ KeccakState) A) (pub : A → P)
    (c₂ : Ω → (Fin N → Digest) → A → I → OracleComp (KeccakState →ₒ KeccakState) Out) (ω : Ω) :
    ADS N A I Out → ADQ N I → ADA P Out × ADS N A I Out := fun s q ↦
  match q with
  | .inl dg => rstep (c₁ ω dg) (fun a ↦ .inl (pub a)) (dg, .commit []) fun a ↦ (dg, .asked a)
  | .inr (.inl y) =>
    match s with
    | (dg, .commit h) =>
      rstep (advance (c₁ ω dg) (h ++ [y])) (fun a ↦ .inl (pub a)) (dg, .commit (h ++ [y])) fun a ↦ (dg, .asked a)
    | (dg, .opening a i h) =>
      rstep (advance (c₂ ω dg a i) (h ++ [y])) .inr (dg, .opening a i (h ++ [y])) fun o ↦ (dg, .done a i o)
    | s => (.inl default, s)
  | .inr (.inr i) =>
    match s with
    | (dg, .asked a) => rstep (c₂ ω dg a i) .inr (dg, .opening a i []) fun o ↦ (dg, .done a i o)
    | s => (.inl default, s)

/-- **The two-phase replay oracle**: `astep`; the leaves revealed once the second phase has output (`rev i o`). -/
def adaptOracle (c₁ : Ω → (Fin N → Digest) → OracleComp (KeccakState →ₒ KeccakState) A) (pub : A → P)
    (c₂ : Ω → (Fin N → Digest) → A → I → OracleComp (KeccakState →ₒ KeccakState) Out)
    (rev : I → Out → Finset (Fin N)) : DataOracle Ω (ADS N A I Out) (ADQ N I) (ADA P Out) N where
  step ω s q := astep c₁ pub c₂ ω s q
  revealed s := match s.2 with
    | .done _ i o => rev i o
    | _ => ∅

/-- The oracle's start state: nothing started. -/
def as₀ : ADS N A I Out := (fun _ ↦ default, .idle)

/-- A query of the two-phase oracle. -/
def adataQ (q : ADQ N I) : OracleComp (ASpec N I P Out) (ADA P Out) :=
  liftM ((ASpec N I P Out).query (.inr q))

/-- **Driving the oracle** at most `k` calls: call `π` where it says, hand it the answer; its public output or
output when it shows one, `none` if out of calls. -/
def driveA : ℕ → ADA P Out → OracleComp (ASpec N I P Out) (Option (P ⊕ Out))
  | _, .inr r => pure (some r)
  | 0, .inl _ => pure none
  | k + 1, .inl x => do
    let y ← fwd x
    let a ← adataQ (N := N) (I := I) (.inr (.inl y))
    driveA k a

/-- **The adaptive game**: start the oracle on the leaf digests, drive it to the first phase's public output `com`
(at most `Q₁` calls), the environment's `mid com` (a verdict, or its state and the input `i`), hand the oracle `i`,
drive it to the output `o` (at most `Q₂ i` calls), the environment's `post st o`. `false` if the oracle runs out of
calls or answers out of turn. -/
def adaptG {σ : Type} (Q₁ : ℕ) (Q₂ : I → ℕ) (mid : P → OracleComp RandomPermutationOracles (Bool ⊕ (σ × I)))
    (post : σ → Out → OracleComp RandomPermutationOracles Bool) (dg : Fin N → Digest) :
    OracleComp (ASpec N I P Out) Bool := do
  let a ← adataQ (P := P) (Out := Out) (.inl dg)
  let r ← driveA (N := N) (I := I) Q₁ a
  match r with
  | some (.inl com) => do
    let e ← liftComp (mid com) (ASpec N I P Out)
    match e with
    | .inl b => pure b
    | .inr (st, i) => do
      let a ← adataQ (N := N) (P := P) (Out := Out) (.inr (.inr i))
      let r ← driveA (N := N) (I := I) (Q₂ i) a
      match r with
      | some (.inr o) => liftComp (post st o) (ASpec N I P Out)
      | _ => pure false
  | _ => pure false

end TwoPhase

/-! ## The honest prover's two phases -/

variable (L : Layout)

/-- **The commitment after level 0's leaf digests** `arr`, Keccak-256 a call: the levels above the leaves, the
out-of-domain point, the commitment (`commitmentWithH` after the leaves). -/
def commitH (t : Table L.n) (arr : Array Digest) : OracleComp KeccakCalls (Tree × Commitment) := do
  let levels ← levelsWithHash callKeccak256 (L.n - laneFold + logInvRate) arr
  let tree : Tree := ⟨L.n - laneFold + logInvRate, stackWordFast L.n logInvRate t.toArray, levels.toArray⟩
  let z ← oodPointWithH callKeccak256 L.n tree.root
  pure (tree, ⟨tree.root, tableEval t.toArray z⟩)

/-- **The opening** of the claim `claim` on the commitment `c` with the tree `tree`, Keccak-256 and Keccak-f[1600]
calls (`proveClaimWithH`, `nonceFuel` nonces). -/
def openH (t : Table L.n) (tree : Tree) (c : Commitment) (claim : Claim) :
    OracleComp KeccakCalls (Option Compile.Proof) :=
  proveClaimWithH callKeccak256 callKeccakF1600 nonceFuel tree t.toArray c claim

/-- The first phase over `π`: `commitH` on the leaf digests `dg`. -/
def commitP (t : Table L.n) (dg : Fin (nLeaves L) → Digest) :
    OracleComp (KeccakState →ₒ KeccakState) (Tree × Commitment) :=
  simulateQ implP (commitH L t (Array.ofFn dg))

/-- The second phase over `π`: `openH` at the commitment and claim `op t com i`. -/
def openP {I : Type} (op : Table L.n → Commitment → I → Commitment × Claim) (t : Table L.n)
    (a : Tree × Commitment) (i : I) : OracleComp (KeccakState →ₒ KeccakState) (Option Compile.Proof) :=
  simulateQ implP (openH L t a.1 (op t a.2 i).1 (op t a.2 i).2)

/-- **The adaptive table game** of the environment `mid`, `post` (the opening's input `I`, opened as `op`; the
leaves an output reveals `rev`): the two-phase replay of the honest prover on the table, driven at most `Q₁` calls to
the commitment and `Q₂ i` to the opening. Its claim point and distinguisher are dummies. -/
def adaptTGame {I σ : Type} (op : Table L.n → Commitment → I → Commitment × Claim)
    (rev : I → Option Compile.Proof → Finset (Fin (nLeaves L))) (Q₁ : ℕ) (Q₂ : I → ℕ)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × I)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) : TGame L where
  DS := ADS (nLeaves L) (Tree × Commitment) I (Option Compile.Proof)
  DQ := ADQ (nLeaves L) I
  DA := ADA Commitment (Option Compile.Proof)
  decDS := Classical.decEq _
  decDA := Classical.decEq _
  step _ t := (adaptOracle (Ω := Unit) (fun _ ↦ commitP L t) Prod.snd (fun _ _ a i ↦ openP L op t a i) rev).step ()
  revealed _ := (adaptOracle (Ω := Unit) (fun _ ↦ commitP L 0) Prod.snd (fun _ _ a i ↦ openP L op 0 a i) rev).revealed
  d₀ := as₀
  G _ _ dg := adaptG Q₁ Q₂ mid post dg

/-- **The real adaptive experiment** from the permutation's edges `E₀`: the mask uniform (`sampleMask`), the table
committed (`commitmentWith`), the environment's `mid` on the commitment, the honest opening (`proveClaimWith`) of
`op t com i`, the environment's `post`, all against the lazily sampled permutation. -/
def adaptOpenExp {I σ : Type} (op : Table L.n → Commitment → I → Commitment × Claim) (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × I)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (E₀ : PermutationEdges KeccakState) : ProbComp Bool :=
  (simulateQ lazyRandomPermutationOracles (do
    let r ← L.sampleMask
    let table := (L.table D r).toArray
    let (tree, com) ← commitmentWith queryPermutation L.n table
    let e ← mid com
    match e with
    | .inl b => pure b
    | .inr (st, i) => do
      let o ← proveClaimWith queryPermutation nonceFuel tree table (op (L.table D r) com i).1
        (op (L.table D r) com i).2
      post st o)).run' E₀

end

end V5zCore.PlainZkTable
