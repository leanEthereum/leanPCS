module

public import Pi1.Sound.Code.Prog

/-!
# π1-rec4's rounds

The rounds `Spec.Pi1.reduce` reads and draws, at a shape (`rounds`), in the Rust's order
(`crates/leanvm/univariate/src/verifier.rs`, `reduce` at `KECCAK_REC4`; `crates/leanvm/statement/src/flock_min.rs`):

| round | reads | draw |
|---|---|---|
| `C1`'s | the six row counts (4-byte integers), `C1`'s root, its out-of-domain answer | wide, 4: `c`, `β`, `γ`, Flock's `c'` |
| Flock's skip | the `2^3` coset values | one: `z` |
| the zerocheck's `logN − 3` rounds | two coefficients each | one each |
| `v_a, v_b` | `v_a`, `v_b` | one: `α` |
| the lincheck's 11 rounds | two coefficients each | one each |
| `C2`'s | the 64 slices, `C2`'s root, its out-of-domain answer | wide, 5: `t`, `f_0 … f_3` |
| the values at `t` | `valuesCount` scalars | wide, 4: `ρ`, `λ`, `f_4`, `f_5` |
| the batch's pair rounds | `⌊vars / 2⌋` rounds, eight coefficients each | narrow, one each |
| the batch's last round, `vars` odd | two coefficients | narrow, one |

then the tail: the three stacks' values at the batch's point. `logN = 17 + h_SHA3`; `vars` the largest stack's
variables (`batchVars`). Each count is a function of the shape: `tableReads` mirrors `tablePart`'s reads (the sent
values, then each flush's fingerprints that the sent values do not give).
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 Spec.KeccakVm LeanVM.Parameters LeanVM.Semantics UniSound

/-! ## The values' count -/

/-- Whether `linearise(tuple, weights, sent)` leaves a term in an unsent column: a monomial of nonzero coefficient
with one variable unsent, or two of which exactly one is sent (`linearise`, `Spec/Pi1/Verifier.lean`; `weights`
has `nWeights` entries). -/
def leavesTerms (tuple : List Form) (sent : Nat → Bool) (nWeights : Nat) : Bool :=
  (tuple.take nWeights).any fun form ↦ form.terms.any fun (monomial, coefficient) ↦
    coefficient != 0 && match monomial with
      | [i] => !sent i
      | [i, j] => (sent i && !sent j) || (!sent i && sent j)
      | _ => false

/-- The bus's weights: `eq_kernel` of the four powers of `α`'s `c`. -/
def nWeights : Nat := 16

/-- **The scalars `tablePart` reads**: the sent values, then for each flush its pull fingerprint if the sent values
do not give it, and its push fingerprint if the difference's terms do not vanish. -/
def tableReads (t : Table) : Nat :=
  let sent := fun c ↦ (sentColumns t).contains c
  (sentColumns t).length + ((t.flushes.pull.zip t.flushes.push).map fun (pulled, pushed) ↦
    (if leavesTerms pulled sent nWeights then 1 else 0) +
      if leavesTerms (flushDifference pushed pulled) sent nWeights then 1 else 0).sum

/-- **The values at `t`**: the tables' reads, the memory's three (final count, address, pull), the bytecode's two
(final count, pull), the heap's value, the constraint quotient's value. -/
def valuesCount : Nat := (tables.map tableReads).sum + 7

/-! ## The batch's variables -/

/-- **Each used heap block's leaf-quotient chunks** (`reduce`'s `leaf_chunks`): the memory's and the bytecode's
`degree(2 (n − 1), n) + 1` coefficients, a table's `table_leaf_count`, `n = 2^r`. -/
def leafChunksOf (shape : Shape) : List (Nat × List Nat) :=
  shape.heap.blocks.zipIdx.filterMap fun (block, index) ↦
    match block.leaves with
    | .unused => none
    | .memory => some (index, chunks (degree (2 * (2 ^ block.r - 1)) (2 ^ block.r) + 1))
    | .bytecode => some (index, chunks (degree (2 * (2 ^ block.r - 1)) (2 ^ block.r) + 1))
    | .table tIdx => some (index, chunks (tableLeafCount (tables.getD tIdx default) block.r))

/-- **`C2`'s columns** as `reduce` lays them out at a shape. -/
def c2ColumnsOf (shape : Shape) : List (Column × Nat × Bool) :=
  c2Columns shape.heap.h (chunks (constraintCount shape)) (leafChunksOf shape)

/-- **`C2`'s stack variables** at a shape. -/
def c2Vars (shape : Shape) : Nat := (StackLayout.new (c2ColumnsOf shape)).vars

/-- **The batch's variables**: the largest stack's (`batch`'s `vars`), `C2`'s layout at the shape's chunks. -/
def batchVars (shape : Shape) : Nat := (stackLayouts shape (c2ColumnsOf shape)).foldl (fun m (_, l) ↦ max m l.vars) 0

/-! ## The rounds -/

/-- `q_flock`'s variables: `KECCAK_R1CS_LOG_SIZE` and `SHA3`'s height. -/
def flockLogN (shape : Shape) : Nat := keccakR1csLogSize + shape.heights.getD opSha3 0

/-- The zerocheck's rounds: the seven fixed coordinates and the drawn ones. -/
def zerocheckRounds (shape : Shape) : Nat := nFixedChallenges + (flockLogN shape - skip - nFixedChallenges)

/-- **The batch's rounds** (`sumcheck_pairs_drawn(…, 2, vars, true)`): `⌊vars / 2⌋` pair rounds of eight
coefficients, then, `vars` odd, one round of two. -/
def batchRounds (vars : Nat) : List Compose.RoundSpec :=
  List.replicate (vars / 2) ⟨false, 8, 0⟩ ++ if vars % 2 = 1 then [⟨false, 2, 0⟩] else []

/-- **Flock's rounds** (`verify_walked` up to its slices): the skip's `2^3` coset values, the zerocheck's rounds of two
coefficients, `v_a, v_b` (then `α`), the lincheck's rounds of two coefficients; one challenge each. -/
def flockRounds (shape : Shape) : List Compose.RoundSpec :=
  [⟨false, 2 ^ skip, 0⟩] ++ List.replicate (zerocheckRounds shape) ⟨false, 2, 0⟩ ++ [⟨false, 2, 0⟩] ++
    List.replicate lincheckRounds ⟨false, 2, 0⟩

/-- **π1-rec4's rounds at a shape**: `C1`'s (the row counts and the out-of-domain answer; four challenges), Flock's,
`C2`'s (the 64 slices and the out-of-domain answer; five), the values at `t` (four), the batch's. -/
def rounds (shape : Shape) : List Compose.RoundSpec :=
  [⟨true, shape.heights.length + 1, 3⟩] ++ flockRounds shape ++ [⟨true, Spec.Pi1.kBits + 1, 4⟩, ⟨false, valuesCount, 3⟩] ++
    batchRounds (batchVars shape)

/-- The index of `C2`'s round. -/
def c2Round (shape : Shape) : Nat := 1 + (flockRounds shape).length

/-- **π1-rec4's layout**: `C1`'s round starts with the row counts, `C2`'s reads the slices before its root; the
rounds of `C1`, `C2` and the values draw wide, Flock's plain, the batch's narrow. -/
def layout (shape : Shape) : Layout where
  ints j := if j = 0 then shape.heights.length else 0
  pre j := if j = c2Round shape then Spec.Pi1.kBits else 0
  draw j :=
    if j = 0 then .wide 4
    else if j < c2Round shape then .plain
    else if j = c2Round shape then .wide 5
    else if j = c2Round shape + 1 then .wide 4
    else .narrow

/-- The tail: the three stacks' values at the batch's point. -/
def tailCount : Nat := 3

/-- **The stream's length** the rounds and the tail read: a valid proof's. -/
def streamBytes (shape : Shape) : Nat :=
  ((rounds shape).zipIdx.map fun (s, j) ↦ (layout shape).roundBytes j s).sum + 24 * tailCount

/-- **The draws** of the rounds (the verifier's Keccak-256 calls but the seed's and the IV's). -/
def drawCount (shape : Shape) : Nat := (rounds shape).length

end Pi1.Sound.Code

end
