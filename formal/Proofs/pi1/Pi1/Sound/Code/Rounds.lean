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

open Spec Spec.Pi1 Spec.KeccakVm LeanVM.Parameters LeanVM.Semantics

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

/-- **The batch's variables**: the largest stack's (`batch`'s `vars`), `C2`'s layout at the shape's chunks. -/
def batchVars (shape : Shape) : Nat :=
  let h := shape.heap.h
  let constraintChunks := chunks (constraintCount shape)
  let leafChunks := shape.heap.blocks.zipIdx.filterMap fun (block, index) ↦
    match block.leaves with
    | .unused => none
    | .memory => some (index, chunks (degree (2 * (2 ^ block.r - 1)) (2 ^ block.r) + 1))
    | .bytecode => some (index, chunks (degree (2 * (2 ^ block.r - 1)) (2 ^ block.r) + 1))
    | .table tIdx => some (index, chunks (tableLeafCount (tables.getD tIdx default) block.r))
  (stackLayouts shape (c2Columns h constraintChunks leafChunks)).foldl (fun m (_, l) ↦ max m l.vars) 0

/-! ## The rounds -/

/-- `q_flock`'s variables: `KECCAK_R1CS_LOG_SIZE` and `SHA3`'s height. -/
def flockLogN (shape : Shape) : Nat := keccakR1csLogSize + shape.heights.getD opSha3 0

/-- The zerocheck's rounds: the seven fixed coordinates and the drawn ones. -/
def zerocheckRounds (shape : Shape) : Nat := nFixedChallenges + (flockLogN shape - skip - nFixedChallenges)

/-- A round of `n` scalars and one challenge. -/
def plainRound (n : Nat) : Round := ⟨0, n, false, 0, .plain⟩

/-- A round of `n` scalars and one narrow challenge. -/
def narrowRound (n : Nat) : Round := ⟨0, n, false, 0, .narrow⟩

/-- **Flock's rounds** (`verify_walked` up to its slices): the skip's, the zerocheck's, `v_a, v_b`'s, the
lincheck's. -/
def flockRounds (shape : Shape) : List Round :=
  [plainRound (2 ^ skip)] ++ List.replicate (zerocheckRounds shape) (plainRound 2) ++ [plainRound 2] ++
    List.replicate lincheckRounds (plainRound 2)

/-- **The batch's rounds** (`sumcheck_pairs_drawn(…, 2, vars, true)`). -/
def batchRounds (vars : Nat) : List Round :=
  List.replicate (vars / 2) (narrowRound 8) ++ if vars % 2 = 1 then [narrowRound 2] else []

/-- **π1-rec4's rounds at a shape.** -/
def rounds (shape : Shape) : List Round :=
  [⟨shape.heights.length, 0, true, 1, .wide 4⟩] ++ flockRounds shape ++
    [⟨0, kBits, true, 1, .wide 5⟩, ⟨0, valuesCount, false, 0, .wide 4⟩] ++ batchRounds (batchVars shape)

/-- The tail: the three stacks' values at the batch's point. -/
def tailCount : Nat := 3

/-- **The stream's length** the rounds and the tail read: a valid proof's. -/
def streamBytes (shape : Shape) : Nat := ((rounds shape).map Round.bytes).sum + 24 * tailCount

/-- **The draws** of the rounds (the verifier's Keccak-256 calls but the seed's and the IV's). -/
def drawCount (shape : Shape) : Nat := (rounds shape).length

end Pi1.Sound.Code

end
