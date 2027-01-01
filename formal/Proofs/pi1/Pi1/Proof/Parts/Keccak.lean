module

public import Spec.Pi1.Verifier
public import Pi1.Proof.Parts.Setup
public import Pi1.Rounds.Prob

/-!
# Soundness and completeness of the packed χ argument

π1's Keccak part (`Spec.Pi1.Keccak.verifyPacked`) as an interactive oracle proof. The prover commits the trace `c1`,
any words of `K`. The trace has the five columns `B(x)` of packed states of each table and the raw lanes, the input and
the output of each call. Then each message is a function of the challenges before it, the challenges are uniform over
`E`, and the last value is the trace commitment's true value at the point (its opening).

* **`KeccakSound`** says that if some call of the tables has an output lane that is not Keccak-f[1600] of its input
  lanes, the verifier accepts with probability at most `soundnessError / |E|`.
* **`KeccakComplete`** says that for any inputs there is a trace with these inputs and their Keccak-f[1600] as
  outputs, and messages that the verifier accepts at every challenge.

`soundnessError` charges each challenge the count of its bad values, `P − 1 + 39999` for `u, v` (a polynomial of
degree `P − 1` in `u` and `39999` in `v`), `1` for each fold's `λ`, `3` for each cubic round and for the `ξ` of each
table, and `2` for each slot round. At `P = 1024` packs in two tables (`10240` calls) it is `41,106`, so `2^-176.7`.
-/

@[expose] public section

namespace Pi1.Statement

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Finset
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Pi1 (slotVars)
open scoped ENNReal

/-- **The trace commitment's words.** The columns `B(x)` of each table (`Table.row`), then the raw lanes from word
`Packs.bWords`. -/
abbrev Trace := ℕ → K

/-- Lane `l < 50` of call `c` is an input lane for `l < 25`, the output lane `l − 25` else. -/
def rawLane (packs : Packs) (c1 : Trace) (l c : ℕ) : K :=
  c1 (packs.bWords + l * packs.calls + c)

/-- The input of call `c`, its lanes the raw words' bits. -/
def input (packs : Packs) (c1 : Trace) (c : ℕ) : KeccakState :=
  Vector.ofFn fun l : Fin 25 ↦ (rawLane packs c1 l c).lane

/-- The output of call `c`. -/
def output (packs : Packs) (c1 : Trace) (c : ℕ) : KeccakState :=
  Vector.ofFn fun l : Fin 25 ↦ (rawLane packs c1 (25 + l) c).lane

/-- **The trace commitment's value** at `r`, its multilinear extension, low coordinate first. -/
def traceValue (c1 : Trace) (r : List E) : E :=
  ∑ i ∈ range (2 ^ r.length), eqAt r i * ofK (c1 i)

/-- **The verifier accepts** the prover's messages at the challenges `draws`. Message `i` is the prover's answer to
the challenges before it, and the last value is the trace commitment's true value at the point. -/
def accepts (packs : Packs) (c1 : Trace) (prover : List E → List E) (draws : List E) : Prop :=
  verifyPacked packs (fun i ↦ prover (draws.take i)) draws (traceValue c1 (point packs draws)) = true

/-- **The soundness error's numerator** charges `P − 1 + 39999` for `u, v`, `1` for each fold, `3` for each cubic
round and for the cover of each table, `2` for each slot round. -/
def soundnessError (packs : Packs) : ℕ :=
  packs.count - 1 + 39999 + folds.length + 3 * packs.rowVars + 3 * packs.tables.length + 2 * slotVars

/-- **The packed χ argument is sound.** If the output of a call of the tables is not Keccak-f[1600] of its input, then,
whatever the prover's messages, the verifier accepts with probability at most `soundnessError / |E|`. The packs have
an overflow table only at a log of at least `3`: at `log = 0` both tables have `13` row variables and the overflow
table's calls have no raw lanes of their own. -/
def KeccakSound : Prop :=
  ∀ (packs : Packs) (c1 : Trace) (prover : List E → List E), (packs.overflow → 3 ≤ packs.log) →
    (∃ c < packs.tableCalls, output packs c1 c ≠ keccakF1600 (input packs c1 c)) →
      Pr{let draws ← Pi1.Rounds.draws E packs.challenges}[accepts packs c1 prover draws] ≤
        soundnessError packs / (Fintype.card E : ℝ≥0∞)

/-- **The packed χ argument is complete.** For any inputs there is a trace whose calls of the tables have these inputs
and their Keccak-f[1600] as outputs, and messages that the verifier accepts at every challenge. The packs have an
overflow table only at a log of at least `3`: at `log = 0` the overflow table's call `16` reads the raw word of lane `1`
of call `0`. -/
def KeccakComplete : Prop :=
  ∀ (packs : Packs), (packs.overflow → 3 ≤ packs.log) → ∀ (inputs : ℕ → KeccakState), ∃ c1 : Trace,
    (∀ c < packs.tableCalls, input packs c1 c = inputs c ∧ output packs c1 c = keccakF1600 (inputs c)) ∧
      ∃ prover : List E → List E,
        ∀ draws : List E, draws.length = packs.challenges → accepts packs c1 prover draws

end Pi1.Statement

end
