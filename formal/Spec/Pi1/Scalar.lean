module

public import Spec.Bytes

/-!
# π1: what the verifier computes on

`crates/leanvm/statement/src/scalar.rs` (`Scalar`), `transcript.rs` (`Channel`) and `multilinear.rs`.

The Rust verifier is generic over the scalar it computes on: on `E` with the Keccak-256 chain it is π1's verifier,
on the recorder's symbol (`evm::record::Sym`) it records the graph π2's circuit is compiled from. The recorder's
symbol creates a node at each operation, in the order the operations run, folding constants. So that both readings
are one definition here too, the verifier is written once against `Channel S M`: every operation on a scalar and
every read and draw of the channel is an action of the monad `M`, run in the order the Rust runs it. On `E`
(`Transcript.lean`) the arithmetic is pure; on the recorder (`Record.lean`) it appends nodes.

The helpers below are the Rust's default methods and `multilinear.rs`'s functions, step for step: which constants
they create and in which order is part of the recorded graph.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters

/-- Why the verifier stops before its checks (`VerifierError`'s `StreamExhausted`, `StreamNotConsumed`,
`InvalidShape`). Every identity it requires is collected instead (`Channel.requireZero`), as the contract checks
them: the verdict is that every collected value is zero. -/
inductive Error where
  | streamExhausted
  | streamNotConsumed
  | invalidShape
  deriving DecidableEq, Repr, Inhabited

/-- **The verifier's machine**: `Scalar`'s operations and `Channel`'s reads and draws, as actions of `M`.

* `const`, `add`, `mul`: `Scalar::constant`, `+`, `*`;
* `bits v shift width`: `Scalar::bits`, `(v >> shift) mod 2^width` of an integer held in a scalar's low limb;
* `ringWeight point onePlusR map`: `Scalar::ring_weight` (`ring_tower::weight_at`);
* `same`: `PartialEq` (on `E` equality, on the recorder's symbol the node's index);
* `nextScalar`, `nextRoot`, `nextInteger`: the stream's 24-byte scalar, 40-byte root (two scalars) and packed integer;
* `sample`, `sampleNarrow`, `sampleWide`: a challenge, a narrow one, a wide draw;
* `requireZero`: an identity the verifier requires; `reject`: an error before the checks. -/
class Channel (S : Type) (M : Type → Type) where
  const : E → M S
  add : S → S → M S
  mul : S → S → M S
  bits : S → Nat → Nat → M S
  ringWeight : List S → List S → List S → M S
  same : S → S → Bool
  nextScalar : M S
  nextRoot : M (S × S)
  nextInteger : Nat → M S
  sample : M S
  sampleNarrow : M S
  sampleWide : Nat → M (List S)
  requireZero : S → M Unit
  reject : {α : Type} → Error → M α

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Channel

/-- `S::zero()`. -/
def zero : M S := const 0

/-- `S::one()`. -/
def one : M S := const 1

/-- `Scalar::square`: `self * self`. -/
def square (a : S) : M S := mul a a

/-- `x` squared `k` times. -/
def squareN (a : S) : Nat → M S
  | 0 => pure a
  | k + 1 => do squareN (← square a) k

/-- The loop of `Scalar::pow`: while `n ≠ 0`, multiply `out` by `base` at a set bit, then square `base` (also after
the last bit). `fuel` bounds the loop: `n`'s bit length suffices. -/
def powLoop : Nat → S → S → Nat → M S
  | 0, _, out, _ => pure out
  | fuel + 1, base, out, n =>
    if n = 0 then pure out
    else do
      let out ← if n % 2 = 1 then mul out base else pure out
      let base ← square base
      powLoop fuel base out (n / 2)

/-- `Scalar::pow`: square and multiply, low bit first, from `S::one()`. -/
def pow (a : S) (n : Nat) : M S := do powLoop (n + 1) a (← one) n

/-- `S::sum` of values already computed: from `S::zero()`, one addition each. -/
def sumList (values : List S) : M S := do values.foldlM add (← zero)

/-- `S::sum` of a lazy map: from `S::zero()`, each value computed just before it is added. -/
def sumMap {α : Type} (items : List α) (f : α → M S) : M S := do
  items.foldlM (fun acc x ↦ do add acc (← f x)) (← zero)

/-- `powers(base, count)`: `1, base, base², …`, `count` terms, from `S::one()`, one product a term (the last
product's value unused). -/
def powers (base : S) (count : Nat) : M (List S) := do
  let (out, _) ← (List.range count).foldlM (fun (out, power) _ ↦ do
    pure (out.push power, ← mul power base)) ((#[] : Array S), ← one)
  pure out.toList

/-- `squares(first, count)`: `first, first², first⁴, …`, `count` terms, no square past the last. -/
def squares (first : S) : Nat → M (List S)
  | 0 => pure []
  | count + 1 => do
    let (out, _) ← (List.range count).foldlM (fun (out, last) _ ↦ do
      let next ← square last
      pure (out.push next, next)) (#[first], first)
    pure out.toList

/-- One stage of `eq_kernel`: `out[2^k + i] = out[i] · r`, then `out[i] += out[2^k + i]`, for `i < 2^k`. -/
def eqKernelStage (out : Array S) (r : S) : M (Array S) := do
  let mut low' : Array S := #[]
  let mut high : Array S := #[]
  for v in out do
    let h ← mul v r
    high := high.push h
    low' := low'.push (← add v h)
  pure (low' ++ high)

/-- `eq_kernel(point)`: `eq(i, point)` for every index `i < 2^len`, low coordinate first. The Rust starts from
`2^len` copies of `S::zero()` and sets `out[0] = S::one()`. -/
def eqKernel (point : List S) : M (Array S) := do
  let _ ← (zero : M S)
  point.foldlM eqKernelStage #[← one]

/-- `eq_eval(left, right) = Π (1 + x + y)`. -/
def eqEval (left right : List S) : M S := do
  (left.zip right).foldlM (fun acc (x, y) ↦ do mul acc (← add (← add (← one) x) y)) (← one)

/-- `dot(left, right)`. -/
def dot (left right : List S) : M S := do
  (left.zip right).foldlM (fun acc (x, y) ↦ do add acc (← mul x y)) (← zero)

/-- `poly_eval(coefficients, point)`: Horner from the top, constant first, from `S::zero()`. -/
def polyEval (coefficients : List S) (point : S) : M S := do
  coefficients.reverse.foldlM (fun acc c ↦ do add (← mul acc point) c) (← zero)

/-- `next_scalars(count)`. -/
def nextScalars (count : Nat) : M (List S) := (List.range count).mapM fun _ ↦ nextScalar

/-- `samples(count)`. -/
def samples (count : Nat) : M (List S) := (List.range count).mapM fun _ ↦ sample

end Generic

/-! ## Constants and integers -/

/-- `GEN`: the generator `x`, limb `0`. -/
def gen : E := ⟨K.ofLane 2, 0, 0⟩

/-- `E::new(c0, c1, c2)`. -/
def eNew (c0 c1 c2 : UInt64) : E := ⟨K.ofLane c0, K.ofLane c1, K.ofLane c2⟩

/-- `E::new(c0, 0, 0)`. -/
def eK (c0 : UInt64) : E := eNew c0 0 0

/-- `gpow(i) = GEN^i` (`layout.rs`). -/
def gpow (i : Nat) : E := gen ^ i

/-- `Scalar::bits` on `E`: `(c0 >> shift) mod 2^width`, all of `c0` from bit `shift` at a width of `64` or more. -/
def eBits (x : E) (shift width : Nat) : E :=
  let mask : UInt64 := if width ≥ 64 then (0 : UInt64) - 1 else ((1 : UInt64) <<< width.toUInt64) - 1
  eK ((x.c0.lane >>> shift.toUInt64) &&& mask)

/-- `narrow(x)`: limb `2` cut to 32 bits (`transcript::narrow`). -/
def narrow (x : E) : E := ⟨x.c0, x.c1, K.ofLane (x.c2.lane &&& 0xFFFFFFFF)⟩

/-- `log2_ceil(v) = 64 − clz(v − 1)` (`multilinear.rs`), `0` at `0` and `1`. -/
def log2Ceil (v : Nat) : Nat := if v ≤ 1 then 0 else Nat.log2 (v - 1) + 1

/-- `u64::trailing_zeros`, `64` at zero. -/
def trailingZeros (n : Nat) : Nat :=
  if n = 0 then 64 else ((List.range 64).find? fun k ↦ n.testBit k).getD 64

end Spec.Pi1

end
