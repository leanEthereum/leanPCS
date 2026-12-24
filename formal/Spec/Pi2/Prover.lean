module

public import Spec.Pi2.Contract
public import Spec.Schemes.LeanPcsProver
public import Spec.Membership.Domain

/-!
# π2v10: the honest prover

`crates/leanvm/rec/src/pi2/prover.rs` (`Setup::new`, `prove`, `open`), `crates/membership/quotient/src/ntt.rs`
(`coefficients_cols_of`, `subset_sums`) and `crates/leanvm/rec/src/circuit/plan.rs`: the
setup's committed words, the honest prover, and where π2's witness holds π1's stream. For completeness and for the
recursion's extractor.

What is marked `STUB(WP-…)` is a placeholder, which the named work package replaces by the transcription of the Rust,
keeping the name.
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Parameters LeanVM.Semantics

/-- **Novel to `B` coefficients** (`ntt::subset_sums` on `2^m` words): `b_k = Σ_(j ⊆ k) a_j`, one variable at a time. -/
def subsetSums (m : Nat) (a : Array K) : Array K :=
  (List.range m).foldl (fun a l ↦ Array.ofFn (n := a.size) fun p ↦
    if p.val.testBit l then a.getD p.val 0 + a.getD (p.val - 2 ^ l) 0 else a.getD p.val 0) a

/-- **The setup's committed words** of a circuit (`Setup::new`): `σ`'s values on `V_m`, the points `ω_(σ(i))`; their
novel-basis coefficients (`ntt::coefficients_cols_of` at offset `0`, `Spec.Membership.coefficients`); their `B`
coefficients (`subsetSums`), `2^m` words, the stack's leading ones (zero past them). -/
def setupWords (c : Circuit) : Vector K (2 ^ c.setupShape.n) :=
  let values : Array K := Array.ofFn (n := 2 ^ c.logN) fun i ↦ point (c.sigma.getD i.val 0)
  let words := subsetSums c.logN (Membership.coefficients c.logN 0 values)
  Vector.ofFn fun i ↦ words.getD i.val 0

/-- **Position `i`'s value of a committed table** of `2^m` words: the words are the coefficients of the witness
polynomial `w` in the novel basis on `V_m` (`prover.rs`), so `w(ω_i) = Σ_k words[k] Π_(l<m) (bit l of k ? S^l(ω_i) :
1 + S^l(ω_i))`, `S^l(ω_i) = ω_(i >> l)` on the Cantor basis (the multilinear extension of the words at `ω_i`'s
digits). -/
def positionValue (m : Nat) (words : List K) (i : Nat) : K :=
  (List.range (2 ^ m)).foldl (fun acc k ↦ acc + words.getD k 0 *
    (List.range m).foldl (fun p l ↦ p * (if k.testBit l then point (i >>> l) else 1 + point (i >>> l))) 1) 0

/-- **The positions' values** `w(ω_0), …, w(ω_(2^m − 1))` of a committed table of `2^m` words. -/
def positionValues (m : Nat) (words : List K) : List K := (List.range (2 ^ m)).map (positionValue m words)

/-- **Where π2's witness holds a byte of π1's stream** (the words `circuit::plan` gives from the stream, read back): a
hashed byte's eight free bits, low bit first, each the position of a word `0` or `1`; a byte of a read never hashed,
the position of its limb (a big-endian 64-bit word) and the byte's index in it; or no position (a zero byte). -/
inductive StreamCell where
  | bits (positions : List Nat)
  | limb (position index : Nat)
  | zero
  deriving Inhabited, DecidableEq

/-- The byte of eight bits, low bit first. -/
def byteOfBits (bit : Nat → Bool) : UInt8 :=
  UInt8.ofNat ((List.range 8).foldl (fun acc j ↦ acc + if bit j then 2 ^ j else 0) 0)

/-- A stream byte from the positions' values (position `i`'s `values[i]`, zero past the end). -/
def StreamCell.byte (words : List K) : StreamCell → UInt8
  | .bits positions => byteOfBits fun j ↦ words.getD (positions.getD j 0) 0 != 0
  | .limb position index => ((words.getD position 0).lane >>> (8 * (7 - index)).toUInt64).toUInt8
  | .zero => 0

/-- **π1's stream as π2's witness holds it**, at the cells of a circuit's plan (`StreamCell`): for the recursion's
extractor, which reads it from the words extracted under `W`'s commitment. -/
def pi1StreamOf (cells : List StreamCell) (words : List K) : Bytes := cells.map (·.byte words)

/-- **A proof**: the transcript (π1's claim hashes, then π2's stream), and each own claim's bytes with its opening. -/
structure Proof where
  transcript : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-- **The honest prover** of an instance over `π` (`prover::prove`, `prover::open`), on π1's public input, stream and
claims: its Fiat–Shamir and its claims' hashes through `π`. STUB(WP-RC): a placeholder that proves nothing; the
transcription of `crates/leanvm/rec/src/pi2/prover.rs` (the witness by the compiler, `Q` by the linear copy argument,
the block fold's round, leanPCS's commitments and openings by `Spec.Schemes.LeanPcsProver`) is WP-RC's. (WP0's
signature took the fold; the prover needs the instance, as the verifier.) -/
def proveWith {m : Type → Type} [Monad m] (_π : KeccakState → m KeccakState) (_inst : Instance)
    (_publicInput _pi1Stream : Bytes) (_pi1Claims : List Bytes) : m (Option Proof) :=
  pure none

/-- The honest prover of a fold at the deployment, at the deployed chain. STUB(WP-RC) -/
def prove (fold : Fold) (publicInput pi1Stream : Bytes) (pi1Claims : List Bytes) : Option Proof :=
  Id.run (proveWith keccakPerm (referenceInstance fold) publicInput pi1Stream pi1Claims)

end Spec.Pi2

end
