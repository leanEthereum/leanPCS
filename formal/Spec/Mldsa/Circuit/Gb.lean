module

public import Spec.Membership.Circuit
public import Std.Data.HashMap

/-!
# ML-DSA-87's circuit: the gadgets

`crates/mldsa/circuit/src/gadgets.rs` (`Gb`, `Int`, `gexp`, `ORDER`, `INT_BOUND`): rows of membership's gate
`V = Y + C + X·C` over `K = GF(2^64)` (`Spec.Membership.Src`, `Row`), built one gadget at a time in the Rust's order,
since the order of the rows is the circuit.

**Rows only.** The Rust builds each row with its value, so that one pass makes the circuit and the witness. The
rows do not depend on the witness (`crates/mldsa/circuit/tests/circuit.rs`): what a gadget emits depends only on the
sources it is given (constants folded by matching on them) and on the exponent integers' bounds, never on a value.
So this transcription keeps the rows and leaves the values out: `bits_of(v, n)` is `bits n`, `int_bits(v, n)` is
`intBits n`, a free cell is `free`, and an exponent integer is its cell and its bounds (`ExpInt`, the Rust's `Int`
without `val`).

**The state** (`Gb`): the rows from row `8` on (the anchors come at `finish`), the bit rows, the equalities asserted,
the constants built (`konst`'s cache, keyed by the constant's word) and the squares built of a cell (`squares`'s
cache, keyed by the cell's row). `ok` records the Rust's assertions that do not depend on a value (the bounds of every
exponent integer within `2^62`, a scaled or reduced integer nonnegative, `gt_const`'s constant within its bits,
`squares` of a row, `int_from_bits`' lengths, `shake256`'s lengths): it stays `true` exactly when the Rust's
recording pass would not panic on them.

**The gadgets**, each a definition, as the Rust's methods: `row`, `bit`, `bits`, `free`, `assertEq`; on bits `not`,
`xor`, `mul` (AND), `sqr`, `or`, `andn` (`b ∧ ¬a`), `mux`, `chi`, `gt`, `gtConst`, `any`, `pack`; the constants
`konst` (Horner's rule on `1` and `3`); the exponent integers `intFromBits`, `intBits`, `add`, `addConst`, `squares`,
`scale`, `assertIntEq`, `reduceScaled`, `reduce`, `subLazy`.
-/

@[expose] public section

namespace Spec.Mldsa.Circuit

open Spec.Field Spec.Membership

/-- `ORDER`: `N = 2^64 − 1`, the order of `g` in `K^×`. -/
def order : Int := 2 ^ 64 - 1

/-- `INT_BOUND`: every exponent integer's bounds stay strictly within `±2^62`. -/
def intBound : Int := 2 ^ 62

/-- `gexp`: `g^e`, `e` any integer, reduced mod `N`. -/
def gexp (e : Int) : K := g ^ (Int.emod e order).toNat

/-- `63 − c.leading_zeros()` for a 64-bit `c > 0`: the index of its top bit. -/
def topBit (c : Nat) : Nat := Nat.log2 c

/-- `128 − k.leading_zeros()` for an `i128` `k`: its bit length (`0` at `0`, `128` when negative). -/
def bitLen (k : Int) : Nat := if k < 0 then 128 else if k = 0 then 0 else Nat.log2 k.toNat + 1

/-- An exponent integer (`Int`): an integer `v` held as the cell `g^v`, with bounds `lo ≤ v ≤ hi` that every
satisfying assignment keeps; its value is the witness's and left out. -/
structure ExpInt where
  cell : Src
  lo : Int
  hi : Int
  deriving Inhabited

/-- The builder's state (`Gb`, recording): the rows from row `8` on, the bit rows (their indices), the equalities
asserted, `konst`'s cache, `squares`'s cache, and whether every value-free assertion held. -/
structure Gb where
  rows : Array Row
  bitRows : Array Nat
  equal : Array (Src × Src)
  consts : Std.HashMap UInt64 Src
  squareCache : Std.HashMap Nat (Array Src)
  ok : Bool

/-- `Gb::new(true)`: no row yet (the anchors, rows `0 … 7`, come at `finish`). -/
def Gb.new : Gb := ⟨#[], #[], #[], {}, {}, true⟩

/-- Building with the gadgets. -/
abbrev GbM := StateM Gb

namespace Gb

/-- `len`: the rows so far, the anchors included; the next row's index. -/
def next : GbM Nat := do return publicRows + (← get).rows.size

/-- A value-free assertion of the Rust: when it fails, `ok` is cleared (the Rust panics). -/
def require (b : Bool) : GbM Unit :=
  unless b do modify fun g ↦ { g with ok := false }

/-- `push`: a row; what reads its output. -/
def row (x y c : Src) : GbM Src :=
  modifyGet fun g ↦ (.row (publicRows + g.rows.size), { g with rows := g.rows.push ⟨x, y, c⟩ })

/-- `bit`: a free bit, its row reading its own output three times. -/
def bit : GbM Src := do
  let at_ ← next
  modify fun g ↦ { g with bitRows := g.bitRows.push at_ }
  row (.row at_) (.row at_) (.row at_)

/-- `bits_of(v, n)`: `n` free bits, low first. -/
def bits (n : Nat) : GbM (Array Src) := do
  let mut out := #[]
  for _ in [0:n] do
    out := out.push (← bit)
  return out

/-- `free`: a free cell `(0, self, 0)`, which some assertion must pin. -/
def free : GbM Src := do
  let at_ ← next
  row .zero (.row at_) .zero

/-- `assert_eq`: `a = b`, recorded for the wiring. -/
def assertEq (a b : Src) : GbM Unit :=
  modify fun g ↦ { g with equal := g.equal.push (a, b) }

/-! ## Bits and words -/

/-- `not`: `(0, 1, a)`, constants folded. -/
def not : Src → GbM Src
  | .zero => pure .one
  | .one => pure .zero
  | a => row .zero .one a

/-- `xor`: `(0, a, b)`, constants and equal sources folded. -/
def xor : Src → Src → GbM Src
  | .zero, v => pure v
  | v, .zero => pure v
  | .one, v => not v
  | v, .one => not v
  | a, b => if a = b then pure .zero else row .zero a b

/-- `mul`: `a · b`, AND on bits, `(a, b, b)`. -/
def mul : Src → Src → GbM Src
  | .zero, _ => pure .zero
  | _, .zero => pure .zero
  | .one, v => pure v
  | v, .one => pure v
  | a, b => row a b b

/-- `sqr`: `a²`, `(a, a, a)`. -/
def sqr : Src → GbM Src
  | .zero => pure .zero
  | .one => pure .one
  | a => row a a a

/-- `or`: `a + b + a·b`, OR on bits, `(a, a, b)`. -/
def or : Src → Src → GbM Src
  | .zero, v => pure v
  | v, .zero => pure v
  | .one, _ => pure .one
  | _, .one => pure .one
  | a, b => row a a b

/-- `andn`: `b ∧ ¬a`, `(a, 0, b)`. -/
def andn : Src → Src → GbM Src
  | _, .zero => pure .zero
  | .one, _ => pure .zero
  | .zero, v => pure v
  | v, .one => not v
  | a, b => row a .zero b

/-- `mux`: `s ? x1 : x0` over `K`, two rows: `d = x0 ⊕ x1`, then `(s, x1, d)`. -/
def mux (s x0 x1 : Src) : GbM Src :=
  if x0 = x1 then pure x0
  else match s with
    | .zero => pure x0
    | .one => pure x1
    | _ => do
      let d ← xor x0 x1
      row s x1 d

/-- `chi`: Keccak's χ, `a ⊕ (¬b ∧ c)`, one row `(b, a, c)` unless a constant makes it cheaper. -/
def chi (a : Src) : Src → Src → GbM Src
  | .one, _ => pure a
  | _, .zero => pure a
  | .zero, c => xor a c
  | b, .one => do xor a (← not b)
  | b, c => row b a c

/-- `gt`: `x > y` on bit vectors of one length, low bit first (pairs past the shorter one ignored): per bit
`e = a ⊕ b`, `gt ← mux(e, gt, a)`. -/
def gt (x y : Array Src) : GbM Src := do
  let mut acc := Src.zero
  for i in [0:min x.size y.size] do
    let a := x.getD i .zero
    let e ← xor a (y.getD i .zero)
    acc ← mux e acc a
  return acc

/-- `gt_const`: `x > c` for a constant, one row a bit (the Rust asserts `c < 2^|x|` when `|x| < 64`). -/
def gtConst (x : Array Src) (c : Nat) : GbM Src := do
  require (x.size ≥ 64 || c >>> x.size == 0)
  let mut acc := Src.zero
  for i in [0:x.size] do
    let a := x.getD i .zero
    acc ← if (c >>> i) % 2 = 1 then mul a acc else or a acc
  return acc

/-- `any`: the OR of bits. -/
def any (x : Array Src) : GbM Src :=
  x.foldlM (fun acc b ↦ or acc b) .zero

/-- `pack`: bits as the `K` element `Σ b_i x^i`, by Horner's rule from the top bit: `acc` starts as the top bit,
then a row `(3, b, acc)` a bit (while `acc` is the constant `0`, the next bit replaces it). -/
def pack (x : Array Src) : GbM Src :=
  x.foldrM (fun b acc ↦ match acc with
    | .zero => pure b
    | _ => row .three b acc) .zero

/-- `konst`: the constant `c`, `0`, `1`, `3` as themselves; otherwise built once from `1` by Horner's rule (a row
`(3, bit, acc)` for each bit below the top one) and then wired (the cache). -/
def konst (c : K) : GbM Src := do
  let w := c.lane
  if w = 0 then return .zero
  if w = 1 then return .one
  if w = 3 then return .three
  match (← get).consts.get? w with
  | some s => return s
  | none =>
    let top := topBit w.toNat
    let mut acc := Src.one
    for k in [0:top] do
      let i := top - 1 - k
      acc ← row .three (if (w.toNat >>> i) % 2 = 1 then .one else .zero) acc
    let s := acc
    modify fun g ↦ { g with consts := g.consts.insert w s }
    return s

/-! ## Exponent integers -/

/-- `check`: the bounds within `±2^62` (the Rust also asserts the value within them, a fact of the witness). -/
def check (i : ExpInt) : GbM Unit := require (-intBound < i.lo && i.hi < intBound)

/-- `int_from_bits`: the integer of `bits` with weights `weights` plus `offset`, `g^offset Π (1 + b_i (g^{w_i} + 1))`:
per bit the factor `(b, g^w, g^w + 1)` and the product. -/
def intFromBits (bits : Array Src) (weights : Array Int) (offset : Int) : GbM ExpInt := do
  require (bits.size == weights.size)
  let mut cell ← if offset = 0 then pure Src.one else konst (gexp offset)
  let mut lo := offset
  let mut hi := offset
  for k in [0:min bits.size weights.size] do
    let b := bits.getD k .zero
    let w := weights.getD k 0
    let gw := gexp w
    let cy ← konst gw
    let cc ← konst (gw + 1)
    let f ← row b cy cc
    cell ← mul cell f
    if w > 0 then hi := hi + w else lo := lo + w
  let i : ExpInt := ⟨cell, lo, hi⟩
  check i
  return i

/-- The weights `2^0, …, 2^{n−1}`. -/
def binaryWeights (n : Nat) : Array Int := (Array.range n).map fun i ↦ (2 : Int) ^ i

/-- `int_bits(v, n)`: `n` free bits and their integer (weights `2^i`). -/
def intBits (n : Nat) : GbM (ExpInt × Array Src) := do
  let bs ← bits n
  let i ← intFromBits bs (binaryWeights n) 0
  return (i, bs)

/-- `add`: `a + b`, the product of the cells. -/
def add (a b : ExpInt) : GbM ExpInt := do
  let r : ExpInt := ⟨← mul a.cell b.cell, a.lo + b.lo, a.hi + b.hi⟩
  check r
  return r

/-- `add_const`: `a + c`, the cell times the constant `g^c`. -/
def addConst (a : ExpInt) (c : Int) : GbM ExpInt := do
  let k ← konst (gexp c)
  let r : ExpInt := ⟨← mul a.cell k, a.lo + c, a.hi + c⟩
  check r
  return r

/-- `squares`: `σ_i(y)` for `i ≤ top`, `y` a row's output (the Rust panics on a constant), cached per row: the cached
squares extended by `sqr` of the last. -/
def squares (y : Src) (top : Nat) : GbM (Array Src) := do
  match y with
  | .row r =>
    let mut sq := ((← get).squareCache.get? r).getD #[y]
    for _ in [sq.size:top + 1] do
      sq := sq.push (← sqr (sq.back?.getD y))
    let sq' := sq
    modify fun g ↦ { g with squareCache := g.squareCache.insert r sq' }
    return sq.extract 0 (top + 1)
  | _ =>
    require false
    return #[]

/-- `scale`: `ζ · a` for a constant `ζ ≥ 0` (`a ≥ 0` asserted): `Π_{i ∈ bits(ζ)} σ_i(g^a)`; `ζ = 0` is `g^0 = 1`. -/
def scale (a : ExpInt) (zeta : Nat) : GbM ExpInt := do
  require (a.lo ≥ 0)
  if zeta = 0 then return ⟨.one, 0, 0⟩
  let sq ← squares a.cell (topBit zeta)
  let mut cell := Src.one
  for i in [0:sq.size] do
    if (zeta >>> i) % 2 = 1 then
      cell ← mul cell (sq.getD i .zero)
  let r : ExpInt := ⟨cell, a.lo * zeta, a.hi * zeta⟩
  check r
  return r

/-- `assert_int_eq`: `a = b` as integers, `g^a = g^b` with both bounded by `2^62`. -/
def assertIntEq (a b : ExpInt) : GbM Unit := do
  check a
  check b
  assertEq a.cell b.cell

/-- `reduce`: `p = t + q k` with `t ∈ [0, 2^tbits)` and `k ∈ [0, 2^kbits)` free bits, `kbits` the bit length of
`⌊p.hi / q⌋` (`p ≥ 0` asserted); returns `t`. -/
def reduce (p : ExpInt) (q : Int) (tbits : Nat) : GbM ExpInt := do
  require (p.lo ≥ 0)
  let kbits := bitLen (p.hi.tdiv q)
  let (t, _) ← intBits tbits
  let kb ← bits kbits
  let qk ← intFromBits kb ((Array.range kbits).map fun i ↦ q * 2 ^ i) 0
  let sum ← add t qk
  assertIntEq p sum
  return t

/-- `reduce_scaled`: `ζ · b = t + q k`, returns `t`. -/
def reduceScaled (b : ExpInt) (zeta : Nat) (q : Int) (tbits : Nat) : GbM ExpInt := do
  reduce (← scale b zeta) q tbits

/-- `sub_lazy`: `a + c − t` for a constant `c ≥ t.hi`, by a free cell `f` with `f · g^t = g^a · g^c`: three rows. -/
def subLazy (a t : ExpInt) (c : Int) : GbM ExpInt := do
  let ac ← addConst a c
  let f ← free
  let prod ← mul f t.cell
  assertEq prod ac.cell
  let r : ExpInt := ⟨f, a.lo + c - t.hi, a.hi + c - t.lo⟩
  check r
  return r

end Gb

end Spec.Mldsa.Circuit

end
