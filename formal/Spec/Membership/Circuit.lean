module

public import Spec.Membership.Relation

/-!
# Membership: the circuit

`crates/membership/quotient/src/circuit.rs` (`Src`, `Row`, `RandomShape`, `Builder`, `Builder::finish`,
`membership`, `membership_inputs`, `public_words`, `Circuit::outputs`, `Circuit::cells`, `anchor_values`).

**The gate.** A row has four cells `X, Y, C, V` and says `V = Y + C + X·C`; on bits that is `Y ⊕ (C ∧ ¬X)`:
Keccak's χ with `(X, Y, C) = (a[x+1], a[x], a[x+2])`, an XOR with `(0, a, b)`, a NOT with `(0, 1, a)`. A free
input bit is a row whose three inputs read its own output (`v = v + v + v²`, so `v² = v`).

**The builder** is transcribed step by step, in the Rust's order, since the order of the rows is the circuit: the
`11` anchor rows first, constants folded as the Rust folds them (`not`, `xor`, `chi`), Keccak-f[1600] one row per
χ bit and per XOR of θ, the membership statement. `finish` closes it on `2^logRows` rows: the **packing rows**
after every row built (each public `K`-word from its `64` bits by `63` rows of Horner's rule, `(3, b, acc)`), the
**anchors** in the first `11` rows (anchor `k` is `(0, 0, s_k)`, `s_k` the packed word `k` for `k < 8`, then the
constants `0`, `1`, `3`), the last `16` rows **random rows** (`RandomShape`), and the **wiring** `σ`, each cell to
the next of its cycle, a cycle being a source (a constant, or a row's `V` cell) and the cells reading it, in cell
order; a free cell is its own cycle.
-/

@[expose] public section

namespace Spec.Membership

open Spec.Field

/-- The deployed circuit's rows, as a power of two (`LOG_ROWS`). -/
def logRows : Nat := 22

/-- The rows the deployed circuit uses (`used_rows` of `membership()`), which `Data.circuitDigest`'s check and the
Rust's `membership_lean_data_is_current` pin. -/
def usedRows : Nat := 3878615

/-- `PUBLIC_WORDS`: the public `K`-words. -/
def publicWords : Nat := 8

/-- `PUBLIC_ROWS`: the anchor rows, one a public word, then one a constant (`0`, `1`, `3`). -/
def publicRows : Nat := publicWords + 3

/-- `WORD_BITS`. -/
def wordBits : Nat := 64

/-- `RANDOM_ROWS`: the last rows, of two free cells each. -/
def randomRows : Nat := 16

/-- `THREE`: the constant the packing rows read as `X` (`V = Y + 2 C`). -/
def three : K := K.ofBits 3

/-- `anchor_cell`: anchor `k`'s `C` cell. -/
def anchorCell (k : Nat) : Nat := 4 * k + 2

/-- `pinned_cell`: the cell the verifier pins for anchor `k`, its `V` cell. -/
def pinnedCell (k : Nat) : Nat := 4 * k + 3

/-- `anchor_values`: the anchors' values, the public words, then `0`, `1`, `3`. -/
def anchorValues (words : List K) (k : Nat) : K :=
  if k < publicWords then words.getD k 0 else if k = 8 then 0 else if k = 9 then 1 else three

/-- What a cell reads (`Src`): a constant, row `r`'s `V` cell, or nothing (a free cell, its own cycle). -/
inductive Src where
  | zero
  | one
  | three
  | row (r : Nat)
  | free
  deriving DecidableEq, Inhabited

/-- One gate `V = Y + C + X·C`, by what its three inputs read (`Row`). -/
structure Row where
  x : Src
  y : Src
  c : Src
  deriving DecidableEq, Inhabited

/-- `IDLE`: a row reading zeros. -/
def idle : Row := ⟨.zero, .zero, .zero⟩

/-- The random rows' shapes (`RandomShape`), `(X, Y, C, V)` for the words `(r, s)`: `Sum` `(0, r, s, r + s)`,
`Select` `(s, r, 0, r)`, `Pass` `(1, r, s, r)`. -/
inductive RandomShape where
  | sum
  | select
  | pass
  deriving DecidableEq, Inhabited

/-- `RandomShape::of`: the `k`-th random row's shape. -/
def RandomShape.of (k : Nat) : RandomShape :=
  if k % 3 = 0 then .sum else if k % 3 = 1 then .select else .pass

/-- `RandomShape::row`: what the row's cells read. -/
def RandomShape.row : RandomShape → Row
  | .sum => ⟨.zero, .free, .free⟩
  | .select => ⟨.free, .free, .zero⟩
  | .pass => ⟨.one, .free, .free⟩

/-- The gate on bits, `y ⊕ (c ∧ ¬x)` (`gate_bits`). -/
def gateBits (x y c : Bool) : Bool := y ^^ (c && !x)

/-- The gate over `K`, `y + c + x·c` (`gate_k`). -/
def gateK (x y c : K) : K := y + c + x * c

/-- **A circuit** (`Circuit`): its rows (the anchors first, idle rows up to `2^logRows`, the random rows last),
the input rows in the order the inputs are read, the wiring (cell `4r + role`, roles `X, Y, C, V`, to the next cell
of its cycle) and the packing rows `[start, start + len)`. -/
structure Circuit where
  logRows : Nat
  usedRows : Nat
  rows : Array Row
  inputs : Array Nat
  sigma : Array Nat
  packing : Nat × Nat
  deriving Inhabited

/-! ## The builder -/

/-- The builder's state: the rows so far and the input rows. -/
structure Builder where
  rows : Array Row
  inputs : Array Nat

/-- Building a circuit. -/
abbrev BuildM := StateM Builder

namespace Build

/-- A row; what reads its output (`row`). -/
def row (x y c : Src) : BuildM Src :=
  modifyGet fun b ↦ (.row b.rows.size, { b with rows := b.rows.push ⟨x, y, c⟩ })

/-- A free bit: a row reading its own output three times (`input`). -/
def input : BuildM Src := do
  let b ← get
  set { b with inputs := b.inputs.push b.rows.size }
  row (.row b.rows.size) (.row b.rows.size) (.row b.rows.size)

/-- `¬a`, a constant folded (`not`): `(0, 1, a)`. -/
def not : Src → BuildM Src
  | .zero => pure .one
  | .one => pure .zero
  | a => row .zero .one a

/-- `a ⊕ b`, constants folded (`xor`): `(0, a, b)`. -/
def xor : Src → Src → BuildM Src
  | .zero, v => pure v
  | v, .zero => pure v
  | .one, v => not v
  | v, .one => not v
  | a, b => row .zero a b

/-- `a ⊕ (¬b ∧ c)`, Keccak's χ, in one row `(b, a, c)` unless a constant makes it cheaper (`chi`). -/
def chi (a : Src) : Src → Src → BuildM Src
  | .one, _ => pure a
  | _, .zero => pure a
  | .zero, c => xor a c
  | b, .one => do xor a (← not b)
  | b, c => row b a c

/-- A Keccak state of wires: lane `x + 5y`, bit `z` at index `64 (x + 5y) + z`. -/
abbrev WireState : Type := Array Src

/-- Wire `(lane, z)`. -/
def WireState.at (a : WireState) (lane z : Nat) : Src := a.getD (64 * lane + z) .zero

/-- One round of Keccak-f[1600] with the round constant `rc` (`keccak_f`), the rows in the Rust's order: θ's
column parities, its `d`, each lane XORed with its `d`; ρ and π as wiring; χ, one row a bit, `y`, `x`, `z`; ι, a
NOT where `rc` has a one. -/
def round (a : WireState) (rc : UInt64) : BuildM WireState := do
  let mut c : Array Src := Array.replicate (5 * 64) .zero
  for x in [0:5] do
    for z in [0:64] do
      let mut acc := a.at x z
      for y in [1:5] do
        acc ← xor acc (a.at (x + 5 * y) z)
      c := c.set! (64 * x + z) acc
  let cAt (x z : Nat) : Src := c.getD (64 * x + z) .zero
  let mut d : Array Src := Array.replicate (5 * 64) .zero
  for x in [0:5] do
    for z in [0:64] do
      d := d.set! (64 * x + z) (← xor (cAt ((x + 4) % 5) z) (cAt ((x + 1) % 5) ((z + 63) % 64)))
  let mut a := a
  for i in [0:25] do
    for z in [0:64] do
      a := a.set! (64 * i + z) (← xor (a.at i z) (d.getD (64 * (i % 5) + z) .zero))
  let mut b : WireState := Array.replicate 1600 .zero
  for i in [0:25] do
    let r := Spec.Keccak.keccakRho.getD i 0
    for z in [0:64] do
      b := b.set! (64 * Spec.Keccak.keccakPi i + (z + r) % 64) (a.at i z)
  for y in [0:5] do
    for x in [0:5] do
      for z in [0:64] do
        a := a.set! (64 * (x + 5 * y) + z)
          (← chi (b.at (x + 5 * y) z) (b.at ((x + 1) % 5 + 5 * y) z) (b.at ((x + 2) % 5 + 5 * y) z))
  for z in [0:64] do
    if (rc >>> z.toUInt64) &&& 1 = 1 then
      a := a.set! z (← not (a.at 0 z))
  return a

/-- **Keccak-f[1600]** on wires: the `24` rounds (`keccak_f`). -/
def keccakF (a : WireState) : BuildM WireState :=
  Spec.Keccak.keccakRC.foldlM round a

/-- **SHAKE256-320 of a message of one block** on wires (`shake320`), the message of `L ≤ 135` bytes given by its
`8 L` bits (byte order, low bit first): its bits at state bits `0 … 8L − 1` (lane `b / 64`, bit `b % 64`), SHAKE256's
padding (`0x1F` at byte `L`: bits `8L … 8L + 4` one; `0x80` at byte `135`: bit `1087` one), one Keccak-f[1600], the
digest its first `320` bits (lanes `0 … 4`). -/
def shake320 (message : List Src) : BuildM (List Src) := do
  let state : WireState := Array.ofFn (n := 1600) fun i ↦
    if i.val < message.length then message.getD i.val .zero
    else if i.val < message.length + 5 then .one
    else if i.val = 64 * 16 + 63 then .one
    else .zero
  let out ← keccakF state
  return (List.range 320).map fun b ↦ out.getD b .zero

end Build

/-! ## Closing a circuit -/

/-- The wiring of `2^logRows` rows (`finish`): every cell its own successor; each row's `V` cell opens its row's
cycle (row order), then each reading cell joins the cycle of what it reads (row order, roles `X, Y, C`; a free cell
none), the last cell of a cycle sending back to its first. The slots: `0`, `1`, `3`, then row `r` at `3 + r`. -/
def wiring (logRows : Nat) (rows : Array Row) : Array Nat := Id.run do
  let n := 2 ^ logRows
  let none := 4 * n
  let mut first : Array Nat := Array.replicate (n + 3) none
  let mut last : Array Nat := Array.replicate (n + 3) none
  let mut sigma : Array Nat := Array.range (4 * n)
  let slot : Src → Option Nat
    | .zero => some 0
    | .one => some 1
    | .three => some 2
    | .row r => some (3 + r)
    | .free => Option.none
  for r in [0:n] do
    let (at_, cell) := (3 + r, 4 * r + 3)
    if first[at_]! = none then first := first.set! at_ cell
    else sigma := sigma.set! last[at_]! cell
    last := last.set! at_ cell
    sigma := sigma.set! cell first[at_]!
  for r in [0:n] do
    let row := rows.getD r idle
    for (role, src) in [(0, row.x), (1, row.y), (2, row.c)] do
      match slot src with
      | Option.none => pure ()
      | some at_ =>
        let cell := 4 * r + role
        if first[at_]! = none then first := first.set! at_ cell
        else sigma := sigma.set! last[at_]! cell
        last := last.set! at_ cell
        sigma := sigma.set! cell first[at_]!
  return sigma

/-- One public word packed from its `64` bit wires by `63` rows of Horner's rule (`finish`): `acc` starts at bit
`63`, then for bits `62, …, 0` a row `(3, bit, acc)`. -/
def packWord (bits : List Src) : BuildM Src :=
  ((bits.take (wordBits - 1)).reverse).foldlM (fun acc bit ↦ Build.row .three bit acc)
    (bits.getD (wordBits - 1) .zero)

/-- **Close the circuit** on `2^logRows` rows (`Builder::finish`), `public_[J][j]` bit `j` of public word `J`: the
packing rows after every row built; the anchors `(0, 0, s_k)` in the first `11` rows; idle rows to `2^logRows`;
the last `16` rows random rows, the `k`-th from the last of shape `RandomShape.of k` (the Rust asserts room for
them); the wiring. -/
def finish (logRows : Nat) (public_ : List (List Src)) (b : Builder) : Circuit :=
  let start := b.rows.size
  let r := ((public_.mapM packWord).run b).run
  let words := r.1
  let b := r.2
  let sources : List Src := words ++ [.zero, .one, .three]
  let n := 2 ^ logRows
  let rows := Array.ofFn (n := n) fun r ↦
    if r.val < publicRows then ⟨.zero, .zero, sources.getD r.val .zero⟩
    else if n - randomRows ≤ r.val then (RandomShape.of (n - 1 - r.val)).row
    else b.rows.getD r.val idle
  ⟨logRows, b.rows.size, rows, b.inputs, wiring logRows rows, (start, b.rows.size - start)⟩

/-- `public_words`: the message `y ‖ root` (`y` the first `192` wires of `y`'s hash, the root's `320`; bit `i` bit
`i % 8` of byte `i / 8`) as the eight public words, a word being eight bytes, big-endian: bit `j` of word `k` is bit
`j % 8` of the message's byte `8k + 7 − j / 8`. -/
def publicWordWires (y root : List Src) : List (List Src) :=
  (List.range publicWords).map fun word ↦
    (List.range wordBits).map fun j ↦
      let i := 8 * (8 * word + 7 - j / 8) + j % 8
      if i < 192 then y.getD i .zero else root.getD (i - 192) .zero

/-- `tag_block`: the `256` constant wires of `tag32 tag` (`Spec.Frame.tag32`), byte order, low bit first. -/
def tagBlock (tag : Bytes) : List Src :=
  (List.range 256).map fun i ↦
    if ((Frame.tag32 tag).getD (i / 8) 0 >>> (i % 8).toUInt8) &&& 1 = 1 then .one else .zero

/-- An empty builder: the anchor rows, idle until `finish` (`Builder::new`). -/
def Builder.new : Builder := ⟨Array.replicate publicRows idle, #[]⟩

/-- The membership statement's rows (`membership`): `x`'s `256` input bits; `h40("membership-y", x)` (`y` its
first `192` wires) and the leaf `h40("membership-leaf", x)` (`shake320` of the tag's constant wires and `x`'s); each level: the sibling's `320`
input bits, the direction's, `left = node ⊕ (direction ∧ differ)` (one χ reading `¬direction`), `right = left ⊕
differ`, the node `h40("membership-node", left ‖ right)`. The wires of `y` and the root. -/
def membershipBuilder : BuildM (List Src × List Src) := do
  let x ← (List.range 256).mapM fun _ ↦ Build.input
  let y ← Build.shake320 (tagBlock yTag ++ x)
  let mut node ← Build.shake320 (tagBlock leafTag ++ x)
  for _ in [0:depth] do
    let sibling ← (List.range 320).mapM fun _ ↦ Build.input
    let direction ← Build.input
    let keep ← Build.not direction
    let mut left : Array Src := #[]
    let mut right : Array Src := #[]
    for i in [0:320] do
      let differ ← Build.xor (node.getD i .zero) (sibling.getD i .zero)
      let l ← Build.chi (node.getD i .zero) keep differ
      right := right.push (← Build.xor l differ)
      left := left.push l
    node ← Build.shake320 (tagBlock nodeTag ++ left.toList ++ right.toList)
  return (y, node)

/-- **The membership circuit** on `2^logRows` rows (`membership`; deployed at `logRows = 22`). -/
def membership (logRows : Nat) : Circuit :=
  let r := (membershipBuilder.run Builder.new).run
  finish logRows (publicWordWires r.1.1 r.1.2) r.2

/-- The bits of `count` bytes, a byte's low bit first (zeros past the end of `bytes`). -/
def bitsOfBytes (count : Nat) (bytes : Bytes) : List Bool :=
  (List.range (8 * count)).map fun i ↦ (bytes.getD (i / 8) 0 >>> (i % 8).toUInt8) &&& 1 = 1

/-- `membership_inputs`: the free inputs of `membership` for a witness, `x`'s `256` bits, then each level's
sibling's `320` bits and its direction. -/
def membershipInputs (w : Witness) : List Bool :=
  bitsOfBytes 32 w.x ++
    (List.range depth).flatMap fun i ↦ bitsOfBytes 40 (w.siblings.getD i []) ++ [w.directions.testBit i]

/-! ## Cells -/

/-- The bit a source holds, given every row's output (`read`): a free cell and the constant three read `0`. -/
def readBit (v : Array Bool) : Src → Bool
  | .zero => false
  | .one => true
  | .three => false
  | .row r => v.getD r false
  | .free => false

/-- Every row's output bit from the free inputs (`Circuit::outputs`): the inputs set, then each row from `11` on
and the anchors last. -/
def Circuit.outputs (c : Circuit) (inputs : List Bool) : Array Bool := Id.run do
  let mut v : Array Bool := Array.replicate c.rows.size false
  for (r, bit) in c.inputs.toList.zip inputs do
    v := v.set! r bit
  for r in List.range' publicRows (c.rows.size - publicRows) ++ List.range publicRows do
    let row := c.rows.getD r idle
    v := v.set! r (gateBits (readBit v row.x) (readBit v row.y) (readBit v row.c))
  return v

/-- The `K` value a source holds (`read_k`; a free cell's is the witness's `0`). -/
def readK (v : Array K) : Src → K
  | .zero => 0
  | .one => 1
  | .three => three
  | .row r => v.getD r 0
  | .free => 0

/-- Every row's output over `K` (`Circuit::cells`): the rows' bits, then the packing rows and the anchors. -/
def Circuit.outputsK (c : Circuit) (inputs : List Bool) : Array K := Id.run do
  let bits := c.outputs inputs
  let mut v : Array K := bits.map fun b ↦ if b then 1 else 0
  for r in List.range' c.packing.1 c.packing.2 ++ List.range publicRows do
    let row := c.rows.getD r idle
    v := v.set! r (gateK (readK v row.x) (readK v row.y) (readK v row.c))
  return v

/-- **Every cell's value from the free inputs** (`Circuit::cells`): cell `4r + role` holds what role `X`, `Y`, `C`
of row `r` reads, or the row's output for `V`. -/
def Circuit.cellsOf (c : Circuit) (inputs : List Bool) : Array K :=
  let v := c.outputsK inputs
  Array.ofFn (n := 4 * c.rows.size) fun i ↦
    let row := c.rows.getD (i.val / 4) idle
    match i.val % 4 with
    | 0 => readK v row.x
    | 1 => readK v row.y
    | 2 => readK v row.c
    | _ => v.getD (i.val / 4) 0

/-- **The honest cells of a witness** (`circuit.cells(&membership_inputs(secret))`). -/
def cells (circuit : Circuit) (witness : Witness) : Array K := circuit.cellsOf (membershipInputs witness)

end Spec.Membership

end
