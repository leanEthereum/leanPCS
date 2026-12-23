module

public import Pi2.Circuit.Sponge
public import Pi2.Circuit.Pack
public import Pi2.Circuit.Trace
public import Pi2.Circuit.XSem

/-!
# π2's compiled circuit: the expanded graph's nodes

`crates/leanvm/rec/src/circuit/compile.rs`'s node loop, checked against the circuit: every live node of the expanded
graph (`Spec.Pi2.Compile.expand`) has its value in the circuit, on any satisfying witness. An element node's three
limbs (the trace's `limbs`) hold its element; a seed's or a hash's digest bits (and the rate's, for a wide draw) hold
its rate's bits. The graph is read on the public input the statement port spells (`Facts.statementBytes`) and the
stream the witness's free bits and free limbs spell (`streamOf`).

`nodeCheck`, evaluable, asks of each live node what the compiler does: a constant's limbs evaluate to its words; a
statement word is its packed limb; a hashed read's limbs pack its stream bytes' bits, a read never hashed is a
24-byte scalar owning its bytes; a sum's limbs are the operands' sums (an `e-add` unit), a product's an `e-mul` unit's
of the operands' limbs; a challenge's limbs pack its digest's (or rate's) bytes; a bit field packs the field's
bits; a seed's or a hash's Keccak-256 is a checked chain of Keccak-f instances (`Sponge.chainOk`) on its message, its
digest bits the last instance's outputs. `nodes_ok` proves every live node holds its value, by induction over the
nodes.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1 Spec.Pi2 Spec.Pi2.Compile Lay

/-! ## Bytes of bits -/

/-- The byte of eight bits, low bit first. -/
def byteOf (f : Nat → Bool) : UInt8 :=
  UInt8.ofNat ((List.range 8).foldl (fun acc j ↦ acc + if f j then 2 ^ j else 0) 0)

/-! ## What the checks read -/

/-- The depth the nodes' linear forms are read to. -/
def nodeFuel : Nat := 32

/-- The bytes a read never hashed owns, by node (the last such read of each byte, in node order). -/
def freeOwner (tr : Trace) : Array Nat :=
  tr.nodes.zipIdx.foldl (fun owner (n, id) ↦
    match n with
    | .input o 24 =>
      if tr.live.getD id false && !(List.range 24).all (fun q ↦ tr.hashed.getD (o + q) false) then
        (List.range 24).foldl (fun owner q ↦ owner.set! (o + q) id) owner
      else owner
    | _ => owner) (Array.replicate tr.hashed.size noneV)

/-- A node's limbs. -/
def limbsOf (tr : Trace) (id : Nat) : Array Nat := tr.limbs.getD id #[]

/-- The values that are limbs of a node. -/
def limbSet (tr : Trace) : Std.HashSet Nat :=
  tr.limbs.fold (fun s _ L ↦ L.foldl (fun s u ↦ s.insert u) s) {}

/-- Whether a node is a seed or a hash. -/
def isHashNode : Spec.Pi1.Node → Bool
  | .seed | .hash .. => true
  | _ => false

/-- A node's operands (the expanded graph's: no ring weight). -/
def operandsOf : Spec.Pi1.Node → List Nat
  | .add a b | .mul a b => [a, b]
  | .hash s _ _ => [s]
  | .low h | .narrow h | .wide h _ => [h]
  | .bits v _ _ => [v]
  | _ => []

/-! ## The stream and the values -/

section Stream

variable (c : Layout.Circuit) (F : Flow) (tr : Trace) (w : Nat → K)

/-- **Byte `i` of π1's stream as the witness holds it**: a hashed byte's eight free bits; a byte a read never hashed
owns, its limb's big-endian byte; zero else. -/
def streamByte (owner : Array Nat) (i : Nat) : UInt8 :=
  if tr.hashed.getD i false then byteOf fun j ↦ toBool (F.val c w (tr.bitSelf.getD (8 * i + j) 0))
  else
    let id := owner.getD i noneV
    match tr.nodes.getD id default with
    | .input o _ =>
      let q := i - o
      ((F.val c w ((limbsOf tr id).getD (2 - q / 8) 0)).lane >>> (8 * (7 - q % 8)).toUInt64).toUInt8
    | _ => 0

/-- **π1's stream as the witness holds it.** -/
def streamOf : Spec.Bytes := (List.range tr.hashed.size).map (streamByte c F tr w (freeOwner tr))

end Stream

/-! ## The checks -/

section Checks

variable (c : Layout.Circuit) (F : Flow) (tr : Trace) (insts : Array InstIO) (stop : Nat → Bool)

/-- A value's form read from its own formula, `stop`'s values atoms below it. -/
def linE (u : Nat) : LinForm := Flow.linOf c F stop nodeFuel u

/-- A value's form, a value of `stop` an atom. -/
def linR (u : Nat) : LinForm := if stop u then .atom u else linE c F stop u

/-- `u`'s word is `0`. -/
def zeroVal (u : Nat) : Bool := linEq (linAll c F u) (.ofConst 0)

/-- **`u` packs the bits `bits`**: `Σ x^e · word(x)` over `(e, x)`. -/
def packEq (u : Nat) (bits : List (Nat × Nat)) : Bool :=
  linEq (linAll c F u) (LinForm.sum (bits.map fun t ↦ (linAll c F t.2).scale (mono t.1)))

/-- A limb packing bytes `first .. first + n` of bits `bits` (every one of them within the array), big-endian. -/
def packBytes (u : Nat) (bits : Array Nat) (first n : Nat) : Bool :=
  decide (8 * (first + n) ≤ bits.size) && decide (n ≤ 8) && packEq c F u (beBits (bits.getD · 0) first n)

/-- `e-mul`'s product limbs at a unit of base role `b`. -/
def mulPoly (l b : Nat) : PolyBuilder :=
  let q := fun (p : PolyBuilder) (i j : Nat) ↦ p.quadratic (b + i) (b + 3 + j) 1
  match l with
  | 0 => q (q (q {} 0 0) 1 2) 2 1
  | 1 => q (q (q (q (q {} 0 1) 1 0) 1 2) 2 1) 2 2
  | _ => q (q (q (q {} 0 2) 1 1) 2 0) 2 2

/-- **`out` is an `e-mul` unit's product of `a` and `b`**: its three limbs produced at roles `b .. b + 3` of one row
with `e-mul`'s formulas, cells `b .. b + 3` holding `a`'s limbs (or copies), `b + 3 .. b + 6` `b`'s. -/
def eMulOk (out a b : Array Nat) : Bool :=
  let p := F.producerOf (out.getD 0 0)
  let base := p % width c
  let row := p - base
  p != noneV && decide (base + 6 ≤ width c) && decide (width c ≤ 64) &&
    (List.range 3).all (fun l ↦ F.producerOf (out.getD l 0) == p + l && decide (p + l < size c) &&
      formulaAt c (p + l) == .expr (mulPoly l base).build && kappaAt c (p + l) == 0 &&
      (mulPoly l base).build.reads.all fun r ↦ decide (base ≤ r ∧ r < base + 6)) &&
    (List.range 6).all (fun i ↦ decide (row + base + i < size c) && F.cellAt (row + base + i) != noneV &&
      linEq (linR c F stop (F.cellAt (row + base + i)))
        (.atom (if i < 3 then a.getD i 0 else b.getD (i - 3) 0)))

/-- The stream's bit `k` as a message's: its copy if it has one, else itself. -/
def streamMsgBit (k : Nat) : Bit :=
  .v (if tr.bitCopy.getD k noneV != noneV then tr.bitCopy.getD k 0 else tr.bitSelf.getD k 0)

/-- **A Keccak-256 call's chain** (seed or hash `id`, message `msg`): its instances from the trace's first, a checked
chain making `lanes`; its digest bits (and rate bits) the last instance's outputs. -/
def callOk (id : Nat) (msg : Array Bit) : Bool :=
  let k0 := tr.perm.getD id 0
  let T := msg.size / 1088 + 1
  let ks := (List.range T).map (k0 + ·)
  let d := tr.digests.getD id #[]
  let r := tr.rates.getD id #[]
  let lanes := max 4 (r.size / 64)
  let last := insts.getD (k0 + T - 1) default
  chainOk c F insts ks msg lanes && d.size == 256 && decide (r.size ≤ 1088) && r.size % 64 == 0 &&
    (List.range 256).all (fun i ↦ F.producerOf (d.getD i 0) != noneV &&
      F.producerOf (d.getD i 0) == last.outPos (i / 64) (i % 64)) &&
    (List.range r.size).all (fun i ↦ F.producerOf (r.getD i 0) != noneV &&
      F.producerOf (r.getD i 0) == last.outPos (i / 64) (i % 64))

/-- The bits of a bit field of a read at `offset` of `len` bytes (`compile.rs`'s `Bits`): exponents `shift ..
shift + width` of the big-endian integer, moved down by `shift`. -/
def fieldBits (offset len shift width : Nat) : List (Nat × Nat) :=
  (beBits (tr.bitSelf.getD · 0) offset len).filterMap fun (e, x) ↦
    if shift ≤ e && e < shift + width then some (e - shift, x) else none

variable (iv : Spec.Bytes)

/-- **The check of live node `id`.** -/
def nodeCheck (id : Nat) : Bool :=
  let n := tr.nodes.getD id default
  let L := limbsOf tr id
  let lv := fun (j : Nat) ↦ tr.live.getD j false
  (operandsOf n).all (fun j ↦ decide (j < id) && lv j) &&
  match n with
  | .const c0 c1 c2 =>
    L.size == 3 && linEq (linAll c F (L.getD 0 0)) (.ofConst ⟨c0⟩) &&
      linEq (linAll c F (L.getD 1 0)) (.ofConst ⟨c1⟩) && linEq (linAll c F (L.getD 2 0)) (.ofConst ⟨c2⟩)
  | .statement k =>
    L.size == 3 && decide (k < 4) && L.getD 0 0 == tr.statementLimb.getD k 0 &&
      zeroVal c F (L.getD 1 0) && zeroVal c F (L.getD 2 0)
  | .input offset len =>
    L.size == 3 && decide (offset + len ≤ tr.hashed.size) &&
      (if (List.range len).all (fun i ↦ tr.hashed.getD (offset + i) false) then
        if len = 24 then
          packBytes c F (L.getD 0 0) tr.bitSelf (offset + 16) 8 && packBytes c F (L.getD 1 0) tr.bitSelf (offset + 8) 8 &&
            packBytes c F (L.getD 2 0) tr.bitSelf offset 8
        else if len = 16 then
          packBytes c F (L.getD 0 0) tr.bitSelf (offset + 8) 8 && packBytes c F (L.getD 1 0) tr.bitSelf offset 8 &&
            zeroVal c F (L.getD 2 0)
        else
          decide (1 ≤ len) && packBytes c F (L.getD 0 0) tr.bitSelf offset len && zeroVal c F (L.getD 1 0) &&
            zeroVal c F (L.getD 2 0)
      else
        len == 24 && (List.range 24).all fun q ↦
          !(tr.hashed.getD (offset + q) false) && (freeOwner tr).getD (offset + q) noneV == id)
  | .add a b =>
    !isHashNode (tr.nodes.getD a default) && !isHashNode (tr.nodes.getD b default) &&
    L.size == 3 && (limbsOf tr a).size == 3 && (limbsOf tr b).size == 3 &&
      (List.range 3).all fun l ↦ linEq (linE c F stop (L.getD l 0))
        ((LinForm.atom ((limbsOf tr a).getD l 0)).add (.atom ((limbsOf tr b).getD l 0)))
  | .mul a b =>
    !isHashNode (tr.nodes.getD a default) && !isHashNode (tr.nodes.getD b default) &&
    L.size == 3 && (limbsOf tr a).size == 3 && (limbsOf tr b).size == 3 &&
      (eMulOk c F stop L (limbsOf tr a) (limbsOf tr b) || eMulOk c F stop L (limbsOf tr b) (limbsOf tr a))
  | .low h =>
    L.size == 3 && isHashNode (tr.nodes.getD h default) &&
      (List.range 3).all fun i ↦ packBytes c F (L.getD i 0) (tr.digests.getD h #[]) (24 - 8 * i) 8
  | .wide h k =>
    L.size == 3 && isHashNode (tr.nodes.getD h default) &&
      (List.range 3).all fun i ↦ packBytes c F (L.getD i 0) (tr.rates.getD h #[]) (24 * k + 24 - 8 * i) 8
  | .narrow h =>
    L.size == 3 && isHashNode (tr.nodes.getD h default) &&
      packBytes c F (L.getD 0 0) (tr.digests.getD h #[]) 24 8 && packBytes c F (L.getD 1 0) (tr.digests.getD h #[]) 16 8 &&
      packBytes c F (L.getD 2 0) (tr.digests.getD h #[]) 12 4
  | .bits v shift width =>
    L.size == 3 && zeroVal c F (L.getD 1 0) && zeroVal c F (L.getD 2 0) &&
      match tr.nodes.getD v default with
      | .input offset len =>
        decide (offset + len ≤ tr.hashed.size) && (List.range len).all (fun i ↦ tr.hashed.getD (offset + i) false) &&
          decide (shift < 64) && (decide (shift + width ≤ 64) || decide (8 * len ≤ 64)) &&
          decide (8 * (offset + len) ≤ tr.bitSelf.size) &&
          packEq c F (L.getD 0 0) (fieldBits tr offset len shift width)
      | _ => false
  | .seed =>
    tr.publicCopy.size == 256 &&
      callOk c F tr insts id (constantBits pi1Name ++ constantBits iv ++ tr.publicCopy.map Bit.v)
  | .hash st f t =>
    isHashNode (tr.nodes.getD st default) && decide (f ≤ t) && decide (t ≤ tr.hashed.size) &&
      decide (8 * t ≤ tr.bitSelf.size) &&
      (List.range (t - f)).all (fun i ↦ tr.hashed.getD (f + i) false) &&
      callOk c F tr insts id ((tr.digests.getD st #[]).map Bit.v ++
        ((List.range (8 * (t - f))).map fun k ↦ streamMsgBit tr (8 * f + k)).toArray)
  | .ringWeight .. => false

/-- **The checks of the stream's and the public input's free bits**: each a free bit, each copy of one its copy. -/
def bitsCheck : Bool :=
  decide (width c ≤ 64) && tr.bitSelf.size == 8 * tr.hashed.size && tr.publicSelf.size == 256 && tr.publicCopy.size == 256 &&
    (List.range tr.hashed.size).all (fun i ↦ !(tr.hashed.getD i false) ||
      (List.range 8).all fun j ↦ Flow.isBit c F (tr.bitSelf.getD (8 * i + j) 0) &&
        (tr.bitCopy.getD (8 * i + j) noneV == noneV ||
          linEq (linAll c F (tr.bitCopy.getD (8 * i + j) 0)) (.atom (tr.bitSelf.getD (8 * i + j) 0)))) &&
    (List.range 256).all fun j ↦ Flow.isBit c F (tr.publicSelf.getD j 0) &&
      linEq (linAll c F (tr.publicCopy.getD j 0)) (.atom (tr.publicSelf.getD j 0))

end Checks

end Pi2.Circuit

end
