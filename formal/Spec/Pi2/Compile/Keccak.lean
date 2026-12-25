module

public import Spec.Pi2.Compile.Units

/-!
# π2's compiler: Keccak-f and the Keccak sponges as rows

`crates/leanvm/rec/src/circuit/keccak8.rs` (`D8`: D8t's Keccak-f in rows of 8, a Θ row a column, a Χ row a χ row),
`crates/leanvm/rec/src/circuit/keccak32.rs` (`S32`: rows of 32, a row a slice) and
`crates/leanvm/rec/src/circuit/keccak.rs` (`Sponge`: the blocks, later blocks XORed into the rate at the bits' own XOR
slots where they have one, `keccak256_lanes`, `chain_lanes`, `k320`, `close_fused`): Keccak-256 (the claim hashes'
`K320`, padding byte `0x01`) and the transcript chain's SHAKE256 (`chainLanes`, `0x1F`, its 40-byte state the first
five lanes). The round constants, rotations and lane permutation are Keccak's (`keccakRC`, `keccakRho`, `keccakPi`).
-/

@[expose] public section

namespace Spec.Pi2.Compile

open Spec.Keccak Builder

/-- One input bit of a sponge call (`keccak::Bit`). -/
inductive Bit where
  | v (x : Nat)
  | zero
  | one
  deriving DecidableEq, Inhabited

/-- `RC_j`. -/
def rc (j : Nat) : UInt64 := keccakRC.getD j 0

/-- `RHO_l`. -/
def rho (l : Nat) : Nat := keccakRho.getD l 0

/-- Bit `z` of `RC_j`. -/
def rcBit (j z : Nat) : Bool := (rc j >>> z.toUInt64) &&& 1 == 1

/-- The ones ι takes in a permutation (`keccak8::iota_ones`): `RC`'s set bits over the 24 rounds. -/
def iotaOnes : Nat := (List.range 24).foldl (fun n j ↦ n + ((List.range 64).filter (rcBit j)).length) 0

/-- A permutation's input values: its constant bits made (`Bit::Zero`, `Bit::One` fresh), in order. -/
def inputValues (input : Array Bit) : BM (Array Nat) :=
  input.mapM fun x ↦ match x with
    | .v v => pure v
    | .zero => fresh false
    | .one => fresh true

/-! ## D8t (`keccak8::D8`) -/

/-- `χ_x` on a Χ row's cells `0 .. 5`. -/
def chi8 (x : Nat) : PolyBuilder :=
  (PolyBuilder.mk []).linear x 1 |>.linear ((x + 2) % 5) 1 |>.quadratic ((x + 1) % 5) ((x + 2) % 5) 1

/-- `c_s + c_(s+1)`. -/
def dUnit (s : Nat) : Layout.Formula := expr ((PolyBuilder.mk []).linear s 1 |>.linear (s + 1) 1)

/-- `D8::new`: the regions `keccak8/theta`, `keccak8/chi`, `keccak8/d`. -/
def initD8 : BM Unit := do
  let column : Layout.Formula := expr ((List.range 5).foldl (fun p y ↦ p.linear y 1) (PolyBuilder.mk []))
  let theta : Array Layout.Formula := ((Array.range 5).map fun y ↦ expr ((PolyBuilder.mk []).linear y 1 |>.linear 7 1)) ++
    #[column, column, spare]
  let chi : Array Layout.Formula := #[expr ((PolyBuilder.mk []).linear 0 1 |>.linear 2 1 |>.quadratic 1 2 1 |>.linear 7 1),
    expr (chi8 1), expr (chi8 2), expr (chi8 3), expr (chi8 4), dUnit 5, spare, .forward]
  let d : Array Layout.Formula := (Array.range 8).map fun c ↦ if c % 2 == 0 then dUnit c else spare
  let t0 ← Builder.region "keccak8/theta" theta
  let t1 ← Builder.region "keccak8/chi" chi
  let t2 ← Builder.region "keccak8/d" d
  modify fun s ↦ { s with t0, t1, t2 }

/-- A D unit of a `d` row (`D8::unit`): from the pool, else a new row's units 1 … 3 pooled. -/
def d8Unit : BM (Nat × Nat) := do
  match (← get).pool.back? with
  | some unit =>
    modify fun s ↦ { s with pool := s.pool.pop }
    pure unit
  | none =>
    let r ← row (← get).t2
    modify fun s ↦ { s with pool := s.pool ++ #[(r, 6), (r, 4), (r, 2)] }
    pure (r, 0)

/-- **D8t's Keccak-f of `input`** (`D8::permute`, index `64·lane + z`), whose caller reads lanes `0 .. lanes`: the
output's 1600 values, the last round making the Χ rows of those lanes' planes alone, the others `noneV`. -/
def permute8 (input : Array Bit) (lanes : Nat) : BM (Array Nat) := do
  let lastPlanes := (lanes + 4) / 5
  let mut rounds : Array (Array Nat × Array Nat) := #[]
  for j in [0:24] do
    let planes := if j == 23 then lastPlanes else 5
    let mut theta : Array Nat := #[]
    for _ in [0:320] do theta := theta.push (← row (← get).t0)
    let mut chi : Array Nat := #[]
    for _ in [0:64 * planes] do chi := chi.push (← row (← get).t1)
    rounds := rounds.push (theta, chi)
  for (theta, _) in rounds.reverse do
    for r in theta.reverse do offer r 7
  let mut a ← inputValues input
  for (j, (theta, chiRows)) in (List.range 24).zip rounds.toList do
    let planes := chiRows.size / 64
    let th := fun (x z : Nat) ↦ theta.getD (64 * x + z) 0
    for x in [0:5] do
      for z in [0:64] do
        for y in [0:5] do place (th x z) y (a.getD (64 * (x + 5 * y) + z) 0)
    let mut c : Array Nat := Array.replicate 320 0
    let mut c2 : Array Nat := Array.replicate 320 0
    for x in [0:5] do
      for z in [0:64] do
        c := c.set! (64 * x + z) (← produce (th x z) 5)
        c2 := c2.set! (64 * x + z) (← produce (th x z) 6)
    for x in [0:5] do
      for z in [0:64] do
        let k := 64 * x + z
        let (r, s) ← if k < chiRows.size then pure (chiRows.getD k 0, 5) else d8Unit
        place r s (c.getD (64 * ((x + 4) % 5) + z) 0)
        place r (s + 1) (c2.getD (64 * ((x + 1) % 5) + (z + 63) % 64) 0)
        let d ← produce r s
        place (th x z) 7 d
    for l in [0:25] do
      let (x, y) := (l % 5, l / 5)
      let (xp, yp) := (keccakPi l % 5, keccakPi l / 5)
      if yp < planes then
        for z in [0:64] do
          let v ← produce (th x z) y
          place (chiRows.getD (64 * yp + (z + rho l) % 64) 0) xp v
    let mut out : Array Nat := Array.replicate 1600 noneV
    for yp in [0:planes] do
      for z in [0:64] do
        let r := chiRows.getD (64 * yp + z) 0
        let iota ← if yp == 0 && rcBit j z then fresh true else produce r 6
        place r 7 iota
        for x in [0:5] do out := out.set! (64 * (x + 5 * yp) + z) (← produce r x)
    a := out
  return a

/-! ## S32 (`keccak32::S32`) -/

/-- **Where the table's cell (or role) `i` is in the row** (`at`, the block fold's layout: every product, χ's inside
a plane-row, in one half of the row): plane-rows 0, 1, 2 at `0 .. 15`, cell 30 (ι, or a spare) at 15, plane-rows
3, 4 at `16 .. 26`, cells `25 .. 30` (the sums, or the last round's ι bits) at `26 .. 31`, 31 itself. -/
def at32 (i : Nat) : Nat := if i ≤ 14 ∨ i = 31 then i else if i ≤ 29 then i + 1 else 15

/-- The table's roles (in its order) at their places in the row (`placed`). -/
def placed32 (roles : Array Layout.Formula) : Array Layout.Formula :=
  roles.zipIdx.foldl (fun out (r, i) ↦ out.set! (at32 i) r) (Array.replicate roles.size spare)

/-- The cell of `(x, y)`, lane `x + 5y`, placed. -/
def cell32 (x y : Nat) : Nat := at32 (x % 5 + 5 * y)

/-- `χ[x, y]` on a slice row's cells (`+ c_30` at `(0, 0)`, ι). -/
def chi32 (x y : Nat) : PolyBuilder :=
  let x := x % 5
  let p := (PolyBuilder.mk []).linear (cell32 x y) 1 |>.linear (cell32 (x + 2) y) 1
    |>.quadratic (cell32 (x + 1) y) (cell32 (x + 2) y) 1
  if x == 0 && y == 0 then p.linear (at32 30) 1 else p

/-- `Σ_y χ[x, y]`, or `Σ_y c_(x,y)` for the linear θ row. -/
def column32 (x : Nat) (lin : Bool) : PolyBuilder :=
  (List.range 5).foldl (fun p y ↦ if lin then p.linear (cell32 x y) 1 else p.add (chi32 x y)) (PolyBuilder.mk [])

/-- The roles of a `theta` (linear) or `slice` row. -/
def rows32 (lin : Bool) : Array Layout.Formula := Id.run do
  let mut roles : Array Layout.Formula := #[]
  for y in [0:5] do
    for x in [0:5] do
      let p := if lin then (PolyBuilder.mk []).linear (cell32 x y) 1 else chi32 x y
      roles := roles.push (expr ((p.add (column32 (x + 4) lin)).linear (at32 (25 + (x + 1) % 5)) 1))
  for x in [0:5] do roles := roles.push (expr (column32 x lin))
  return placed32 (roles ++ #[spare, spare])

/-- The roles of a `chi` row: five plane-rows `k`, `χ_x` at `5k + x` (`+ c_(25+k)` at `x = 0`), spares. -/
def chiRows32 : Array Layout.Formula := Id.run do
  let mut roles : Array Layout.Formula := #[]
  for k in [0:5] do
    for x in [0:5] do
      let (x1, x2) := (at32 (5 * k + (x + 1) % 5), at32 (5 * k + (x + 2) % 5))
      let p := (PolyBuilder.mk []).linear (at32 (5 * k + x)) 1 |>.linear x2 1 |>.quadratic x1 x2 1
      roles := roles.push (expr (if x == 0 then p.linear (at32 (25 + k)) 1 else p))
  return placed32 (roles ++ Array.replicate 7 spare)

/-- `S32::new`: the regions `keccak32/theta`, `keccak32/slice`, `keccak32/chi`. -/
def initS32 : BM Unit := do
  let t0 ← Builder.region "keccak32/theta" (rows32 true)
  let t1 ← Builder.region "keccak32/slice" (rows32 false)
  let t2 ← Builder.region "keccak32/chi" chiRows32
  modify fun s ↦ { s with t0, t1, t2 }

/-- **S32's Keccak-f of `input`** (`S32::permute`), whose caller reads lanes `0 .. lanes`: the output's 1600 values,
the last round making those lanes' planes alone, the others `noneV`. -/
def permute32 (input : Array Bit) (lanes : Nat) : BM (Array Nat) := do
  let planes := (lanes + 4) / 5
  let mut theta : Array Nat := #[]
  for _ in [0:64] do theta := theta.push (← row (← get).t0)
  let mut slices : Array (Array Nat) := #[]
  for _ in [0:23] do
    let mut rs : Array Nat := #[]
    for _ in [0:64] do rs := rs.push (← row (← get).t1)
    slices := slices.push rs
  let mut chiRows : Array Nat := #[]
  for _ in [0:(64 * planes + 4) / 5] do chiRows := chiRows.push (← row (← get).t2)
  let planeRow := fun (yp z : Nat) ↦ (chiRows.getD ((64 * yp + z) / 5) 0, (64 * yp + z) % 5)
  for (rs, j) in slices.zipIdx do
    for (r, z) in rs.zipIdx do
      if rcBit j z then offer r (at32 30)
      offer r (at32 31)
  for (r, i) in chiRows.zipIdx do
    for k in [0:5] do
      let n := 5 * i + k
      if n < 64 * planes && n / 64 == 0 && rcBit 23 (n % 64) then offer r (at32 (25 + k))
    offer r (at32 30)
    offer r (at32 31)
  for r in theta.reverse do
    offer r (at32 30)
    offer r (at32 31)
  let a ← inputValues input
  for z in [0:64] do
    for l in [0:25] do place (theta.getD z 0) (at32 l) (a.getD (64 * l + z) 0)
  let mut rows := theta
  for j in [0:24] do
    if j > 0 then
      for z in [0:64] do
        let iota ← if rcBit (j - 1) z then fresh true else produce (rows.getD z 0) (at32 30)
        place (rows.getD z 0) (at32 30) iota
    let mut sums : Array (Array Nat) := #[]
    for z in [0:64] do
      let mut sz : Array Nat := #[]
      for x in [0:5] do sz := sz.push (← produce (rows.getD z 0) (at32 (25 + x)))
      sums := sums.push sz
    for z in [0:64] do
      for x in [0:5] do place (rows.getD ((z + 1) % 64) 0) (at32 (25 + x)) ((sums.getD z #[]).getD x 0)
    for z in [0:64] do
      for l in [0:25] do
        let (xp, yp, zp) := (keccakPi l % 5, keccakPi l / 5, (z + rho l) % 64)
        if j < 23 then
          let v ← produce (rows.getD z 0) (at32 l)
          place ((slices.getD j #[]).getD zp 0) (cell32 xp yp) v
        else if yp < planes then
          let v ← produce (rows.getD z 0) (at32 l)
          let (r, k) := planeRow yp zp
          place r (at32 (5 * k + xp)) v
    if j < 23 then rows := slices.getD j #[]
  let mut out : Array Nat := Array.replicate 1600 noneV
  for yp in [0:planes] do
    for z in [0:64] do
      let (r, k) := planeRow yp z
      let iota ← if yp == 0 && rcBit 23 z then fresh true else produce r (at32 (25 + k))
      place r (at32 (25 + k)) iota
      for x in [0:5] do out := out.set! (64 * (x + 5 * yp) + z) (← produce r (at32 (5 * k + x)))
  return out

/-! ## The sponge (`keccak::Sponge`) -/

/-- Keccak-256's rate in bits. -/
def rateBits : Nat := 1088

/-- `Sponge::new`: the template's regions (by the rows' width), then the `xor` region. -/
def initSponge : BM Unit := do
  if (← width) == 32 then initS32 else initD8
  initXors

/-- The template's permutation. -/
def permuteT (input : Array Bit) (lanes : Nat) : BM (Array Nat) := do
  if (← width) == 32 then permute32 input lanes else permute8 input lanes

/-- `s ⊕ v`, `s` a state bit: at `v`'s own XOR slot if it has one unused, else in an XOR unit (`Sponge::xor`). -/
def spongeXor (st v : Nat) : BM Nat := do
  match (← get).fused.get? v with
  | some (r, role) =>
    modify fun s ↦ { s with fused := s.fused.erase v }
    place r role st
    produce r role
  | none => xorUnit st v

/-- Every unused XOR slot of a fused bit gets a fresh zero, in slot order, then the `one` region is closed
(`Sponge::close_fused`). -/
def closeFused : BM Unit := do
  let slots := ((← get).fused.toArray.map (·.2)).qsort fun a b ↦ a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  modify fun s ↦ { s with fused := {} }
  for (r, role) in slots do
    let z ← fresh false
    place r role z
  closeOnes

/-- **The sponge's blocks `blocks` of `message`** (pad10*1 after its last bit, its first byte `pad`: Keccak's `0x01`,
SHAKE's `0x1F`) from `state` (`none`: a fresh sponge, its first block the input itself), the last permutation making
`lanes` lanes, a later block the whole state (`Sponge::absorb`). -/
def absorb (pad : UInt8) (state : Option (Array Nat)) (message : Array Bit) (blocks : List Nat) (lanes : Nat) :
    BM (Array Nat) := do
  let total := message.size / rateBits + 1
  let paddedLen := total * rateBits
  let bitOf := fun (i : Nat) ↦
    if i < message.size then message.getD i .zero
    else if (i < message.size + 8 && (pad >>> (i - message.size).toUInt8) &&& 1 == 1) || i == paddedLen - 1 then
      Bit.one
    else Bit.zero
  let last := blocks.getLast?.getD 0
  let mut state := state
  for block in blocks do
    let mut input : Array Bit := Array.replicate 1600 .zero
    match state with
    | none =>
      for i in [0:rateBits] do input := input.set! i (bitOf (block * rateBits + i))
    | some st =>
      for i in [0:1600] do
        let bit := if i < rateBits then bitOf (block * rateBits + i) else .zero
        let x ← match bit with
          | .v v => spongeXor (st.getD i 0) v
          | .zero => pure (st.getD i 0)
          | .one => do xorUnit (st.getD i 0) (← fresh true)
        input := input.set! i (.v x)
    reserveOnes (iotaOnes + (input.toList.filter (· == .one)).length)
    let read := if block == last then lanes else 25
    let out ← permuteT input read
    modify fun s ↦ { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - (read + 4) / 5) }
    state := some out
  return state.getD #[]

/-- A fresh sponge on `message` (bits in byte order, low bit first) with the padding byte `pad`: its first `lanes`
lanes after the last permutation, `64 · lanes` values (`Sponge::sponge_lanes`). -/
def spongeLanes (pad : UInt8) (message : Array Bit) (lanes : Nat) : BM (Array Nat) := do
  let st ← absorb pad none message (List.range (message.size / rateBits + 1)) lanes
  return st.extract 0 (64 * lanes)

/-- Keccak-256's sponge on `message`: its first `lanes` lanes (`Sponge::keccak256_lanes`). -/
def keccak256Lanes (message : Array Bit) (lanes : Nat) : BM (Array Nat) := spongeLanes 0x01 message lanes

/-- `CHAIN_PAD`: the transcript chain's padding byte, SHAKE256's (`transcript::CHAIN_PAD`). -/
def chainPad : UInt8 := 0x1F

/-- `STATE_LANES`: the transcript chain's 40-byte state in lanes (`transcript::STATE_BYTES / 8`). -/
def stateLanes : Nat := 5

/-- **The transcript chain's hash** (`Sponge::chain_lanes`, `transcript::chain_rate`): SHAKE256's sponge on
`message`, its first `lanes` lanes (`5 ≤ lanes ≤ 17`: the 40-byte state, then the rest of the rate). -/
def chainLanes (message : Array Bit) (lanes : Nat) : BM (Array Nat) := spongeLanes chainPad message lanes

/-- Keccak-256's digest bits (`Sponge::keccak256`). -/
def keccak256 (message : Array Bit) : BM (Array Nat) := keccak256Lanes message 4

/-- A byte's bits, low first, as constants. -/
def byteBits (b : UInt8) : List Bit := (List.range 8).map fun j ↦ if (b >>> j.toUInt8) &&& 1 == 1 then .one else .zero

/-- Bytes' bits, in byte order, as constants. -/
def constantBits (bytes : Bytes) : Array Bit := (bytes.flatMap byteBits).toArray

/-- **`K320(m)`** (`Sponge::k320`): `keccak256(m ‖ 0x00) ‖ keccak256(m ‖ 0x01)[0..8]`, the blocks within `m` absorbed
once and the second hash's last block reading copies of that state; with one block, the second hash reads copies of
the message's values. -/
def k320 (message : Array Bit) : BM (Array Nat) := do
  let m0 := message ++ constantBits [0]
  let m1 := message ++ constantBits [1]
  let blocks := m0.size / rateBits + 1
  let shared := min (message.size / rateBits) (blocks - 1)
  let (first, second) ← if shared == 0 then do
      let m1 ← m1.mapM fun bit ↦ match bit with
        | .v v => do pure (Bit.v (← copy v))
        | c => pure c
      pure (← keccak256 m0, ← keccak256 m1)
    else do
      let st ← absorb 0x01 none message (List.range shared) 25
      let copied ← st.mapM copy
      let s0 ← absorb 0x01 (some st) m0 ((List.range (blocks - shared)).map (shared + ·)) 4
      let s1 ← absorb 0x01 (some copied) m1 ((List.range (blocks - shared)).map (shared + ·)) 4
      pure (s0.extract 0 256, s1.extract 0 256)
  return first.extract 0 256 ++ second.extract 0 64

end Spec.Pi2.Compile

end
