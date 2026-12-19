-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Transcribed from `crates/leanvm/rec/src/circuit/keccak8.rs`
-- (`D8::new`, `D8::unit`, `D8::permute`); the round constants, rotations and lane permutation are Keccak's (FIPS 202).
import RecCircuit.D8Roles

/-!
# D8t's Keccak-f in the builder's monad (`keccak8.rs`)

`Builder.permute8` is `D8::permute`: the rows of each round (320 Θ rows, `64 · planes` Χ rows), the input's constants in
the Θ rows' spare role 7, then per round the placements (`place`) and pushes (`produce`) of the Rust's loops, the D
units of the last round's Χ rows that are not made taken from `d` rows. It records the values by round (`Keccak8T`),
which the checker (`D8Check.lean`) reads against the final view.
-/

namespace RecCircuit

open Primitives PcsCircuit PcsCircuit.Builder LeanVM.Parameters

namespace Builder

/-- `D8::new`: registers the three regions. -/
def initD8 : BM Unit := do
  need ((← width) == 8) "D8t's rows are 8 positions"
  let th ← region "keccak8/theta" D8.thetaRoles
  let chi ← region "keccak8/chi" D8.chiRoles
  let d ← region "keccak8/d" D8.dRoles
  modify fun s => { s with th8 := th, chi8 := chi, d8 := d }

/-- `D8::unit`: a D unit of a `d` row (the pool is a stack; a new row's units 1, 2, 3 are pushed in reverse order). -/
def unit8 : BM (ℕ × ℕ) := do
  let s ← get
  match s.pool8.back? with
  | some u =>
    modify fun s => { s with pool8 := s.pool8.pop }
    pure u
  | none => do
    let r ← row s.d8
    modify fun s => { s with pool8 := s.pool8 ++ #[(r, 6), (r, 4), (r, 2)] }
    pure (r, 0)

/-- The ones ι takes in a permutation: `RC`'s set bits over the 24 rounds (86). -/
def iotaOnes : ℕ := (List.range 24).foldl (fun a j => a + ((List.range 64).filter fun z => (keccakRC.getD j 0).toNat.testBit z).length) 0

/-- **D8t's Keccak-f of `input`** (`D8::permute`), whose caller reads lanes `0 .. lanes`. The ones it takes (ι's and the
input's) are reserved first (`Sponge::absorb`: they are made before its rows, which are consecutive). -/
def permute8 (input : Array Bit) (lanes : ℕ) : BM (Array Val) := do
  need (input.size == 1600) "a permutation's input is 1600 bits"
  need (1 ≤ lanes && lanes ≤ 25) "a permutation's lanes read"
  let lastPlanes := (lanes + 4) / 5
  reserveOnes (iotaOnes + (input.toList.filter fun x => x == .one).length)
  -- Every round's rows first.
  let mut rounds : Array (Array ℕ × Array ℕ) := #[]
  for j in [0:24] do
    let planes := if j == 23 then lastPlanes else 5
    let mut th : Array ℕ := #[]
    for _ in [0:320] do th := th.push (← row (← get).th8)
    let mut ch : Array ℕ := #[]
    for _ in [0:64 * planes] do ch := ch.push (← row (← get).chi8)
    rounds := rounds.push (th, ch)
  for (th, _) in rounds.reverse do
    for r in th.reverse do offer r 7
  let mut a : Array Val := #[]
  for x in input do
    a := a.push (← match x with
      | .v v => pure v
      | .zero => fresh 0
      | .one => fresh 1)
  let mut trA : Array (Array Val) := #[a]
  let mut trC : Array (Array Val) := #[]
  let mut trC2 : Array (Array Val) := #[]
  let mut trD : Array (Array Val) := #[]
  let mut trB : Array (Array Val) := #[]
  let mut trIO : Array (Array Val) := #[]
  for j in [0:24] do
    let (th, ch) := rounds.getD j default
    let planes := ch.size / 64
    -- Θ row of column `(x, z)`: `th[64 x + z]`; Χ row of `(y', z')`: `ch[64 y' + z']`.
    for x in [0:5] do
      for z in [0:64] do
        for y in [0:5] do
          place (th.getD (64 * x + z) 0) y (a.getD (64 * (x + 5 * y) + z) 0)
    let mut c : Array Val := Array.replicate 320 0
    let mut c2 : Array Val := Array.replicate 320 0
    for x in [0:5] do
      for z in [0:64] do
        c := c.set! (64 * x + z) (← produce (th.getD (64 * x + z) 0) 5)
        c2 := c2.set! (64 * x + z) (← produce (th.getD (64 * x + z) 0) 6)
    let mut d : Array Val := Array.replicate 320 0
    for x in [0:5] do
      for z in [0:64] do
        let k := 64 * x + z
        let (r, s) ← if k < ch.size then pure (ch.getD k 0, 5) else unit8
        place r s (c.getD (64 * ((x + 4) % 5) + z) 0)
        place r (s + 1) (c2.getD (64 * ((x + 1) % 5) + (z + 63) % 64) 0)
        let dv ← produce r s
        d := d.set! k dv
        place (th.getD k 0) 7 dv
    let mut bs : Array Val := Array.replicate 1600 NONE
    for l in [0:25] do
      let (x, y) := (l % 5, l / 5)
      let (xp, yp) := (PI l % 5, PI l / 5)
      if yp < planes then
        for z in [0:64] do
          let v ← produce (th.getD (64 * x + z) 0) y
          bs := bs.set! (64 * l + z) v
          place (ch.getD (64 * yp + (z + rho l) % 64) 0) xp v
    let mut out : Array Val := Array.replicate 1600 NONE
    let mut io : Array Val := Array.replicate 320 NONE
    let rc := keccakRC.getD j 0
    for yp in [0:planes] do
      for z in [0:64] do
        let r := ch.getD (64 * yp + z) 0
        -- ι's bit at cell 7, read by role 0: a one, or the row's own spare zero (role 6).
        let iota ← if yp == 0 && rc >>> z.toUInt64 &&& 1 == 1 then fresh 1 else produce r 6
        place r 7 iota
        io := io.set! (64 * yp + z) iota
        for x in [0:5] do
          out := out.set! (64 * (x + 5 * yp) + z) (← produce r x)
    trC := trC.push c
    trC2 := trC2.push c2
    trD := trD.push d
    trB := trB.push bs
    trIO := trIO.push io
    a := out
    trA := trA.push a
  modify fun s => { s with keccaks8 := s.keccaks8.push ⟨trA, trC, trC2, trD, trB, trIO, lastPlanes⟩ }
  return a

/-- **Keccak-256's sponge over D8t's Keccak-f** (`Sponge::keccak256_lanes` with `D8`): `keccak256Lanes`, its permutations
`permute8` (their traces in `keccaks8`; the sponge's `perms` index them). -/
def keccak256Lanes8 (message : Array Bit) (lanes : ℕ) : BM (Array Val) := do
  need (4 ≤ lanes && lanes ≤ 17) "the digest's lanes and the rate's"
  need (message.size % 8 == 0) "whole bytes"
  let blocks := message.size / RATE_BITS + 1
  let paddedLen := blocks * RATE_BITS
  let bitOf := fun (i : ℕ) => if i < message.size then message.getD i .zero
    else if i == message.size || i == paddedLen - 1 then Bit.one else Bit.zero
  let mut state : Array Val := #[]
  let mut perms : Array ℕ := #[]
  let mut inputs : Array (Array Bit) := #[]
  for block in [0:blocks] do
    let mut input : Array Bit := Array.replicate 1600 .zero
    for i in [0:RATE_BITS] do
      let bit := bitOf (block * RATE_BITS + i)
      if block == 0 then
        input := input.set! i bit
      else
        let x ← match bit with
          | .v v => xor (state.getD i 0) v
          | .zero => pure (state.getD i 0)
          | .one => do
            let one ← fresh 1
            xor (state.getD i 0) one
        input := input.set! i (.v x)
    if block > 0 then
      for i in [RATE_BITS:1600] do
        input := input.set! i (.v (state.getD i 0))
    inputs := inputs.push input
    perms := perms.push (← get).keccaks8.size
    let read := if block + 1 == blocks then lanes else 25
    state ← permute8 input read
    modify fun s => { s with permutations := s.permutations + 1, planesUnmade := s.planesUnmade + (5 - (read + 4) / 5) }
  let out := state.extract 0 (64 * lanes)
  need (!out.contains NONE) "the lanes asked for are made"
  let digest := out.extract 0 256
  modify fun s => { s with sponges := s.sponges.push ⟨message, perms, inputs, digest, lanes, out⟩ }
  return out

/-- The sponge over the rows' Keccak-f: D8t's in rows of 8, D16v's otherwise. -/
def keccak256LanesW (message : Array Bit) (lanes : ℕ) : BM (Array Val) := do
  if (← width) == 8 then keccak256Lanes8 message lanes else keccak256Lanes message lanes

/-- Keccak-256 of `message` over the rows' Keccak-f (`Sponge::keccak256`). -/
def keccak256W (message : Array Bit) : BM (Array Val) := keccak256LanesW message 4

end Builder

end RecCircuit
