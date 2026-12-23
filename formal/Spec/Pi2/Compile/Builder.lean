module

public import Spec.Pi2.Compile.Graph

/-!
# π2's compiler: the layout framework

`crates/leanvm/rec/src/circuit/layout.rs`: `PolyBuilder`, `Builder` (regions, rows, placed and produced values),
`Units`, `pad`, `pad_counts` and `Builder::finish` (the rows laid out in blocks, `σ` from where each value is placed).
The builder's state also holds every unit kind's (`units.rs`, `keccak.rs`, `keccak8.rs`, `keccak32.rs`), the Rust's
structs flattened into one state. The circuit is a function of the graph: the witness's words, which the Rust's
`finish` also computes, and the Rust's assertions (a panic is a compiler bug, none on π1's graphs) are not
transcribed.
-/

@[expose] public section

namespace Spec.Pi2.Compile

open LeanVM.Parameters Spec.Pi2.Layout

/-- `u32::MAX`: no value (`NONE`), a free value's producer (`FREE`), an output bit not made (`UNMADE`). -/
def noneV : Nat := 4294967295

/-- The marker of a linear term in `PolyBuilder`'s keys (`u8::MAX`). -/
def linearKey : Nat := 255

/-! ## `PolyBuilder` -/

/-- `Σ coefficient · cell` and `Σ coefficient · cell_a · cell_b`, keyed by `(a, b)` in increasing order (a linear
term's `b` is `linearKey`), equal terms cancelling (`PolyBuilder`, a `BTreeMap`). -/
structure PolyBuilder where
  terms : List ((Nat × Nat) × UInt64) := []
  deriving Inhabited

namespace PolyBuilder

/-- `(a, b) < (a', b')` lexicographically. -/
def keyLt (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- `*terms.entry(key).or_insert(0) ^= k`. -/
def insertTerm (key : Nat × Nat) (k : UInt64) : List ((Nat × Nat) × UInt64) → List ((Nat × Nat) × UInt64)
  | [] => [(key, k)]
  | (key', v) :: rest =>
    if key' == key then (key', v ^^^ k) :: rest
    else if keyLt key key' then (key, k) :: (key', v) :: rest
    else (key', v) :: insertTerm key k rest

/-- `add_linear`. -/
def linear (p : PolyBuilder) (cell : Nat) (k : UInt64) : PolyBuilder := ⟨insertTerm (cell, linearKey) k p.terms⟩

/-- `add_quadratic`: the cells ordered. -/
def quadratic (p : PolyBuilder) (a b : Nat) (k : UInt64) : PolyBuilder := ⟨insertTerm (min a b, max a b) k p.terms⟩

/-- `add`: another polynomial's terms. -/
def add (p other : PolyBuilder) : PolyBuilder := ⟨other.terms.foldl (fun acc t ↦ insertTerm t.1 t.2 acc) p.terms⟩

/-- `build`: the nonzero terms, linear and quadratic apart, in key order. -/
def build (p : PolyBuilder) : Poly where
  linear := p.terms.filterMap fun ((a, b), k) ↦ if k == 0 || b != linearKey then none else some (a, ⟨k⟩)
  quadratic := p.terms.filterMap fun ((a, b), k) ↦ if k == 0 || b == linearKey then none else some (a, b, ⟨k⟩)
  constant := 0

end PolyBuilder

/-- `W` forwards (`layout::forwards`). -/
def forwards (w : Nat) : Array Layout.Formula := Array.replicate w .forward

/-- An expression of a built polynomial. -/
def expr (p : PolyBuilder) : Layout.Formula := .expr p.build

/-! ## The state -/

/-- `Units`: units of `size` consecutive roles, `perRow` to a row of one region. -/
structure Units where
  region : Nat
  size : Nat
  perRow : Nat
  row : Nat
  used : Nat
  deriving Inhabited

/-- `Units::new`. -/
def Units.new (region size perRow : Nat) : Units := ⟨region, size, perRow, 0, perRow⟩

/-- The builder and every unit kind's state. -/
structure St where
  logWidth : Nat
  regions : Array Region := #[]
  regionIndex : Std.HashMap String Nat := {}
  rowRegion : Array Nat := #[]
  /-- Per position (creation row · W + role): the value placed there, or `noneV`. -/
  cell : Array Nat := #[]
  /-- Per position: the value its slot produces, or `noneV`. -/
  produced : Array Nat := #[]
  /-- The nonzero `κ`, by creation position. -/
  kappa : Array (Nat × K) := #[]
  /-- The ports' sources, by creation position. -/
  portSrc : Array (Nat × Source) := #[]
  /-- Per value: its producing position, or `noneV` (free). -/
  producer : Array Nat := #[]
  calls : List (List CallWord) := []
  hashed : List Nat := []
  narrow : List Nat := []
  -- `keccak::Constants`
  constUnits : Option Units := none
  spare : Array (Nat × Nat) := #[]
  oneRegion : Option Nat := none
  oneRows : Nat := 0
  ones : Array Nat := #[]
  -- `keccak::Xors`
  xorUnits : Units := default
  -- `keccak8::D8` or `keccak32::S32`: the template's three regions, `D8`'s pool of D units.
  t0 : Nat := 0
  t1 : Nat := 0
  t2 : Nat := 0
  pool : Array (Nat × Nat) := #[]
  -- `keccak::Sponge`
  permutations : Nat := 0
  planesUnmade : Nat := 0
  fused : Std.HashMap Nat (Nat × Nat) := {}
  -- `units::Bools`
  bitCopied : Units := default
  bitFused : Option Units := none
  -- `units::Packer`
  packTop : Units := default
  packNext : Units := default
  packZero : Option Nat := none
  -- `units::Arith` (its `Copies` its own) and the compiler's `Copies`
  ended : Array Units := #[]
  arithCopies : Units := default
  copies : Units := default
  -- `units::Ports`: ports of 3, 4 and 5 limbs
  portUnits : Array (Option Units) := #[none, none, none]
  deriving Inhabited

/-- The builder's monad. -/
abbrev BM := StateM St

namespace Builder

/-- `W`. -/
def width : BM Nat := return 2 ^ (← get).logWidth

/-- Register a region type, once per name (`Builder::region`). -/
def region (name : String) (roles : Array Layout.Formula) : BM Nat := modifyGet fun s ↦
  match s.regionIndex.get? name with
  | some r => (r, s)
  | none =>
    let r := s.regions.size
    (r, { s with regions := s.regions.push ⟨name, roles.toList⟩, regionIndex := s.regionIndex.insert name r })

/-- A new row of `region` (`Builder::row`). -/
def row (region : Nat) : BM Nat := modifyGet fun s ↦
  let w := 2 ^ s.logWidth
  (s.rowRegion.size, { s with
    rowRegion := s.rowRegion.push region
    cell := s.cell ++ Array.replicate w noneV
    produced := s.produced ++ Array.replicate w noneV })

/-- The rows made. -/
def rows : BM Nat := return (← get).rowRegion.size

/-- Place `value` at `(row, role)` (`Builder::place`). -/
def place (row role value : Nat) : BM Unit := modify fun s ↦
  { s with cell := s.cell.set! (row * 2 ^ s.logWidth + role) value }

/-- The value the slot at `(row, role)` pushes (`Builder::produce`, `produce_given`). -/
def produce (row role : Nat) : BM Nat := modifyGet fun s ↦
  let p := row * 2 ^ s.logWidth + role
  let v := s.producer.size
  (v, { s with producer := s.producer.push p, produced := s.produced.set! p v })

/-- A free value (`Builder::free`). -/
def free : BM Nat := modifyGet fun s ↦ (s.producer.size, { s with producer := s.producer.push noneV })

/-- `κ` at a slot (`Builder::set_kappa`: nothing for `0`). -/
def setKappa (row role : Nat) (k : K) : BM Unit := modify fun s ↦
  if k = 0 then s else { s with kappa := s.kappa.push (row * 2 ^ s.logWidth + role, k) }

/-- The port at `(row, role)` binds `source` (`Builder::port`). -/
def port (row role : Nat) (source : Source) : BM Unit := modify fun s ↦
  { s with portSrc := s.portSrc.push (row * 2 ^ s.logWidth + role, source) }

end Builder

/-- The next unit: the units' state after it, its row and first role (`Units::next`). -/
def Units.next (u : Units) : BM (Units × Nat × Nat) := do
  let u ← if u.used == u.perRow then do pure { u with row := ← Builder.row u.region, used := 0 } else pure u
  return ({ u with used := u.used + 1 }, u.row, u.used * u.size)

/-! ## Placement (`pad`, `pad_counts`) -/

/-- The set bits of `c < 2^64`. -/
def popcount (c : Nat) : Nat := (List.range 64).countP fun b ↦ c / 2 ^ b % 2 == 1

/-- The smallest count `≥ c` with at most `k` binary digits (`pad`). -/
def pad (c k : Nat) : Nat :=
  if popcount c ≤ k then c else
    let (kept, low) := (List.range 64).reverse.foldl (fun (kept, low) bit ↦
      if c / 2 ^ bit % 2 == 1 && popcount kept < k then (kept + 2 ^ bit, 2 ^ bit) else (kept, low)) (0, 0)
    kept + low

/-- The least power of two `≥ n` (`next_power_of_two`). -/
def nextPow2 (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1) + 1)

/-- A region's next step at `k` digits (`pad_counts`'s `step`): the digit count `j > k` of the best rate
`(pad c k − pad c j) / (j − k) / roles` (`f64`, the first of equal rates), from `(k + 1, f64::MIN)`. -/
def padStep (c roles k : Nat) : Nat × Float :=
  ((List.range (popcount c - k)).map (k + 1 + ·)).foldl (fun best j ↦
    let rate := Float.ofNat (pad c k - pad c j) / Float.ofNat (j - k) / Float.ofNat (max roles 1)
    if rate > best.2 then (j, rate) else best) (k + 1, -1.7976931348623157e308)

/-- **Each region's rows padded to fewer blocks** within the `2^L` rows the unpadded layout needs (`pad_counts`):
greedily, the region whose next step has the best rate (the last of equal rates, `max_by`); port regions not padded. -/
def padCounts (count : Array Nat) (regions : Array Region) : Array Nat :=
  let total := count.foldl (· + ·) 0
  let budget := nextPow2 (max total 1)
  let roles := regions.map fun r ↦ (r.roles.filter (· != .forward)).length
  let isPort := fun r ↦ (regions.getD r default).roles.any fun f ↦ match f with | .port _ => true | _ => false
  let k0 : Array Nat := (List.range count.size).toArray.map fun r ↦
    let c := count.getD r 0
    if isPort r || roles.getD r 0 == 0 then popcount c else min (popcount c) 1
  let rowsOf := fun (k : Array Nat) ↦ (List.range count.size).foldl (fun acc r ↦ acc + pad (count.getD r 0) (k.getD r 0)) 0
  let step := fun (k : Array Nat) (r : Nat) ↦ padStep (count.getD r 0) (roles.getD r 0) (k.getD r 0)
  -- Each step adds a digit to a region: at most 64 a region.
  let k := (List.range (64 * count.size + 1)).foldl (fun k _ ↦
    if rowsOf k ≤ budget then k else
      match (List.range count.size).filter (fun r ↦ k.getD r 0 < popcount (count.getD r 0)) with
      | [] => k
      | c :: cs =>
        let best := cs.foldl (fun best r ↦ if (step k best).2 ≤ (step k r).2 then r else best) c
        k.set! best (step k best).1) k0
  (List.range count.size).toArray.map fun r ↦ pad (count.getD r 0) (k.getD r 0)

/-! ## `finish` -/

/-- A formula's kind: `0` a forward, `1` an expression slot, `2` a port. -/
def formulaKind : Layout.Formula → Nat
  | .forward => 0
  | .expr _ => 1
  | .port _ => 2

/-- What `finish` returns besides the circuit: the used positions (`Stats::positions_used`). -/
structure Finished where
  circuit : Layout.Circuit
  positionsUsed : Nat
  deriving Inhabited

/-- **Lay the rows out and derive `σ`** (`Builder::finish`, without the words and the checks): junk values for placed
slots nobody asked for; the regions' rows in aligned blocks (`pad_counts`, the largest first); ports in final position
order, port `J` pushing to `N + J`; each produced value's chain producer → its forwards → its end (its slot placement,
or the next free end); a free value's forwards in a cycle; every other position a self-loop. -/
def finish : BM Finished := do
  let w := 2 ^ (← get).logWidth
  let kinds : Array (Array Nat) := (← get).regions.map fun r ↦ (r.roles.map formulaKind).toArray
  let total := (← get).rowRegion.size * w
  -- Junk: a placed slot whose push nobody asked for still pushes.
  for p in [0:total] do
    modify fun s ↦
      if (kinds.getD (s.rowRegion.getD (p / w) 0) #[]).getD (p % w) 0 == 1 && s.produced.getD p 0 == noneV &&
          s.cell.getD p 0 != noneV then
        { s with producer := s.producer.push p, produced := s.produced.set! p s.producer.size }
      else s
  let s ← get
  return Id.run do
    let values := s.producer.size
    let kindOf := fun (p : Nat) ↦ (kinds.getD (s.rowRegion.getD (p / w) 0) #[]).getD (p % w) 0
    -- Each value's slot placement and forwards.
    let mut slotEnd : Array Nat := Array.replicate values noneV
    let mut fwds : Array (Array Nat) := Array.replicate values #[]
    for p in [0:total] do
      let v := s.cell.getD p 0
      if v != noneV then
        match kindOf p with
        | 0 => fwds := fwds.modify v (·.push p)
        | 1 => slotEnd := slotEnd.set! v p
        | _ => pure ()
    -- Placement: blocks by region, largest first.
    let mut count : Array Nat := Array.replicate s.regions.size 0
    for r in s.rowRegion do count := count.modify r (· + 1)
    let padded := padCounts count s.regions
    let mut wanted : Array (Nat × Nat) := #[]
    for r in [0:padded.size] do
      for bit in [0:64] do
        if padded.getD r 0 / 2 ^ bit % 2 == 1 then wanted := wanted.push (bit, r)
    wanted := wanted.qsort fun a b ↦ a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)
    let mut blocks : Array Block := #[]
    let mut regionStarts : Array (Array (Nat × Nat)) := Array.replicate s.regions.size #[]
    let mut next := 0
    for (bit, r) in wanted do
      blocks := blocks.push ⟨next, bit, r⟩
      regionStarts := regionStarts.modify r (·.push (next, 2 ^ bit))
      next := next + 2 ^ bit
    let logN := Nat.log2 (nextPow2 (max next 1)) + s.logWidth
    let n := 2 ^ logN
    let mut rowMap : Array Nat := Array.emptyWithCapacity s.rowRegion.size
    let mut cursor : Array (Nat × Nat) := Array.replicate s.regions.size (0, 0)
    for r in s.rowRegion do
      let (b, off) := cursor.getD r (0, 0)
      let (start, len) := (regionStarts.getD r #[]).getD b (0, 0)
      rowMap := rowMap.push (start + off)
      cursor := cursor.set! r (if off + 1 == len then (b + 1, 0) else (b, off + 1))
    let fpos := fun (p : Nat) ↦ rowMap.getD (p / w) 0 * w + p % w
    -- Ports, in final position order.
    let ports : Array Port := (s.portSrc.map fun (p, source) ↦ (⟨fpos p, source⟩ : Port)).qsort
      fun a b ↦ a.position < b.position
    -- σ: self-loops, the ports' tags, then the chains.
    let mut sigma : Array Nat := Array.range n
    for (port, j) in ports.zipIdx do
      sigma := sigma.set! port.position (n + j)
    let mut freeEnds : Array Nat := #[]
    for p in [0:total] do
      if kindOf p == 1 && s.cell.getD p 0 == noneV && s.produced.getD p 0 != noneV then
        freeEnds := freeEnds.push p
    let mut endOf := slotEnd
    let mut nextEnd := 0
    for v in [0:values] do
      if s.producer.getD v 0 != noneV && endOf.getD v 0 == noneV then
        endOf := endOf.set! v (freeEnds.getD nextEnd noneV)
        nextEnd := nextEnd + 1
    for v in [0:values] do
      let chain := fwds.getD v #[]
      if s.producer.getD v 0 == noneV then
        for k in [0:chain.size] do
          sigma := sigma.set! (fpos (chain.getD k 0)) (fpos (chain.getD ((k + 1) % chain.size) 0))
      else
        let mut at_ := s.producer.getD v 0
        for f in chain do
          sigma := sigma.set! (fpos at_) (fpos f)
          at_ := f
        sigma := sigma.set! (fpos at_) (fpos (endOf.getD v 0))
    let kappa := (s.kappa.map fun (p, k) ↦ (fpos p, k)).qsort fun a b ↦ a.1 < b.1
    return ⟨{ logN, logWidth := s.logWidth, regions := s.regions.toList, blocks := blocks.toList, sigma
              kappa := kappa.toList, ports := ports.toList, calls := s.calls, hashed := s.hashed
              narrow := s.narrow }, total⟩

end Spec.Pi2.Compile

end
