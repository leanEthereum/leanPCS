module

public import Spec.VerifierCircuit.Class
public import Spec.VerifierCircuit.Bus
public import Std.Data.TreeSet

/-! # Stacking for a range of classes

The sizes that the layout of the class derives from its announced sizes, and the place of each committed column in the
stack and of each bus block in its side's leaf cube. A size that each class of the range shares is a constant and
records no gate.
-/

@[expose] public section

namespace Spec.VerifierCircuit.Universal

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout)

attribute [local instance] lexOrd

/-- A kappa as a source and an offset. The kappa is the value of the source plus the offset. Source 0 is the constant
0, source 1 the memory log and source `2 + t` the height of table `t`. -/
abbrev Source := Nat × Nat

/-- A block of `2^kappa` words in the stack or in a bus side. It holds the source of its kappa, `x^index` with `x` the
generator of `K`, and the index of the class. -/
structure Block where
  kappa : Source
  power : Val
  index : Nat

/-- The words of blocks laid end to end. It holds `x^total`, the total of the class, and the totals of the least and the
largest class of the range. -/
structure Total where
  power : Val
  value : Nat
  low : Nat
  high : Nat

/-- The kappa of a source. It holds its one-hot, the mask `[k < kappa]` for `k` below its largest value, and
`x^(2^kappa)`. -/
structure Kappa where
  oneHot : OneHot
  mask : List Val
  step : Val

/-- The sizes that the layout of the class derives from its announced sizes. These are the stack log, the level-0 lanes
and the bus depth, and the block of each column and of each bus block. -/
structure Stacking where
  stack : OneHot
  lanes : OneHot
  depth : OneHot
  kappas : Std.TreeMap Source Kappa
  /-- `none` for a column that nothing commits. -/
  columns : List (Option Block)
  /-- The blocks of the push side, which are those of the pull side, and of the count side. -/
  sides : Vector (List Block) 2

/-- The kappa of each source, and the comparisons of two kappas, each recorded once. -/
structure Order where
  kappas : Std.TreeMap Source Kappa
  compared : Std.TreeMap (Source × Source) Val

/-- The source of the kappa of each column, `none` for a column with no block of its own in the stack. The bytecode's
count column takes the offset `logBytecode` on source 0. -/
def columnKappaSources (logBytecode : Nat) : List (Option Source) :=
  let globals : List Source :=
    [(1, 0), (1, 0), (1, 0), (1, 0), (0, logBytecode), (2 + LeanVM.Protocol.Verifier.opKeccak,
        LeanVM.Protocol.Verifier.qkeccakSlotBits)]
  let sources := globals ++ LeanVM.Protocol.Verifier.tables.zipIdx.flatMap fun (t, table) => List.replicate t.width (2
      + table, 0)
  sources.zipIdx.map fun (source, column) =>
    if (LeanVM.Protocol.Verifier.keccakSlot column).isSome ∨ column ∈ LeanVM.Protocol.Verifier.keccakVirtualColumns
        then none else some source

/-- The sources of the kappas of the bus blocks in side order (push, pull, count). Each side has the framework blocks
(state, public input, memory, bytecode) first and then the blocks of each table. -/
def blockKappaSources (logBytecode : Nat) : List Source :=
  let framework : List Source := [(0, 0), (0, 1), (1, 0), (0, logBytecode)]
  let blocks := fun (count : LeanVM.Protocol.Verifier.Table → Nat) =>
    LeanVM.Protocol.Verifier.tables.flatMap fun table => List.replicate (count table) (2 + table.opcode, 0)
  (framework ++ blocks (·.flushes.push.length)) ++ (framework ++ blocks (·.flushes.pull.length)) ++
    blocks (·.countColumns.length)

/-- Boolean hints of the bits `start..to` of `value`, and zeros below `start`. -/
def hints (value start to : Nat) : Build (List Val) := do
  guard (value < 2 ^ to ∧ value % 2 ^ start = 0)
  let bits ← booleans ((List.range' start (to - start)).map value.testBit)
  return List.replicate start (.constant 0) ++ bits

/-- `x^e = prod_k (1 + b_k (x^(2^k) + 1))` for the bits `b` of `e`. Two exponents below `2^31` with equal powers are
equal, because `x` has order `2^64 - 1`. -/
def powerOf (bits : List Val) : Build Val :=
  bits.zipIdx.foldlM (fun power (bit, k) => do
    power.mul (← (Val.constant 1).add (← bit.mul (.constant (LeanVM.Protocol.Verifier.gpow (2 ^ k) + 1)))))
        (Val.constant 1)

/-- `x^(count 2^kappa)`. -/
def power (kappa : OneHot) (count : Nat) : Build Val :=
  kappa.select ((List.range' kappa.low (kappa.high + 1 - kappa.low)).map fun k =>
    .constant (LeanVM.Protocol.Verifier.gpow (count * 2 ^ k)))

/-- The bits below `to` of `exponent`, where `power = x^exponent`. They are boolean hints from `start` on bound to
`power`, or constants where `power` is a constant. -/
def exponentBits (power : Val) (exponent start to : Nat) : Build (List Val) := do
  if power = .constant (← power.value) then
    guard (exponent < 2 ^ to ∧ (← power.value) = LeanVM.Protocol.Verifier.gpow exponent)
    return (List.range to).map fun k => .constant (if exponent.testBit k then 1 else 0)
  let bits ← hints exponent start to
  (← powerOf bits).assertEq power
  return bits

/-- `max(floor, log2Ceil total)` as a one-hot between its values at the least and the largest total, and the bits of
`total - 1` below the largest. `[total - 1 < 2^k]` is the product of `1 + b_j` for `j >= k`, and the entry of `k` is the
sum of those of `k` and `k - 1`. -/
def logSize (total : Total) (floor : Nat) : Build (OneHot × List Val) := do
  let log := fun total => max floor (log2Ceil total)
  let (low, high) := (log total.low, log total.high)
  let bits ← exponentBits (← total.power.mul (.constant gen⁻¹)) (total.value - 1) 0 high
  let (below, _) ← (List.range' low (high - low)).reverse.foldlM (fun (below, product) k => do
    let product ← product.mul (← (Val.constant 1).add (← liftM bits[k]?))
    return (product :: below, product)) ([], Val.constant 1)
  let below := below ++ [.constant 1]
  let first ← liftM below.head?
  let entries ← (below.zip below.tail).mapM fun (a, b) => a.add b
  return (⟨low, log total.value, first :: entries⟩, bits)

/-- The level-0 lanes `((total - 1) >> (stack - 6)) + 1` as a one-hot between their least and largest values on the
totals of the range, from the bits of `total - 1`. The lanes grow with the total at one stack log, so these values lie
at the ends of the range and where the stack log steps. -/
def lanes (stack : OneHot) (bits : List Val) (total : Total) : Build OneHot := do
  let lanes := fun total => LeanVM.Protocol.Verifier.committedLanes total (max LeanVM.Parameters.Whir.minLogStack
      (log2Ceil total))
  let steps := ((List.range' LeanVM.Parameters.Whir.minLogStack (LeanVM.Parameters.Whir.maxLogStack -
      LeanVM.Parameters.Whir.minLogStack)).map
    (2 ^ ·)).filter fun step => total.low ≤ step ∧ step < total.high
  let least ← liftM (steps.map (lanes <| · + 1) ++ [lanes total.low]).min?
  let most ← liftM (steps.map lanes ++ [lanes total.high]).max?
  if least = most then return ← OneHot.new least least (lanes total.value)
  let digits ← (List.range LeanVM.Parameters.Whir.initialFold).mapM fun j => do
    let bit ← (List.range' stack.low (stack.high + 1 - stack.low)).mapM fun stackLog =>
      liftM bits[stackLog - LeanVM.Parameters.Whir.initialFold + j]?
    stack.select bit
  let entries ← eqKernel digits
  guard (1 ≤ least ∧ most ≤ entries.length)
  return ⟨least, lanes total.value, (entries.drop (least - 1)).take (most + 1 - least)⟩

namespace Order

def new (memory : OneHot) (heights : List OneHot) (sources : Std.TreeSet Source) : Build Order := do
  let kappa := fun ((source, offset) : Source) => do
    if source = 0 then return ← OneHot.new offset offset offset
    let size ← if source = 1 then pure memory else liftM heights[source - 2]?
    return { size with low := size.low + offset, value := size.value + offset }
  let kappas ← sources.toList.mapM fun source => do
    let oneHot ← kappa source
    let (mask, step) := (← oneHot.mask, ← power oneHot 1)
    return (source, ({ oneHot, mask, step } : Kappa))
  return ⟨.ofList kappas, {}⟩

/-- `[kappa_a > kappa_b]`, as `sum_k [kappa_b = k] [k < kappa_a]`. -/
def greater (a b : Source) : StateT Order Build Val := do
  if a = b then return .constant 0
  if let some greater := (← get).compared[(a, b)]? then return greater
  let ⟨kappaA, maskA, _⟩ ← liftM (← get).kappas[a]?
  let kappaB := (← liftM (← get).kappas[b]?).oneHot
  let below ← (List.range' kappaB.low (kappaB.high + 1 - kappaB.low)).mapM fun k =>
    if k < kappaA.high then liftM maskA[k]? else pure (.constant 0)
  let greater ← kappaB.select below
  modify fun order => { order with compared := order.compared.insert (a, b) greater }
  return greater

/-- Lays blocks of `2^kappa` words end to end, largest first, ties by index, as `LeanVM.Protocol.Verifier.stackOffsets`. A run of one
kappa is a group. Group `h` lies before group `g` when its kappa is larger, or equal and `h < g`, so `x^offset(g)` is
the product of `x^(n_h 2^kappa_h)` over those groups. -/
def layOut (kappas : List Source) : StateT Order Build (List Block × Total) := do
  let table := (← get).kappas
  let sizes ← liftM (kappas.mapM fun kappa => (·.oneHot) <$> table[kappa]?)
  let (indices, _) := LeanVM.Protocol.Verifier.stackOffsets (sizes.map (·.value))
  let total := fun (pick : OneHot → Nat) => (sizes.map fun kappa => 2 ^ pick kappa).sum
  let (value, low, high) := (total (·.value), total (·.low), total OneHot.high)
  let groups ← liftM ((kappas.splitBy (· == ·)).mapM fun group => return (← group.head?, group.length))
  let spans ← groups.mapM fun (kappa, count) => do power (← liftM table[kappa]?).oneHot count
  let mut powers := #[]
  for ((kappa, count), g) in groups.zipIdx do
    let start ← ((groups.zip spans).zipIdx.filter (·.2 ≠ g)).foldlM (fun start (((other, _), span), h) => do
      let before ← if h < g then do (Val.constant 1).add (← greater kappa other) else greater other kappa
      start.mul (← mux before span (.constant 1))) (.constant 1)
    let step := (← liftM table[kappa]?).step
    let mut power := start
    for _ in [:count] do
      powers := powers.push power
      power ← power.mul step
  let blocks := ((kappas.zip powers.toList).zip indices).map fun ((kappa, power), index) => ⟨kappa, power, index⟩
  return (blocks, ⟨← product spans, value, low, high⟩)

end Order

/-- `layout` is the structure of the range (`Range.layout`). Its stack log is the largest of the range. -/
def Stacking.new (memory : OneHot) (heights : List OneHot) (layout : Layout) : Build Stacking := do
  let sources := columnKappaSources layout.logBytecode
  let stacked := sources.reduceOption
  let blocks := blockKappaSources layout.logBytecode
  -- Push and pull start with four framework blocks, the state, the public input, the memory and the bytecode.
  let (push, rest) := blocks.splitAt (4 + layout.push.length)
  let (pull, count) := rest.splitAt (4 + layout.pull.length)
  guard (push = pull)
  let order ← Order.new memory heights (.ofList (stacked ++ blocks))
  -- No class of the range has more than `2^stackLog` words in its stack, nor in a bus side, which is no deeper.
  let capped := fun ((blocks, total) : List Block × Total) =>
    (blocks, { total with high := min total.high (2 ^ layout.stackLog) })
  let ((stacked, stackTotal, push, busTotal, count), order) ← (do
    let (stacked, stackTotal) := capped (← Order.layOut stacked)
    let (push, busTotal) := capped (← Order.layOut push)
    let (count, _) ← Order.layOut count
    return (stacked, stackTotal, push, busTotal, count)).run order
  let (stack, bits) ← logSize stackTotal LeanVM.Parameters.Whir.minLogStack
  let lanes ← Universal.lanes stack bits stackTotal
  let (depth, _) ← logSize busTotal 0
  let next : StateT (List Block) Option Block := do
    let block :: rest ← get | failure
    set rest
    return block
  let byColumn ← liftM ((sources.mapM fun (source : Option Source) => source.mapM fun _ => next).run' stacked)
  let qkeccak ← liftM byColumn[LeanVM.Protocol.Verifier.qkeccak]?.join
  let height ← liftM heights[LeanVM.Protocol.Verifier.opKeccak]?
  -- A column in slot `s` of q_keccak starts `s 2^h_K` words after it.
  let inSlot := fun (slot : Nat) => do
    let shifts := (List.range' height.low (height.high + 1 - height.low)).map fun h =>
      Val.constant (LeanVM.Protocol.Verifier.gpow (slot * 2 ^ h))
    let power ← qkeccak.power.mul (← height.select shifts)
    return ({ kappa := (2 + LeanVM.Protocol.Verifier.opKeccak, 0), power, index := qkeccak.index + slot * 2 ^
        height.value } : Block)
  let columns ← byColumn.zipIdx.mapM fun (block, column) => match block with
    | some block => pure (some block)
    | none => (LeanVM.Protocol.Verifier.keccakSlot column).mapM inSlot
  return { stack, lanes, depth, kappas := order.kappas, columns, sides := #v[push, count] }

/-- Where a block lies in its cube. A fixed place holds the bits of an index that is a constant. A grouped place is a
block of a group with the bits of its index in the window of the group and its carry out of the window. -/
inductive Place where
  | fixed (bits : List Val) (kappa : Source)
  | grouped (group : Nat) (kappa : Source) (window : List Val) (carry : Val)

/-- A run of blocks of one kappa whose indices are data, `T + j 2^kappa` for `j` below `2^width`. The index of a block
is `U_c + w 2^kappa` with `w` below `2^width`, its carry `c` and `U_c` a multiple of `2^(kappa + width)`. `high[c]`
holds the bits of `U_c`, and `high[1]` is empty for a run of one block. -/
structure Group where
  kappa : Source
  width : Nat
  high : Vector (List Val) 2

/-- What the places of one cube share at a point. For each group it holds `eq` of the bits of `U_0` and of `U_1` with
the coordinates from `kappa + width` up. For each kappa it holds the coordinates from the kappa up that the windows
read. -/
structure At where
  point : List Val
  highs : List (Vector Val 2)
  windows : Std.TreeMap Source (List Val)

/-- The place of each committed column in the stack and of each bus block in its side's leaf cube. -/
structure Placements where
  kappas : Std.TreeMap Source Kappa
  /-- `[k >= kappa]` of each kappa for each `k` below the largest stack log and bus depth of the range. -/
  aboveWindow : Std.TreeMap Source (List Val)
  /-- The groups of the stack, of the push and pull sides, and of the count side. -/
  groups : Vector (List Group) 3
  columns : List (Option Place)
  /-- The framework blocks and the table blocks of the push, pull and count sides. -/
  sides : Vector (Vector (List Place) 2) 3
  /-- The push selectors at their point where each push block is in a group. -/
  pushed : Option (List Val × Vector (List Val) 2)

/-- The coordinates of `point` above a window, zero inside it. -/
def masked (above point : List Val) : Build (List Val) :=
  (above.zip point).mapM fun (above, x) => above.mul x

/-- `prod_k (1 + p_k + B_k + x_k)` with `B` the bits of a block's index. A claim on the block gives `p` its point, zero
past its window. The eq weight above the window has `p` zero and `x` zero inside the window. -/
def stackedWeight (indexBits point x : List Val) : Build Val := do
  guard (indexBits.length = point.length ∧ point.length = x.length)
  ((indexBits.zip point).zip x).foldlM (fun weight ((bit, p), x) => do
    weight.mul (← (← (← (Val.constant 1).add p).add bit).add x)) (.constant 1)

namespace Placements

/-- The group of a run of blocks whose indices are data, and the place of each block. The bits of each `U_c` are hints,
zero below `kappa + width`. The window bits and the carry of each block are hints bound by
`x^(U_c + w 2^kappa) = x^index`. -/
def group (cube : Nat) (run : List Block) (top : Nat) : StateT Placements Build (List Place) := do
  let first :: _ := run | failure
  let source := first.kappa
  let ⟨kappa, _, step⟩ ← liftM (← get).kappas[source]?
  let above ← liftM (← get).aboveWindow[source]?
  let width := log2Ceil run.length
  let start := first.index >>> kappa.value
  let (base, offset) := (start >>> width, start % 2 ^ width)
  let candidate := fun (carry length : Nat) => do
    let bits ← hints ((base + carry) <<< (kappa.value + width)) (kappa.low + width) length
    for k in List.range' (kappa.low + width) (kappa.high - kappa.low) do
      assertEqIf (← (Val.constant 1).add (← liftM above[k - width]?)) (← liftM bits[k]?) (.constant 0)
    return bits
  let low ← candidate 0 top
  let high ← if run.length > 1 then candidate 1 (top + 1) else pure []
  let lowPower ← powerOf low
  let highPower ← powerOf high
  let (steps, _) ← (List.range width).foldlM (fun (steps, step) _ => do
    return (steps ++ [step], ← step.mul step)) ([], step)
  let groups ← liftM (← get).groups[cube]?
  let group := groups.length
  let carried := if run.length > 1 then 1 else 0
  let places ← (run.zip (List.range' offset run.length)).mapM fun (block, position) => do
    let bits ← hints position 0 (width + carried)
    let (window, carry) := (bits.take width, bits.getD width (.constant 0))
    let within ← (window.zip steps).foldlM (fun within (bit, step) => do
      within.mul (← (Val.constant 1).add (← bit.mul (← step.add (.constant 1))))) (Val.constant 1)
    (← (← mux carry highPower lowPower).mul within).assertEq block.power
    return Place.grouped group source window carry
  modify fun placements =>
    { placements with groups := placements.groups.setIfInBounds cube (groups ++ [⟨source, width, #v[low, high]⟩]) }
  return places

/-- The places of the blocks of cube `cube` of `top` coordinates, one run of blocks of one kappa at a time. -/
def place (cube : Nat) (blocks : List Block) (top : Nat) : StateT Placements Build (List Place) := do
  let constant := fun (block : Block) => do return block.power = .constant (← block.power.value)
  let places ← (blocks.splitBy fun a b => a.kappa == b.kappa).mapM fun run => do
    if ← run.allM constant then
      run.mapM fun block => do return Place.fixed (← exponentBits block.power block.index 0 top) block.kappa
    else group cube run top
  return places.flatten

/-- A column in slot `s` of q_keccak lies `s 2^h_K` words after the block of q_keccak, whose index is a multiple of
`2^(h_K + width)`. Where that is data, its index is `U_0` of the group of q_keccak with the bits of `s` as the
window. -/
def placeSlots (slots : List (Nat × Block)) (qkeccak : Block) (width top : Nat) : StateT Placements Build Unit := do
  if ← slots.allM fun (_, block) => do return block.power = .constant (← block.power.value) then
    for (column, block) in slots do
      let bits ← exponentBits block.power block.index 0 top
      modify fun placements =>
        { placements with columns := placements.columns.set column (some (.fixed bits block.kappa)) }
    return
  let group ← match ← liftM (← get).columns[LeanVM.Protocol.Verifier.qkeccak]?.join with
    | .grouped group .. => pure group
    | .fixed .. => do
      discard <| Placements.group 0 [qkeccak] top
      pure ((← get).groups[0].length - 1)
  for (column, block) in slots do
    let slot ← liftM (LeanVM.Protocol.Verifier.keccakSlot column)
    let window := (List.range width).map fun m => Val.constant (if slot.testBit m then 1 else 0)
    modify fun placements =>
      { placements with
        columns := placements.columns.set column (some (.grouped group block.kappa window (.constant 0))) }

/-- `layout` is the layout of the largest class of the range. A run of blocks of one kappa keeps the constant bits of
its indices where they are constants, else it is a group. -/
def new (stacking : Stacking) (layout : Layout) : Build Placements := do
  let (stackLog, depth) := (stacking.stack.high, stacking.depth.high)
  let aboveWindow ← stacking.kappas.toList.mapM fun (source, ⟨oneHot, mask, _⟩) => do
    let above ← (List.range (max stackLog depth)).mapM fun k => do
      if k < oneHot.low then return .constant 0
      if k ≥ oneHot.high then return .constant 1
      (Val.constant 1).add (← liftM mask[k]?)
    return (source, above)
  let placements : Placements := {
    kappas := stacking.kappas
    aboveWindow := .ofList aboveWindow
    groups := #v[[], [], []]
    columns := List.replicate stacking.columns.length none
    sides := #v[#v[[], []], #v[[], []], #v[[], []]]
    pushed := none }
  let ((), placements) ← (do
    let blocks := stacking.columns.zipIdx.filterMap fun (block, column) => block.map (column, ·)
    let (slots, stacked) := blocks.partition fun (column, _) => (LeanVM.Protocol.Verifier.keccakSlot column).isSome
    let places ← place 0 (stacked.map Prod.snd) stackLog
    for ((column, _), columnPlace) in stacked.zip places do
      modify fun placements => { placements with columns := placements.columns.set column (some columnPlace) }
    let qkeccak ← liftM stacking.columns[LeanVM.Protocol.Verifier.qkeccak]?.join
    placeSlots slots qkeccak LeanVM.Protocol.Verifier.qkeccakSlotBits stackLog
    let side := fun (cube : Nat) (blocks : List Block) (tables : Nat) => do
      guard (tables ≤ blocks.length)
      let framework ← place cube blocks depth
      return #v[framework.take (blocks.length - tables), framework.drop (blocks.length - tables)]
    let push ← side 1 stacking.sides[0] layout.push.length
    let count ← side 2 stacking.sides[1] layout.count.length
    modify fun placements => { placements with sides := #v[push, push, count] } : StateT Placements Build Unit).run
      placements
  return placements

/-- What the places of cube `cube` share at `point`. -/
def atCube (placements : Placements) (cube : Nat) (point : List Val) : Build At := do
  let zeros := List.replicate point.length (.constant 0)
  let highs ← (← liftM placements.groups[cube]?).mapM fun group => do
    let above ← liftM placements.aboveWindow[group.kappa]?
    let masked ← (List.range point.length).mapM fun k => do
      if k < group.width then return .constant 0
      (← liftM above[k - group.width]?).mul (← liftM point[k]?)
    group.high.mapM fun bits =>
      if bits.isEmpty then pure (.constant 0) else stackedWeight (bits.take point.length) zeros masked
  let places ← if cube = 0 then pure placements.columns.reduceOption
    else (·.toList.flatten) <$> liftM placements.sides[cube]?
  let widths : Std.TreeMap Source Nat := places.foldl (fun widths place => match place with
    | .grouped _ kappa window _ => widths.insert kappa (max (widths.getD kappa 0) window.length)
    | .fixed .. => widths) {}
  let windows ← widths.toList.mapM fun (source, width) => do
    let kappa := (← liftM placements.kappas[source]?).oneHot
    let shifted ← (List.range width).mapM fun m => do
      kappa.select (← (List.range' kappa.low (kappa.high + 1 - kappa.low)).mapM fun k => liftM point[k + m]?)
    return (source, shifted)
  return ⟨point, highs, .ofList windows⟩

/-- The values that the places of the stack share at the stack point `x`. -/
def atStack (placements : Placements) (x : List Val) : Build At := placements.atCube 0 x

/-- The eq weight of a block at the point of `shared`, of its coordinates above its window. -/
def weight (placements : Placements) (place : Place) (shared : At) : Build Val := do
  match place with
  | .fixed bits kappa =>
    let zeros := List.replicate shared.point.length (.constant 0)
    stackedWeight bits zeros (← masked (← liftM placements.aboveWindow[kappa]?) shared.point)
  | .grouped group kappa window carry =>
    let highs ← liftM shared.highs[group]?
    let within ← (window.zip (← liftM shared.windows[kappa]?)).foldlM (fun within (bit, x) => do
      within.mul (← (← (Val.constant 1).add bit).add x)) (Val.constant 1)
    (← mux carry highs[1] highs[0]).mul within

/-- Whether a block of the stack holds `column`. -/
def commits (placements : Placements) (column : Nat) : Bool := (placements.columns[column]?.join).isSome

/-- The weight that each claim on a committed column puts on the stack at the point of `shared`. The claims of one point
on columns of one kappa share the eq weight of their window. -/
def onStack (placements : Placements) (claims : List ColumnClaim) (shared : At) : Build (List Val) := do
  let x := shared.point
  let (weights, _) ← claims.foldlM (fun (weights, windows) claim => do
    let place ← liftM placements.columns[claim.column]?.join
    match place with
    | .fixed bits _ =>
      let point := claim.point ++ List.replicate (bits.length - claim.point.length) (.constant 0)
      return (weights ++ [← stackedWeight bits point x], windows)
    | .grouped _ kappa _ _ =>
      let (window, windows) ← match windows.find? fun (point, source, _) => point = claim.point ∧ source = kappa with
        | some (_, _, window) => pure (window, windows)
        | none => do
          let above ← liftM placements.aboveWindow[kappa]?
          let window ← ((claim.point.zip above).zip x).foldlM (fun window ((p, above), x) => do
            let below ← (Val.constant 1).add above
            window.mul (← (← (Val.constant 1).add p).add (← below.mul x))) (Val.constant 1)
          pure (window, windows ++ [(claim.point, kappa, window)])
      return (weights ++ [← window.mul (← placements.weight place shared)], windows))
    (([] : List Val), ([] : List (List Val × Source × Val)))
  return weights

/-- The eq weight at the point of `shared` of the coordinates above the window of `column`. -/
def above (placements : Placements) (column : Nat) (shared : At) : Build Val := do
  placements.weight (← liftM placements.columns[column]?.join) shared

/-- The selector of each framework block and of each table block of bus side `side` (push, pull, count) at the GKR
point. The pull side has the blocks of the push side, so it takes their grouped selectors at the same point. -/
def busSelectors (side : Nat) (point : List Val) : StateT Placements Build (Vector (List Val) 2) := do
  let placements ← get
  if let some (pushedAt, selectors) := placements.pushed then
    if side = 1 ∧ pushedAt = point then return selectors
  let shared ← placements.atCube (← liftM [1, 1, 2][side]?) point
  let selectors ← (← liftM placements.sides[side]?).mapM (·.mapM (placements.weight · shared))
  let grouped := fun (place : Place) => match place with
    | .grouped .. => true
    | .fixed .. => false
  if side = 0 ∧ placements.sides[0].toList.flatten.all grouped then
    set { placements with pushed := some (point, selectors) }
  return selectors

end Placements

end Spec.VerifierCircuit.Universal
