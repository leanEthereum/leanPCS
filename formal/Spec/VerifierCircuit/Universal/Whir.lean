module

public import Spec.VerifierCircuit.Whir
public import Spec.VerifierCircuit.Universal.Transcript

/-! # WHIR verification for a range of classes

The circuit runs the ladder of the largest stack log of the range. The one-hots of the stack log and the rate of the
class switch its levels, rounds, samples and query slots. The Merkle openings of the levels are an argument of
`verifyWhir`, the operations on one pool of hash units.
-/

@[expose] public section

namespace Spec.VerifierCircuit.Universal

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Transcript
open VerifierCircuit.Whir (coordinates novelEval Glued)

namespace Merkle

/-- One tree of the pool: its number, its root, the one-hot of its height and whether the class has it. -/
structure Tree where
  number : Nat
  root : Digest
  height : OneHot
  active : Val

/-- The counts of the pool. A unit takes one claim more than it gives, so `frees - sinks` is `units + roots - entries`.
-/
structure Sizes where
  units : Nat
  frees : Nat
  sinks : Nat

/-- A free claim for each unit and root and a sink for each entry, and one more of each for the unused units. -/
def Sizes.new (units roots entries : Nat) : Option Sizes := do
  guard (units < 2 ^ 31 ∧ roots ≤ 2 ^ 31)
  return ⟨units, units + roots + 1, entries + 1⟩

end Merkle

namespace Whir

/-- The stock ladder at the stack log `logN`, with the levels that `LeanVM.Parameters.Whir.ladder logN` gives. -/
structure Config where
  logN : Nat
  levels : List LeanVM.Parameters.Whir.Level

def Config.folds (c : Config) : List Nat := c.levels.map (·.fold)
def Config.logInvRates (c : Config) : List Nat := c.levels.map (·.logInvRate)
def Config.queries (c : Config) : List Nat := c.levels.map (·.queries)

/-- A level of the ladder of the largest stack log. It holds whether the class has it, whether it is the class's last
level or another, the height of its tree, the largest query count at each height, and the masks of its query samples,
its query slots, its OOD samples and its residual blocks of four. -/
structure Level where
  active : Val
  last : Val
  next : Val
  height : OneHot
  counts : List Nat
  samples : List Val
  queries : List Val
  ood : List Val
  blocks : List Val

/-- The WHIR parameters of the class as selections by the one-hots of its stack log and its rate. They are the level-0
lanes, each level of the ladder of the largest stack log and `[j < mu]` for each round of the final sumcheck.
`configs[k - stack.low][r - rate.low]` is the ladder at stack log `k` and rate `r`. -/
structure Ladder where
  stack : OneHot
  rate : OneHot
  lanes : OneHot
  configs : List (List Config)
  levels : List Level
  rounds : List Val

def bit (condition : Bool) : Val := if condition then .constant 1 else .constant 0

namespace Ladder

def top (ladder : Ladder) : Option Config := ladder.configs.getLast? >>= List.getLast?

/-- The value of the class among `value c` of each ladder, a selection by the rate at each stack log and then by the
stack log. Stack logs with equal values share one selection. -/
def pick (ladder : Ladder) (value : Config → Val) : Build Val := do
  let mut rows : List (List Val × Val) := []
  let mut atStack := #[]
  for row in ladder.configs do
    let row := row.map value
    match rows.find? (·.1 == row) with
    | some (_, selected) => atStack := atStack.push selected
    | none =>
      let selected ← ladder.rate.select row
      rows := rows ++ [(row, selected)]
      atStack := atStack.push selected
  ladder.stack.select atStack.toList

/-- `[j < count]` for each `j` below the largest count, with the count of the class. A ladder with no count (`none`)
runs the unit inside a unit that it switches off, so it takes the largest count, which keeps more bits constant. -/
def masks (ladder : Ladder) (count : Config → Option Nat) : Build (List Val) := do
  let largest := (ladder.configs.flatten.filterMap count).max?.getD 0
  (List.range largest).mapM fun j => ladder.pick fun c => bit (j < (count c).getD largest)

/-- The vector of the class, `candidate c` of each ladder zero padded to the largest stack log. -/
def select (ladder : Ladder) (candidate : Config → List Val) : Build (List Val) :=
  (List.range ladder.stack.high).mapM fun i => ladder.pick fun c => (candidate c).getD i (.constant 0)

def level (ladder : Ladder) (level : Nat) (heights : List Val) : Build Level := do
  let has : Config → Bool := fun c => level < c.folds.length
  let last : Config → Bool := fun c => level + 1 = c.folds.length
  let mu := fun (c : Config) => c.logN - (c.folds.take (level + 1)).sum
  let height := fun (c : Config) => mu c + c.logInvRates[level]!
  let shift := fun (c : Config) => c.logN + c.logInvRates[0]!
  let top ← liftM ladder.top
  let (stack, rate) := (ladder.stack, ladder.rate)
  let low := height top + stack.low + rate.low - shift top
  let mut counts := List.replicate heights.length 0
  for c in ladder.configs.flatten.filter has do
    guard (height c + shift top = height top + shift c)
    guard (!last c || 2 ≤ mu c)
    counts := counts.modify (height c - low) (max c.queries[level]!)
  let samples := fun (c : Config) => (c.queries[level]! + 192 / height c - 1) / (192 / height c)
  let active ← ladder.pick fun c => bit (has c)
  let lastBit ← ladder.pick fun c => bit (last c)
  let next ← ladder.pick fun c => bit (has c && !last c)
  let sampleMasks ← ladder.masks fun c => some (if has c then samples c else 0)
  let queries ← ladder.masks fun c => if has c then some c.queries[level]! else none
  let ood ← ladder.masks fun c => if has c && !last c then some (mu c) else none
  let blocks ← ladder.masks fun c => if last c then some (2 ^ mu c / 4) else none
  let value := low + stack.value - stack.low + rate.value - rate.low
  return ⟨active, lastBit, next, ⟨low, value, heights⟩, counts, sampleMasks, queries, ood, blocks⟩

/-- `configs[k - stack.low][r - rate.low]` is the ladder at stack log `k` and rate `r`. Its folds are a prefix of the
folds of the ladder of the largest stack log. -/
def new (stack rate lanes : OneHot) (configs : List (List Config)) : Build Ladder := do
  guard (configs.length = stack.entries.length)
  let top ← liftM (configs.getLast? >>= List.head?)
  for (k, row) in (List.range' stack.low configs.length).zip configs do
    guard (row.length = rate.entries.length)
    for (r, c) in (List.range' rate.low row.length).zip row do
      guard (c.logN = k ∧ c.logInvRates.head? = some r ∧ c.folds.isPrefixOf top.folds)
      guard (c.folds = (← liftM row.head?).folds)
  -- The tree height of a level is the stack log plus the rate plus a constant of the level.
  let mut heights := List.replicate (stack.entries.length + rate.entries.length - 1) (Val.constant 0)
  for (atStack, k) in stack.entries.zipIdx do
    for (atRate, r) in rate.entries.zipIdx do
      heights := heights.set (k + r) (← (← liftM heights[k + r]?).add (← atStack.mul atRate))
  let ladder : Ladder := ⟨stack, rate, lanes, configs, [], []⟩
  let levels ← (List.range (← liftM ladder.top).folds.length).mapM fun level => ladder.level level heights
  let rounds ← ladder.masks fun c => some (c.logN - c.folds.sum)
  return { ladder with levels, rounds }

/-- The sizes of the pool of the Merkle openings: the most path nodes of the levels of one class, a root for each level
and an entry for each query slot. -/
def pool (ladder : Ladder) : Option Merkle.Sizes := do
  let nodes := fun (c : Config) => ((List.range c.folds.length).map fun level =>
    let height := c.logN - (c.folds.take (level + 1)).sum + c.logInvRates[level]!
    ((List.range height).map fun depth => min (2 ^ depth) c.queries[level]!).sum).sum
  let units ← (ladder.configs.flatten.map nodes).max?
  let entries := (ladder.levels.map (·.queries.length)).sum
  Merkle.Sizes.new units ladder.levels.length entries

end Ladder

/-- The Merkle openings of the levels on one pool of hash units, with `Pool` the state of the pool. `open` reads the
opening of a tree at the query slots, gives the claims of its paths to the pool and returns the folded rows in slot
order. `close` fills the pool to its sizes and states that the given claims are the taken claims. -/
structure Openings where
  Pool : Type
  default : Pool
  «open» : Pool → Merkle.Tree → List Val → OneHot → (List Word → Build Val) → Walk (List Val × Pool)
  close : Pool → Merkle.Sizes → Build Pool

/-- An opening gives its claims to the pool on both branches of a switched step, so the pool after the step stays. -/
instance {merkle : Openings} : Mux merkle.Pool where
  mux on _ _ := pure on

end Whir

/-- The walk supplies the root, the WHIR ladder of the class, the batched target and the weight function for the
stacked opening. -/
structure Opening where
  root : Digest
  ladder : Whir.Ladder
  target : Val
  basis : Weight

namespace Whir

/-- The query slots of a level, `first` its first sample. A sample holds windows of the tree height, and a slot past the
class's count is a copy of slot 0. -/
def queries (first : Val) (level : Level) : Walk (List Val) := do
  let height := level.height
  let heights := (List.range' height.low level.counts.length).zip level.counts
  let mut windows := heights.map fun _ => ([] : List Val)
  for (sel, i) in level.samples.zipIdx do
    let sample ← if i = 0 then pure first else switched sel (Val.constant 0) sample
    let slots := heights.map fun (depth, count) =>
      (min (i * (192 / depth)) count, min ((i + 1) * (192 / depth)) count)
    let stop := ((heights.zip slots).map fun ((depth, _), (start, stop)) => (stop - start) * depth).max?.getD 0
    let bits := (← ((← sample.limbs).toList.take ((stop + 63) / 64)).mapM (bits · 0)).flatten
    -- With several heights, a window at `a` is `(P_(a + h) + P_a) x^(-a)` of the prefix packs `P_t`.
    let mut prefixes := #[Val.constant 0]
    if heights.length > 1 then
      for (bit, j) in (bits.take stop).zipIdx do
        prefixes := prefixes.push (← prefixes[j]!.add (← bit.mul (.constant (gen ^ j))))
    let window := fun (a depth : Nat) => match heights.length with
      | 1 => pack ((bits.drop a).take depth) 0
      | _ => do (← prefixes[a + depth]!.add prefixes[a]!).mul (.constant (gen ^ a)⁻¹)
    windows ← ((heights.zip slots).zip windows).mapM fun (((depth, _), (start, stop)), windows) => do
      return windows ++ (← (List.range (stop - start)).mapM fun c => window (c * depth) depth)
  let slot := fun (j : Nat) => height.select (windows.map fun windows => windows.getD j (.constant 0))
  let first ← slot 0
  let rest ← (level.queries.zipIdx.drop 1).mapM fun (active, j) => do mux active (← slot j) first
  return first :: rest

/-- The folded rows of a level's tree at its query slots. This is the one call of the Merkle opening, which takes the
pool, the tree, the slots and the row shape. A level that the class does not have gives and takes dead claims. -/
def rows (merkle : Openings) (pool : merkle.Pool) (tree : Merkle.Tree) (positions : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val) : Walk (List Val × merkle.Pool) :=
  switched tree.active (positions.map fun _ => .constant 0, pool)
    (merkle.open pool tree positions rowWords fold)

/-- The equality table of level `level`, masked at level 0 to the lanes of the class. -/
def levelWeights (level : Nat) (rowWords : OneHot) (eq : List Val) : Build (List Val) := do
  if level = 0 then
    let mask ← rowWords.mask
    (eq.zip mask).mapM fun (e, m) => e.mul m
  else pure eq

structure FoldState where
  claim : Val
  root : Digest
  folds : List Val
  glued : List Glued
  /-- The residual of the class's last level, and the values and the coordinates of its queries, as sums over the
  levels of their values times their last bits. -/
  residual : List Val
  values : List Val
  normalized : List (List Val)

namespace FoldState

def new (opening : Opening) : FoldState :=
  let ladder := opening.ladder
  let slots := ((ladder.levels.filter (·.last ≠ .constant 0)).map (·.queries.length)).max?.getD 0
  let mu := ladder.rounds.length
  { claim := opening.target
    root := opening.root
    folds := []
    glued := []
    residual := List.replicate (2 ^ mu) (.constant 0)
    values := List.replicate slots (.constant 0)
    normalized := List.replicate slots (List.replicate mu (.constant 0)) }

/-- Level `level` of the ladder of the largest stack log, through its queries. -/
def level (state : FoldState) (merkle : Openings) (pool : merkle.Pool) (ladder : Ladder) (level : Nat) :
    Walk (FoldState × merkle.Pool) := do
  let top ← liftM ladder.top
  let slot ← liftM ladder.levels[level]?
  let count ← liftM top.folds[level]?
  let mut claim := state.claim
  let mut folds := state.folds
  let start := folds.length
  for _ in [:count] do
    let (alpha, next) ← switched slot.active (Val.constant 0, claim) do
      let message ← sumcheckRoundPoly 3 claim none
      let alpha ← sample
      return (alpha, ← polyEval message alpha)
    claim := next
    folds := folds ++ [alpha]
  let mu := top.logN - folds.length
  -- The last level sends its residual, another level its next root and OOD sample. Each ends with a grind and the
  -- first query sample.
  let keep := (List.replicate (4 * slot.blocks.length) (Val.constant 0), Val.constant 0)
  let (residual, first) ← switched slot.last keep do
    let residual ← slot.blocks.mapM fun block => switched block (List.replicate 4 (Val.constant 0)) (nextScalars 4)
    grindCheckIf slot.last LeanVM.Parameters.Whir.queryGrindingBits
    return (residual.flatten, ← sample)
  let keep := ((state.root, List.replicate slot.ood.length (Val.constant 0)), (Val.constant 0, first))
  let ((root, ood), (value, first)) ← switched slot.next keep do
    let root ← nextDigest
    let ood ← slot.ood.mapM fun sample => switched sample (Val.constant 0) Transcript.sample
    let value ← nextScalar
    grindCheckIf slot.next LeanVM.Parameters.Whir.queryGrindingBits
    return ((root, ood), (value, ← sample))
  let positions ← queries first slot
  -- Level 0 committed one word for each lane it commits, lane 0 first, and a deeper level three for each lane.
  let rowWords ← if level = 0 then pure ladder.lanes else
    liftM (OneHot.new (3 * 2 ^ count) (3 * 2 ^ count) (3 * 2 ^ count))
  -- The dot product with the equality table evaluates the row at the fold challenges.
  let eq ← eqKernel (folds.drop start)
  let lambda ← switched slot.next (Val.constant 0) sample
  -- Level 0 masks the table to the class's lanes, so that the words past them do not count.
  let weights ← levelWeights level rowWords eq
  let fold := fun (row : List Word) => do
    let lanes ← if level = 0 then pure (row.map Val.ofWord) else
      (groupsOfThree row).mapM fun g => do
        let [a, b, c] := g | failure
        pure (Val.fromLimbs #v[a, b, c])
    dot weights lanes
  let tree : Merkle.Tree := ⟨level, state.root, slot.height, slot.active⟩
  let (values, pool) ← rows merkle pool tree positions rowWords fold
  let normalized ← coordinates mu positions
  let mut glued := state.glued
  if lambda ≠ .constant 0 then
    let weights ← ((← powers lambda positions.length).zip slot.queries).mapM fun (weight, mask) => weight.mul mask
    claim ← claim.add (← lambda.mul (← value.add (← lambda.mul (← dot weights values))))
    glued := glued ++ [⟨folds.length, lambda, ood, normalized, weights⟩]
  let residual := (← (state.residual.zip residual).mapM fun (sum, r) => sum.add r) ++
    state.residual.drop residual.length
  let mut sums := #[]
  for ((sum, coords), j) in (state.values.zip state.normalized).zipIdx do
    let j := if j < values.length then j else 0
    let sum ← sum.add (← slot.last.mul (← liftM values[j]?))
    let xs ← liftM normalized[j]?
    let coords := (← (coords.zip xs).mapM fun (sum, x) => do sum.add (← slot.last.mul x)) ++ coords.drop xs.length
    sums := sums.push (sum, coords)
  return (⟨claim, root, folds, glued, residual, sums.toList.map (·.1), sums.toList.map (·.2)⟩, pool)

/-- After the levels: the residual checks of the last level's queries, the final sumcheck and the terminal check. -/
def last (state : FoldState) (opening : Opening) : Walk Unit := do
  let ladder := opening.ladder
  for (value, coords) in state.values.zip state.normalized do
    (← novelEval state.residual coords).assertEq value
  let rounds := ladder.rounds.map fun sel => (sel, none)
  let (tail, claim) ← switchedSumcheck state.claim 3 rounds
  -- The class's point is the folds of its levels, then its final rounds.
  let classPoint := fun (c : Config) =>
    let folded := c.folds.sum
    state.folds.take folded ++ tail.take (c.logN - folded)
  let point ← ladder.select classPoint
  let rotated ← ladder.select fun c => (classPoint c).rotateLeft c.folds[0]!
  let basis ← opening.basis rotated
  let glued ← liftM (state.glued.foldlM (fun acc g => do acc.add (← g.atPoint point)) (.constant 0))
  let weight ← basis.add glued
  (← weight.mul (← multilinearEval state.residual tail)).assertEq claim

end FoldState

/-- Checks each level and returns its fold challenges in transcript order, with the closed pool. -/
def verifyWhir (merkle : Openings) (opening : Opening) : Walk (List Val × merkle.Pool) := do
  guard !opening.ladder.levels.isEmpty
  let start := (FoldState.new opening, merkle.default)
  let (state, pool) ← (List.range opening.ladder.levels.length).foldlM
    (fun (state, pool) level => state.level merkle pool opening.ladder level) start
  state.last opening
  let pool ← merkle.close pool (← liftM opening.ladder.pool)
  return (state.folds, pool)

end Whir

end Spec.VerifierCircuit.Universal
