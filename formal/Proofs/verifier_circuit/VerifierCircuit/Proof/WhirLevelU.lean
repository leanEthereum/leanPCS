module

public import VerifierCircuit.Proof.WhirQueriesU
public import VerifierCircuit.Proof.StackUReads
public import VerifierCircuit.Proof.LeafClaims
public import Spec.VerifierCircuit.Universal.Whir

/-! # The WHIR level loop of a range at the selectors of a class

The circuit runs the ladder of the largest stack log of the range (`Universal.Whir.verifyWhir`). Under an assignment,
the one-hots of the stack log and the rate select a class `c`, a `Config` of the range, and the selectors of each
level read as the levels of `c` (`LadderReads`). The recording keeps the facts of the ladder that hold for each class
of the range (`LadderShape`).

The stock opening of `c` is `whirLevels`. Its last level reads the residual and opens its tree inside the level
(`stockLastHead`), and checks the residual, runs the final sumcheck and checks the terminal claim after it
(`stockLastTail`), which the circuit runs once after the levels. `BackRunU` is the stock run over the active front
words and the back bytes of the openings.

The query slots follow from `queries_keptU`, and the Merkle opening of a level
enters as a hypothesis (`OpenKept`). The Merkle opening of a level adds claims to the pool (`AddsAll`), and the stock
run of the level needs the bytes that open its tree (`OpensAt`) and no free claim at the place of an opened leaf
(`FreeOff`). The balanced pool after the levels gives both.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Word
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- `n` entries, the first `m` of them one and the others zero. -/
def ones (n m : Nat) : List E := (List.range n).map fun j => if j < m then 1 else 0

/-- The variables of the class `c` after the folds of level `i`. -/
def classMu (c : Config) (i : Nat) : Nat := c.logN - (c.folds.take (i + 1)).sum

/-- The height of the tree of level `i` of the class `c`. -/
def classHeight (c : Config) (i : Nat) : Nat := classMu c i + c.logInvRates[i]!

/-- The words of a leaf of level `i` of the class `c`. -/
def classLeaf (c : Config) (i : Nat) : Nat := (if i = 0 then 1 else 3) * 2 ^ c.folds[i]!

/-- The words of a row of level `i` of the class `c`, with `lanes` the words of a level-0 row. -/
def classRow (c : Config) (lanes i : Nat) : Nat := if i = 0 then lanes else classLeaf c i

/-- The ladder at the stack log `k` and the rate `r`. -/
def configAt (ladder : Ladder) (k r : Nat) : Option Config :=
  ladder.configs[k - ladder.stack.low]? >>= (·[r - ladder.rate.low]?)

/-- The selectors of level `i` of the ladder read as level `i` of the class `c`. A mask of a unit that the class does
not run reads as ones. -/
structure LevelReads (w : Word → UInt64) (c : Config) (i : Nat) (slot : Level) : Prop where
  active : eval w slot.active = if i < c.folds.length then 1 else 0
  last : eval w slot.last = if i + 1 = c.folds.length then 1 else 0
  next : eval w slot.next = if i + 1 < c.folds.length then 1 else 0
  height : i < c.folds.length → OneHotReads w slot.height (classHeight c i)
  anyHeight : ∃ height, OneHotReads w slot.height height
  samples : slot.samples.map (eval w) =
    ones slot.samples.length (if i < c.folds.length then sampleCount (classHeight c i) c.queries[i]! else 0)
  queries : slot.queries.map (eval w) =
    ones slot.queries.length (if i < c.folds.length then c.queries[i]! else slot.queries.length)
  ood : slot.ood.map (eval w) = ones slot.ood.length (if i + 1 < c.folds.length then classMu c i else slot.ood.length)
  blocks : slot.blocks.map (eval w) =
    ones slot.blocks.length (if i + 1 = c.folds.length then 2 ^ classMu c i / 4 else slot.blocks.length)

/-- The ladder reads as the class `c`: the one-hots of the stack log and the rate select `c`, the selectors of each
level read as `c`, and the masks of the final rounds as the final variables of `c`. -/
structure LadderReads (w : Word → UInt64) (ladder : Ladder) (c : Config) : Prop where
  stack : OneHotReads w ladder.stack c.logN
  rate : ∃ r, OneHotReads w ladder.rate r ∧ configAt ladder c.logN r = some c
  levels : ∀ i slot, ladder.levels[i]? = some slot → LevelReads w c i slot
  rounds : ladder.rounds.map (eval w) = ones ladder.rounds.length (c.logN - c.folds.sum)

/-- The values of a level of the ladder are bounded. -/
def SlotBound (slot : Level) (b : Builder) : Prop :=
  ValBound slot.active b ∧ ValBound slot.last b ∧ ValBound slot.next b ∧ OneHotBound slot.height b ∧
    ListBound slot.samples b ∧ ListBound slot.queries b ∧ ListBound slot.ood b ∧ ListBound slot.blocks b

theorem SlotBound.grow {slot : Level} {b c : Builder} (h : SlotBound slot b)
    (size : b.values.size ≤ c.values.size) : SlotBound slot c :=
  ⟨valBound_grow h.1 size, valBound_grow h.2.1 size, valBound_grow h.2.2.1 size,
    fun x hx => valBound_grow (h.2.2.2.1 x hx) size, listBound_grow h.2.2.2.2.1 size,
    listBound_grow h.2.2.2.2.2.1 size, listBound_grow h.2.2.2.2.2.2.1 size, listBound_grow h.2.2.2.2.2.2.2 size⟩

/-- The one-hots, the levels and the round masks of the ladder are bounded. -/
def LadderCells (ladder : Ladder) (b : Builder) : Prop :=
  OneHotBound ladder.stack b ∧ OneHotBound ladder.rate b ∧ OneHotBound ladder.lanes b ∧
    (∀ slot ∈ ladder.levels, SlotBound slot b) ∧ ListBound ladder.rounds b

/-- The facts of the ladder that hold for each class `c` of the range. Each class is a stock ladder of its stack log
and rate, and its folds are a prefix of the folds of the largest stack log. Each level of the circuit has room for
the queries, samples, OOD samples, residual blocks and tree height of each class that has the level, and the final
rounds have room for the final variables of each class. The OOD samples of a level that some class does not end at
have the variables of the largest stack log. The heights and the tree numbers fit the level words of the pool, and the
pool has sizes. The table has a row for each stack log and a config for each rate. Each class has level 0 and a first
residual block and OOD sample where it has them, so these selectors are the constant one. Where the hints of the stack
log and the rate lie in their one-hots, the height hint of each level lies in its one-hot. -/
structure LadderShape (ladder : Ladder) : Prop where
  top : ∃ top, ladder.top = some top ∧ ladder.levels.length = top.folds.length ∧ top.logN = ladder.stack.high ∧
    (∀ c ∈ ladder.configs.flatten, c.folds <+: top.folds ∧ c.logN ≤ top.logN) ∧
    ∀ i slot, ladder.levels[i]? = some slot → slot.next ≠ .constant 0 → slot.ood.length = classMu top i
  stock : ∀ c ∈ ladder.configs.flatten, ∃ r, c.logInvRates.head? = some r ∧ Whir.ladder c.logN r = some c.levels
  levels : ∀ i slot, ladder.levels[i]? = some slot → ∀ c ∈ ladder.configs.flatten, i < c.folds.length →
    c.queries[i]! ≤ slot.queries.length ∧ sampleCount (classHeight c i) c.queries[i]! ≤ slot.samples.length ∧
    slot.height.low ≤ classHeight c i ∧ classHeight c i < slot.height.low + slot.height.entries.length ∧
    c.queries[i]! ≤ slot.counts.getD (classHeight c i - slot.height.low) 0 ∧
    (i + 1 < c.folds.length → classMu c i ≤ slot.ood.length) ∧
    (i + 1 = c.folds.length → 2 ≤ classMu c i ∧ 2 ^ classMu c i / 4 ≤ slot.blocks.length)
  counts : ∀ slot ∈ ladder.levels, slot.counts.length = slot.height.entries.length
  slots : ∀ slot ∈ ladder.levels, slot.queries ≠ [] ∧ 4 * slot.blocks.length ≤ 2 ^ ladder.rounds.length
  heights : ∀ slot ∈ ladder.levels, slot.height.low + slot.height.entries.length ≤ 64
  numbers : ladder.levels.length ≤ 2 ^ 31
  pool : ladder.pool.isSome
  table : ladder.configs.length = ladder.stack.entries.length ∧
    ∀ row ∈ ladder.configs, row.length = ladder.rate.entries.length
  first : ∀ slot ∈ ladder.levels.head?, slot.active = .constant 1
  heads : ∀ slot ∈ ladder.levels, (∀ x ∈ slot.blocks.head?, x = .constant 1) ∧ (∀ x ∈ slot.ood.head?, x = .constant 1)
  hints : ladder.stack.low ≤ ladder.stack.value → ladder.stack.value ≤ ladder.stack.high →
    ladder.rate.low ≤ ladder.rate.value → ladder.rate.value ≤ ladder.rate.high →
    ∀ slot ∈ ladder.levels, slot.height.low ≤ slot.height.value ∧ slot.height.value ≤ slot.height.high
  rounds : ∀ c ∈ ladder.configs.flatten, c.logN - c.folds.sum ≤ ladder.rounds.length

/-- The positions of `count` queries in a tree of height `height` after the first sample `first`. -/
def sampleQueriesFrom (height count : Nat) (first : E) : VerifierProgram (List Nat) := do
  let n := min (192 / height) count
  let chunk := (List.range n).map fun j ↦ (eToNat first >>> (j * height)) % 2 ^ height
  return chunk ++ (← sampleQueriesAux height (count - 1) (count - n))

/-- What the last level of the stock opening reads up to its openings: the folded state, the residual, the query
positions and the opened rows. -/
structure LastRead where
  state : WhirState
  alphas : List E
  folded : List E
  queries : List Nat
  words : List (List K)

/-- The last level of the stock opening up to its openings. -/
def stockLastHead (logN index : Nat) (level : Whir.Level) (s : WhirState) : VerifierProgram LastRead := do
  let (alphas, claim) ← sumcheck s.claim 3 (List.replicate level.fold none)
  let s := { s with claim := claim, alphas := s.alphas ++ alphas }
  let mu := logN - s.alphas.length
  let folded ← VerifierProgram.readScalars (2 ^ mu)
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits
  let queries ← sampleQueries (mu + level.logInvRate) level.queries
  let words ← VerifierProgram.queryOpenings index queries
  return ⟨s, alphas, folded, queries, words⟩

/-- The last level of the stock opening after its openings: the residual check of each query, the final sumcheck and
the terminal check. -/
def stockLastTail (logN laneFolds index count : Nat) (evaluateBasis : List E → E) (last : LastRead) :
    VerifierProgram Unit := do
  let s := last.state
  let mu := logN - s.alphas.length
  VerifierProgram.require ((List.zip last.queries last.words).all fun (query, row) ↦
    foldRow (lanesOf index count row) last.alphas = novelEval last.folded (subspaceAt mu (K.ofBits query)))
  let (tail, claim) ← sumcheck s.claim 3 (List.replicate mu none)
  let point := s.alphas ++ tail
  let weight := s.glued.foldl
    (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart))
    (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
  VerifierProgram.require (weight * multilinearEval last.folded tail = claim)

/-- A stock run over the active front words that the recording appends, with `back` read from the end of the proof
and `added` appended to the roots. -/
def BackRunU {β : Type} (w : Word → UInt64) (t u : Transcript) (roots added : Roots) (back : Bytes)
    (p : VerifierProgram β) (b : β) : Prop :=
  ∃ cells units, u.front.toList = t.front.toList ++ cells ∧ u.units.toList = t.units.toList ++ units ∧
    (∀ x ∈ units, t.front.size ≤ x.1 ∧ x.2.1 ≤ u.front.size) ∧ ∀ rest log, ∃ log',
      stockRun p (stockState w t (frontBytes w (activeWords w units t.front.size cells) ++ rest ++ back) roots log) =
        some (b, stockState w u rest (roots ++ added) log')

/-- The stock reader accepts `back` as the opening of the tree `t` with leaves of `row` words, and returns the leaves of
`t`. -/
def OpensAt (t : HashPool.Tree) (row : Nat) (back : Bytes) : Prop :=
  ∀ rest, ∃ openings : List LeanVM.Protocol.Compile.Opening,
    Id.run (openWith (m := Id) keccakF1600 t.root t.height row t.positions (rest ++ back)) =
      some (openings, rest) ∧ openings.map (·.leaf) = t.positions.map t.leafAt

/-- No free claim of `part` sits at the place of an opened leaf of `t`. -/
def FreeOff (part : HashPool.Pool K K) (t : HashPool.Tree) : Prop :=
  ∀ c ∈ part.frees, ∀ q ∈ t.positions,
    (c.level, c.index) ≠ (HashPool.Encoding.field.level t.number t.height, K.ofBits q)

/-- The parts of the value model that the levels add to the pool from `before` to `after` at `w`: no unit, and the
given and taken claims of the parts, in their order. -/
structure AddsAll (w : Word → UInt64) (before after : Universal.Merkle.Pool) (parts : List (HashPool.Pool K K)) :
    Prop where
  nodes : ∀ part ∈ parts, part.nodes = []
  gives : (after.gives.toList.map (valPair w)).Perm
    (before.gives.toList.map (valPair w) ++ (parts.flatMap (·.gives .field)).map LeafClaims.recordOf)
  takes : (after.takes.toList.map (valPair w)).Perm
    (before.takes.toList.map (valPair w) ++ (parts.flatMap (·.takes .field)).map LeafClaims.recordOf)

/-- The Merkle opening of a level in the extract direction: the statement of `LeafClaims.open_kept`, and
the opening keeps the units of the transcript. -/
structure OpenKept : Prop where
  kept : ∀ {s : Builder}, Allocated s → ∀ (t : Transcript) (pool : Universal.Merkle.Pool)
    (tree : Universal.Merkle.Tree) (queries : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val) (F : (Word → UInt64) → List UInt64 → E),
    ListBound queries s → Bounded tree.root s → ValBound tree.active s → OneHotBound tree.height s →
    OneHotBound rowWords s →
    (∀ ws q, Allocated q → s.values.size ≤ q.values.size → (∀ i ∈ ws, i < q.values.size) →
      Checked q (fold ws) ValBound (fun w v => eval w v = F w (ws.map w))) →
    Kept s t (Universal.Merkle.open pool tree queries rowWords fold)
      (fun r b => (∃ nodes, LeafClaims.Appended { pool with nodes } r.2 tree rowWords queries queries.length b) ∧
        ListBound r.1 b ∧ r.1.length = queries.length)
      (fun w r => ∀ (active : Bool) (height row : Nat), eval w tree.active = (if active then 1 else 0) →
        OneHotReads w tree.height height → OneHotReads w rowWords row →
        LeafClaims.Opens w pool r.2 r.1 active height row rowWords.high (fun l => F w (l.map K.lane)))
  units : ∀ (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val),
    KeepsUnits (Universal.Merkle.open pool tree queries rowWords fold)
/-- The levels and the last part of `verifyWhir` on the pool, before the close of the pool. -/
def levelsAndLast (opening : Universal.Opening) : Walk (FoldState × Universal.Merkle.Pool) := do
  let start := (FoldState.new opening, Universal.Merkle.openings.default)
  let (state, pool) ← (List.range opening.ladder.levels.length).foldlM
    (fun (state, pool) level => state.level Universal.Merkle.openings pool opening.ladder level) start
  state.last opening
  return (state, pool)

/-- The facts of an active opening `o` at `w` that the serializer of the pool and the balance of the pool read: the
activity bit reads one, the one-hots read the height and the row, the tree number and the height fit the level words,
each position has a first entry, and the first `row` words fit the allocated leaf and the fold. -/
structure OpeningFits (w : Word → UInt64) (o : Universal.Merkle.OpeningCells) (height width row : Nat) : Prop where
  active : eval w o.tree.active = 1
  heightAt : oneHotAt w o.tree.height = some height
  rowAt : oneHotAt w o.rowWords = some row
  number : o.tree.number < 2 ^ 31
  deep : height ≤ 64
  firsts : ∀ q ∈ positionsAt w o, ∃ x ∈ o.entries, (w x.1).toNat = q ∧ eval w x.2.2 = 0
  fits : row ≤ o.rowWords.high ∧ o.rowWords.high ≤ width
  shape : ∀ q ∈ positionsAt w o, (firstLeaf w o q).length = o.rowWords.high

theorem OpeningFits.committed {w : Word → UInt64} {o : Universal.Merkle.OpeningCells}
    {height width row : Nat} (h : OpeningFits w o height width row) (q : Nat) (hq : q ∈ positionsAt w o) :
    ((openingTree w o height).leafAt q).length = row := by
  simp only [openingTree, h.rowAt, Option.getD_some, List.length_take, h.shape q hq, Nat.min_eq_left h.fits.1]

/-- The opening `o` of level `i` and the part `part` of the value model that it adds to the pool at `w`, at the class
`c` with level-0 rows of `lanes` words. Where `c` has the level, the tree number is `i` and `part` has the tree of `o`
at the height of the level. Elsewhere the activity bit reads zero and `part` has no tree. -/
structure LevelOpening (w : Word → UInt64) (c : Config) (lanes i : Nat) (o : Universal.Merkle.OpeningCells)
    (part : HashPool.Pool K K) : Prop where
  inactive : c.folds.length ≤ i → eval w o.tree.active = 0 ∧ part.trees = []
  active : i < c.folds.length → o.tree.number = i ∧ part.trees = [openingTree w o (classHeight c i)] ∧
    OpeningFits w o (classHeight c i) (classLeaf c i) (classRow c lanes i)

/-- The extract direction of the levels and the last part. Each run keeps the records of the pool bounded. A level whose
activity bit is the constant zero adds no opening, so the openings of the pool are the openings of the levels of the
class `c`, then openings that do not read as active. Each satisfying assignment that reads the ladder as a class `c`
with level-0 rows of `lanes` words gives the parts of the value model that the openings add to the pool
(`LevelOpening`). Where back bytes open the tree of each part and no free claim of a part sits at an opened leaf of its
tree, the stock opening of `c` runs over the active front words and these back bytes, the last level's bytes first. -/
def LevelsAndLastKept : Prop :=
  ∀ {s : Builder} {t : Transcript}, Allocated s → Ready t s → ∀ opening : Universal.Opening,
    ValBound opening.target s → Bounded opening.root s → LadderCells opening.ladder s → LadderShape opening.ladder →
    (∀ top, opening.ladder.top = some top → opening.ladder.lanes.value ≤ 2 ^ top.folds[0]!) →
    (∀ q pt, Allocated q → s.values.size ≤ q.values.size → ListBound pt q →
      Checked q (opening.basis pt) ValBound (fun _ _ => True)) →
    Checked s ((levelsAndLast opening).run t)
      (fun r b => Ready r.2 b ∧ (∀ g ∈ r.1.2.gives, PackedBound g b) ∧ (∀ g ∈ r.1.2.takes, PackedBound g b) ∧
        r.1.2.units = #[])
      (fun w r => ∀ c lanes, LadderReads w opening.ladder c → OneHotReads w opening.ladder.lanes lanes →
        lanes ≤ 2 ^ c.folds[0]! →
        ∃ parts, parts.length = r.1.2.openings.size ∧ AddsAll w {} r.1.2 parts ∧
          (∀ i o part, r.1.2.openings[i]? = some o → parts[i]? = some part → LevelOpening w c lanes i o part) ∧
          ∀ backs : List Bytes, backs.length ≤ c.folds.length → (∀ i part tree, parts[i]? = some part →
              part.trees = [tree] →
              OpensAt tree (classRow c lanes i) (backs.getD i []) ∧ FreeOff part tree) →
            ∀ G, WeightReadsAtU w opening.ladder.stack.high c.logN opening.basis G → ∃ added,
              BackRunU w t r.2 [(opening.root.map w, classHeight c 0, lanes)] added
                (backs.reverse.flatten) (whirLevels c.logN c.folds[0]! G 0 c.levels ⟨eval w opening.target, [], []⟩) ())

end VerifierCircuit.Proof
