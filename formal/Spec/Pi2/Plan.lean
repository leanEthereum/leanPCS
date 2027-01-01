module

public import Spec.Pi2.Compile

/-!
# π2: the honest witness

`crates/leanvm/rec_2/src/circuit/compile.rs` (`Given`, `compile_hashing`'s `given`) and `layout.rs` (`Builder::finish`:
the words in value order, the witness), which `plan.rs` replays word for word on a proof's inputs (the inner proof's
public input and stream):

* **the given words** (`Given`): a free value's or a self-referential slot's, from the inputs: a hashed stream byte's
  bit, a public input's bit, a limb of a 24-byte stream scalar no hash reads, a bit of a word made before (a hashed
  claim's free element), as the compiler's run records them (`compileSteps`, `Trace.given`);
* **the words** (`Plan.words`), in value order: a given value's its source's, a produced value's its producer's
  formula on the words its row holds, plus its `κ`;
* **the witness** (`Plan.witness`): each position the word of the value its creation slot holds, or of the value
  ending at it (a free end), at its final position (`finish`'s row map); zero elsewhere;
* **the public reads** (`Plan.reads`): what `plan.rs` gives the prover, read off the witness at the ports: a hashed
  claim's `h40` (its five limbs, big-endian), a root's 40 bytes, an element's 24.
-/

@[expose] public section

namespace Spec.Pi2.Compile

open LeanVM.Parameters Builder
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Bit `k` of bytes, low bit first, as a word `0` or `1`. -/
def bitWord (bytes : Array UInt8) (k : Nat) : K := K.ofBits ((bytes.getD (k / 8) 0).toNat / 2 ^ (k % 8) % 2)

/-- **A given word** on the inputs (`Given::word`), the words made before given (`Given.bit`'s). -/
def Given.word (publicInput stream : Array UInt8) (words : Array K) : Given → K
  | .streamBit k => bitWord stream k
  | .publicBit k => bitWord publicInput k
  | .limb offset l => K.ofBits (beNat ((List.range 8).map fun j ↦ stream.getD (offset + 16 - 8 * l + j) 0))
  | .bit v e => K.ofBits ((words.getD v 0).lane.toNat / 2 ^ e % 2)

/-- `finish`'s row map: each creation row's final row (the regions' rows in aligned blocks, the largest first). -/
def rowMap (s : St) : Array Nat := Id.run do
  let mut count : Array Nat := Array.replicate s.regions.size 0
  for r in s.rowRegion do count := count.modify r (· + 1)
  let padded := padCounts count s.regions
  let mut wanted : Array (Nat × Nat) := #[]
  for r in [0:padded.size] do
    for bit in [0:64] do
      if padded.getD r 0 / 2 ^ bit % 2 == 1 then wanted := wanted.push (bit, r)
  wanted := wanted.qsort fun a b ↦ a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut regionStarts : Array (Array (Nat × Nat)) := Array.replicate s.regions.size #[]
  let mut next := 0
  for (bit, r) in wanted do
    regionStarts := regionStarts.modify r (·.push (next, 2 ^ bit))
    next := next + 2 ^ bit
  let mut rows : Array Nat := Array.emptyWithCapacity s.rowRegion.size
  let mut cursor : Array (Nat × Nat) := Array.replicate s.regions.size (0, 0)
  for r in s.rowRegion do
    let (b, off) := cursor.getD r (0, 0)
    let (start, len) := (regionStarts.getD r #[]).getD b (0, 0)
    rows := rows.push (start + off)
    cursor := cursor.set! r (if off + 1 == len then (b + 1, 0) else (b, off + 1))
  return rows

/-- The formula of the slot at a creation position. -/
def St.formulaAt (s : St) (p : Nat) : Layout.Formula :=
  ((s.regions.getD (s.rowRegion.getD (p / 2 ^ s.logWidth) 0) default).roles.getD (p % 2 ^ s.logWidth) .forward)

/-- **The value ending at each free end** (`finish`'s `pulled_at_free_end`): a produced value with no slot placement
ends at the next expression slot that holds nothing and produces a value, in position order. -/
def freeEndValues (s : St) : Std.HashMap Nat Nat := Id.run do
  let total := s.rowRegion.size * 2 ^ s.logWidth
  let isSlot := fun (p : Nat) ↦ match s.formulaAt p with | .expr _ => true | _ => false
  let mut slotEnd : Array Nat := Array.replicate s.producer.size noneV
  for p in [0:total] do
    let v := s.cell.getD p noneV
    if v != noneV && isSlot p then slotEnd := slotEnd.set! v p
  let mut freeEnds : Array Nat := #[]
  for p in [0:total] do
    if isSlot p && s.cell.getD p noneV == noneV && s.produced.getD p noneV != noneV then
      freeEnds := freeEnds.push p
  let mut out : Std.HashMap Nat Nat := {}
  let mut next := 0
  for v in [0:s.producer.size] do
    if s.producer.getD v noneV != noneV && slotEnd.getD v noneV == noneV then
      out := out.insert (freeEnds.getD next noneV) v
      next := next + 1
  return out

end Spec.Pi2.Compile

namespace Spec.Pi2

open LeanVM.Parameters Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- **π2's witness plan** of a compiled circuit: the circuit, the builder's state after the compiler's run and
`finish`, and the given words' sources. -/
structure Plan where
  layout : Layout.Circuit
  state : St
  given : Array (Nat × Given)
  deriving Inhabited

/-- **The plan of a recorded graph** (`WitnessPlan::new`), in rows `rows`, `iv` the graph's IV: the compiler's
run with the claims it hashes. -/
def planOf (rows : Rows) (graph : Spec.Record.Graph) (iv : Bytes) : Plan :=
  let recording := Recording.ofGraph graph iv
  let hashed := hashedOf rows.logWidth recording
  { layout := compileLayout rows graph iv
    state := ((compileSteps recording hashed *> finish).run (emptySt rows.logWidth)).2
    given := ((compileSteps recording hashed).run (emptySt rows.logWidth)).1.given }

/-- **The words, in value order** (`finish`'s `words`): a given value's its source's on the inputs, a produced
value's its producer's formula on the words its row's slots hold (nothing held reads `0`), plus its `κ`. -/
def Plan.words (p : Plan) (publicInput stream : Bytes) : Array K := Id.run do
  let s := p.state
  let w := 2 ^ s.logWidth
  let (publicInput, stream) := (publicInput.toArray, stream.toArray)
  let given : Std.HashMap Nat Given := p.given.foldl (fun m (v, g) ↦ m.insert v g) {}
  let kappa : Std.HashMap Nat K := s.kappa.foldl (fun m (q, k) ↦ m.insert q k) {}
  let mut words : Array K := Array.emptyWithCapacity s.producer.size
  for v in [0:s.producer.size] do
    match given.get? v with
    | some g => words := words.push (g.word publicInput stream words)
    | none =>
      let q := s.producer.getD v noneV
      let word := match s.formulaAt q with
        | .expr poly => poly.eval (fun c ↦ words.getD (s.cell.getD (q / w * w + c) noneV) 0) + kappa.getD q 0
        | _ => 0
      words := words.push word
  return words

/-- **The witness** (`finish`'s `witness`): at each creation position's final position (`rowMap`), the word of the value
its slot holds, or of the value ending there (`freeEndValues`); zero at every other position. -/
def Plan.witness (p : Plan) (words : Array K) : Array K := Id.run do
  let s := p.state
  let w := 2 ^ s.logWidth
  let rows := rowMap s
  let ends := freeEndValues s
  let mut out : Array K := Array.replicate (2 ^ p.layout.logN) 0
  for q in [0:s.rowRegion.size * w] do
    let v := if s.cell.getD q noneV == noneV then ends.getD q noneV else s.cell.getD q noneV
    if v != noneV then out := out.set! (rows.getD (q / w) 0 * w + q % w) (words.getD v 0)
  return out

/-- A port's limbs on a witness: the words its row holds at roles `0 … L − 1` (`Ports::port`). -/
def Plan.portLimbs (p : Plan) (witness : Array K) (source : Layout.Source) : List K :=
  let w := 2 ^ p.layout.logWidth
  match p.layout.ports.find? (·.source == source) with
  | none => List.replicate source.limbs 0
  | some port => (List.range source.limbs).map fun l ↦ witness.getD (port.position / w * w + l) 0

/-- **The public reads' bytes** (`plan.rs`'s `PublicInputs`, as the prover sends them), off the witness's ports: each
hashed claim's hash (its five limbs, big-endian), each root's 40 bytes (limb `l` its bytes `32 − 8l .. 40 − 8l`), each
element's 24: `adapt`'s reads, in order. -/
def Plan.reads (p : Plan) (witness : Array K) : Bytes :=
  let c := p.layout
  let (roots, elements) := c.publicCounts
  let be := fun (k : K) ↦ beBytes 8 k.lane.toNat
  let hashes := (List.range c.hashed.length).flatMap fun i ↦ (p.portLimbs witness (.claimHash i)).flatMap be
  let rootBytes := (List.range roots).flatMap fun i ↦ (p.portLimbs witness (.root i)).reverse.flatMap be
  let elementBytes := (List.range elements).flatMap fun i ↦
    let l := p.portLimbs witness (.element i)
    be (l.getD 2 0) ++ be (l.getD 1 0) ++ be (l.getD 0 0)
  hashes ++ rootBytes ++ elementBytes

end Spec.Pi2

end
