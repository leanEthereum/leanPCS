module

public import Spec.Pi2.Compile

/-!
# π2: the honest witness

`crates/leanvm/rec/src/circuit/compile.rs` (`Given`, `compile_hashing`'s `given`) and `layout.rs` (`Builder::finish`:
the words in value order, the witness), which `plan.rs` replays word for word on a proof's inputs (π1's public input
and stream):

* **the given words** (`Given`): a free value's or a self-referential slot's, from the inputs: a hashed stream byte's
  bit, a public input's bit, a limb of a 24-byte stream scalar no hash reads, a bit of a word made before (a hashed
  claim's free element). `givenSteps` is `compileSteps`' run up to its claims, with the given words recorded (the
  same builder calls in the same order, so the same values);
* **the words** (`Plan.words`), in value order: a given value's its source's, a produced value's its producer's
  formula on the words its row holds, plus its `κ`;
* **the witness** (`Plan.witness`): each position the word of the value its creation slot holds, or of the value
  ending at it (a free end), at its final position (`finish`'s row map); zero elsewhere;
* **the public reads** (`Plan.reads`): what `plan.rs` gives the prover, read off the witness at the ports: a hashed
  claim's `h40` (its five limbs, big-endian), a root's 40 bytes, an element's 24.
-/

@[expose] public section

namespace Spec.Pi2.Compile

open LeanVM.Parameters Spec.Pi2.Layout Builder

/-- **Where a given word comes from** (`Given`). -/
inductive Given where
  /-- The stream's bit `k` (byte `k / 8`, low bit first). -/
  | streamBit (k : Nat)
  /-- The public input's bit `k`. -/
  | publicBit (k : Nat)
  /-- Limb `limb` of the 24-byte big-endian scalar at stream byte `offset`: its bytes `16 − 8·limb .. 24 − 8·limb`. -/
  | limb (offset limb : Nat)
  /-- Bit `bit` of the word of `value`, a value made before (a hashed claim's free element, unpacked). -/
  | bit (value bit : Nat)
  deriving Inhabited, DecidableEq

/-- Bit `k` of bytes, low bit first, as a word `0` or `1`. -/
def bitWord (bytes : Array UInt8) (k : Nat) : K := K.ofBits ((bytes.getD (k / 8) 0).toNat / 2 ^ (k % 8) % 2)

/-- **A given word** on the inputs (`Given::word`), the words made before given (`Given.bit`'s). -/
def Given.word (publicInput stream : Array UInt8) (words : Array K) : Given → K
  | .streamBit k => bitWord stream k
  | .publicBit k => bitWord publicInput k
  | .limb offset l => K.ofBits (beNat ((List.range 8).map fun j ↦ stream.getD (offset + 16 - 8 * l + j) 0))
  | .bit v e => K.ofBits ((words.getD v 0).lane.toNat / 2 ^ e % 2)

/-- `free_element_bits` (`compileSteps.freeElementBits`), its given bits returned: bit `e` of limb `li` given as
`Given.bit`. -/
def freeElementBitsG (message : Array Bit) (l : Array Nat) : BM (Array Bit × Array (Nat × Given)) := do
  let mut message := message
  let mut given : Array (Nat × Given) := #[]
  let mut limbBits : Array (List (Nat × Nat)) := #[[], [], []]
  for byte in [0:24] do
    let (li, e0) := (2 - byte / 8, 8 * (7 - byte % 8))
    for bit in [0:8] do
      let e := e0 + bit
      let v ← if message.size < rateBits then do
          let (v, c) ← bitAndCopy
          message := message.push (.v c)
          pure v
        else do
          let (v, r, role) ← bitFused
          modify fun s ↦ { s with fused := s.fused.insert v (r, role) }
          message := message.push (.v v)
          pure v
      given := given.push (v, .bit (l.getD li 0) e)
      limbBits := limbBits.modify li (· ++ [(e, v)])
  let packed := #[← pack (limbBits.getD 0 []), ← pack (limbBits.getD 1 []), ← pack (limbBits.getD 2 [])]
  let sum ← arith .add packed l true
  portOf sum .zero
  return (message, given)

/-- **`compile_hashing`'s steps up to its claims, the given words recorded** (`compile.rs`'s `given`): the steps of
`compileSteps` in the same order, so every value is the same; the steps after the claims make no given word. -/
def givenSteps (pi1 : Pi1Record) (hashedClaims : List Nat) : BM (Array (Nat × Given)) := do
  let (g, map) := expand pi1
  let mapped := fun (w : Word) ↦ match w with
    | .node id => Word.node (map.getD id 0)
    | other => other
  let callWords : Array (Array Word) := (pi1.calls.map fun c ↦ (c.map mapped).toArray).toArray
  let zero : List Nat := pi1.zero.map (map.getD · 0)
  let outputs := (callWords.toList.flatMap fun c ↦ c.toList.filterMap fun w ↦ match w with
    | .node id => some id
    | _ => none) ++ zero
  let liveNodes := live g outputs
  let isLive := fun (id : Nat) ↦ liveNodes.getD id false
  let nodeAt := fun (id : Nat) ↦ g.getD id default
  let streamLen := pi1.streamLen
  -- The builder and the units, in the Rust's order of their regions.
  initSponge
  initBools
  initPacker
  initArith
  initPorts
  let cu ← copyUnits
  modify fun s ↦ { s with copies := cu }
  -- The stream's hashed bytes, and those in a call's first block.
  let mut hashed : Array Bool := Array.replicate streamLen false
  let mut firstBlock : Array Bool := Array.replicate streamLen false
  for (node, id) in g.zipIdx do
    if let .hash _ frm upto := node then
      if isLive id then
        for i in [frm:upto] do hashed := hashed.set! i true
        for i in [frm:min upto (frm + firstBlockBytes)] do firstBlock := firstBlock.set! i true
  -- Free bits: the stream's hashed bytes', then the public input's.
  let mut given : Array (Nat × Given) := #[]
  let mut bitSelf : Array Nat := Array.replicate (8 * streamLen) noneV
  let mut bitCopy : Array Nat := Array.replicate (8 * streamLen) noneV
  for i in [0:streamLen] do
    if hashed.getD i false then
      for j in [0:8] do
        if firstBlock.getD i false then
          let (v, c) ← bitAndCopy
          bitSelf := bitSelf.set! (8 * i + j) v
          bitCopy := bitCopy.set! (8 * i + j) c
          given := given.push (v, .streamBit (8 * i + j))
        else
          let (v, r, role) ← bitFused
          modify fun s ↦ { s with fused := s.fused.insert v (r, role) }
          bitSelf := bitSelf.set! (8 * i + j) v
          given := given.push (v, .streamBit (8 * i + j))
  let mut publicSelf : Array Nat := #[]
  let mut publicCopy : Array Nat := #[]
  for i in [0:256] do
    let (v, c) ← bitAndCopy
    given := given.push (v, .publicBit i)
    publicSelf := publicSelf.push v
    publicCopy := publicCopy.push c
  let streamBit := fun (i : Nat) ↦ bitSelf.getD i 0
  -- Keccak-256 calls, in the chain's order; a hash a live wide challenge reads gives its rate's lanes up to it.
  let mut lanesOf : Std.HashMap Nat Nat := {}
  for (node, id) in g.zipIdx do
    if let .wide h k := node then
      if isLive id then lanesOf := lanesOf.insert h (max (lanesOf.getD h 4) (4 + 3 * k))
  let mut digests : Std.HashMap Nat (Array Nat) := {}
  let mut rates : Std.HashMap Nat (Array Nat) := {}
  for (node, id) in g.zipIdx do
    if isLive id then
      match node with
      | .seed =>
        let message := constantBits pi1Name ++ constantBits pi1.iv ++ publicCopy.map Bit.v
        digests := digests.insert id (← keccak256 message)
      | .hash st frm upto =>
        let mut message : Array Bit := (digests.getD st #[]).map Bit.v
        for i in [frm:upto] do
          for j in [0:8] do
            let k := 8 * i + j
            message := message.push (.v (if bitCopy.getD k noneV != noneV then bitCopy.getD k 0 else streamBit k))
        let lanes := lanesOf.getD id 4
        let out ← keccak256Lanes message lanes
        digests := digests.insert id (out.extract 0 256)
        if lanes > 4 then rates := rates.insert id out
      | _ => pure ()
  -- The statement's limbs (its four big-endian words), packed once.
  let mut statementLimb : Array Nat := #[]
  for k in [0:4] do statementLimb := statementLimb.push (← pack (beBits (publicSelf.getD · 0) (8 * k) 8))
  -- Uses left of each node.
  let mut uses : Array Nat := Array.replicate g.size 0
  for (node, id) in g.zipIdx do
    if isLive id then
      match node with
      | .add a c | .mul a c =>
        uses := uses.modify a (· + 1)
        if a != c then uses := uses.modify c (· + 1)
      | _ => pure ()
  -- Element nodes' limbs, in node order; whether its limbs may still end at a unit's slots.
  let mut limbs : Std.HashMap Nat (Array Nat) := {}
  let mut endable : Std.HashMap Nat Bool := {}
  for (node, id) in g.zipIdx do
    if !isLive id then continue
    let zeroPair : BM (Array Nat) := do pure #[← fresh false, ← fresh false]
    match node with
    | .const c0 c1 c2 =>
      limbs := limbs.insert id #[← konst c0, ← konst c1, ← konst c2]
      endable := endable.insert id true
    | .statement k =>
      let z ← zeroPair
      limbs := limbs.insert id (#[statementLimb.getD k 0] ++ z)
      endable := endable.insert id true
    | .input offset len =>
      if !(List.range len).all fun i ↦ hashed.getD (offset + i) false then
        let l0 ← free
        let l1 ← free
        let l2 ← free
        limbs := limbs.insert id #[l0, l1, l2]
        given := given ++ #[(l0, .limb offset 0), (l1, .limb offset 1), (l2, .limb offset 2)]
        endable := endable.insert id false
      else
        let packAt := fun (first n : Nat) ↦ pack (beBits streamBit first n)
        if len == 24 then
          limbs := limbs.insert id #[← packAt (offset + 16) 8, ← packAt (offset + 8) 8, ← packAt offset 8]
        else if len == 16 then
          let c0 ← packAt (offset + 8) 8
          let c1 ← packAt offset 8
          limbs := limbs.insert id #[c0, c1, ← fresh false]
        else
          let c0 ← packAt offset len
          let z ← zeroPair
          limbs := limbs.insert id (#[c0] ++ z)
        endable := endable.insert id true
    | .low h =>
      let d := digests.getD h #[]
      let limb := fun (i : Nat) ↦ pack (beBits (d.getD · 0) (24 - 8 * i) 8)
      limbs := limbs.insert id #[← limb 0, ← limb 1, ← limb 2]
      endable := endable.insert id true
    | .wide h k =>
      let rt := rates.getD h #[]
      let limb := fun (i : Nat) ↦ pack (beBits (rt.getD · 0) (24 * k + 24 - 8 * i) 8)
      limbs := limbs.insert id #[← limb 0, ← limb 1, ← limb 2]
      endable := endable.insert id true
    | .narrow h =>
      let d := digests.getD h #[]
      let l0 ← pack (beBits (d.getD · 0) 24 8)
      let l1 ← pack (beBits (d.getD · 0) 16 8)
      let l2 ← pack (beBits (d.getD · 0) 12 4)
      limbs := limbs.insert id #[l0, l1, l2]
      endable := endable.insert id true
    | .bits v shift width =>
      let (offset, len) := match nodeAt v with
        | .input o l => (o, l)
        | _ => (0, 0)
      let field := (beBits streamBit offset len).filterMap fun (e, x) ↦
        if shift ≤ e && e < shift + width then some (e - shift, x) else none
      let z ← zeroPair
      match field with
      | [] =>
        limbs := limbs.insert id (#[← fresh false] ++ z)
        endable := endable.insert id true
      | [(0, x)] =>
        limbs := limbs.insert id (#[x] ++ z)
        endable := endable.insert id false
      | _ =>
        limbs := limbs.insert id (#[← pack field] ++ z)
        endable := endable.insert id true
    | .add x y | .mul x y =>
      let op : Op := match node with
        | .add .. => .add
        | _ => if x == y then .square else .mul
      let (lx, ly) := (limbs.getD x #[], limbs.getD y #[])
      let (ex, ey) := (endable.getD x false, endable.getD y false)
      let endX := ex && (!ey || uses.getD x 0 ≤ uses.getD y 0)
      let (a, c, end_, ended) :=
        if op == .square then (lx, lx, ex, x)
        else if endX then (lx, ly, true, x)
        else if ey then (ly, lx, true, y)
        else (lx, ly, false, x)
      if end_ then endable := endable.insert ended false
      uses := uses.modify x (· - 1)
      if x != y then uses := uses.modify y (· - 1)
      limbs := limbs.insert id (← arith op a c end_)
      endable := endable.insert id true
    | _ => pure ()
  -- π1's claims hashed here: `h40("leanPCS-claim", claim)`, a five-limb port each.
  for (ci, k) in hashedClaims.zipIdx do
    let words := callWords.getD ci #[]
    let n := words.size - 4
    let mut message : Array Bit := constantBits (Frame.tag32 Frame.claimTag) ++ constantBits [1, n.toUInt8]
    for (w, wk) in words.zipIdx do
      match wk, w with
      | 0, .stream at_ =>
        for i in [8 * at_:8 * (at_ + 40)] do
          let bit ← if message.size < rateBits then copy (streamBit i) else pure (streamBit i)
          message := message.push (.v bit)
      | 1, .stream _ => pure ()
      | 0, .const bytes => message := message ++ constantBits bytes
      | 1, .const bytes => message := message ++ constantBits (bytes.take 8)
      | _, .const bytes => message := message ++ constantBits (bytes.drop 8)
      | _, .node id =>
        match nodeAt id with
        | .const c0 c1 c2 => message := message ++ constantBits ((elementWord ⟨⟨c0⟩, ⟨c1⟩, ⟨c2⟩⟩).drop 8)
        | .input offset 24 =>
          if (List.range 24).all fun i ↦ hashed.getD (offset + i) false then
            for i in [8 * offset:8 * (offset + 24)] do
              let bit ← if message.size < rateBits then copy (streamBit i) else pure (streamBit i)
              message := message.push (.v bit)
          else
            let (m, gs) ← freeElementBitsG message (limbs.getD id #[])
            message := m
            given := given ++ gs
        | _ =>
          let (m, gs) ← freeElementBitsG message (limbs.getD id #[])
          message := m
          given := given ++ gs
      | _, .stream _ => pure ()
    let hash ← k320 message
    let mut hl : Array Nat := #[]
    for l in [0:5] do hl := hl.push (← pack (beBits (hash.getD · 0) (8 * l) 8))
    portOf hl (.claimHash k)
  return given

/-- The claims the compiler hashes (`compile::pi2`'s choice, `compileLayout`'s loop): as many of π1's hashable claims
as fit `2^24` positions, the last dropped first. -/
def hashedOf (logWidth : Nat) (pi1 : Pi1Record) : List Nat :=
  let hashed0 := pi1.hashable.filter (· < pi1.calls.length)
  ((List.range (hashed0.length + 1)).foldl (fun (acc : Option (List Nat)) d ↦
    match acc with
    | some h => some h
    | none =>
      let h := hashed0.take (hashed0.length - d)
      let f := compileHashing logWidth pi1 h
      if (f.circuit.logN ≤ fitLogN && f.positionsUsed ≤ 2 ^ fitLogN) || d == hashed0.length then some h
      else none) none).getD []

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

/-- **π2's witness plan** of a compiled circuit: the circuit, the builder's state after the compiler's run and
`finish`, and the given words' sources. -/
structure Plan where
  layout : Layout.Circuit
  state : St
  given : Array (Nat × Given)
  deriving Inhabited

/-- **The plan of π1's recorded graph** (`WitnessPlan::new`), in rows `rows`, `iv` π1's contract IV: the compiler's
run with the claims it hashes. -/
def planOf (rows : Rows) (graph : Pi1.Graph) (iv : Bytes) : Plan :=
  let pi1 := Pi1Record.ofGraph graph iv
  let hashed := hashedOf rows.logWidth pi1
  { layout := compileLayout rows graph iv
    state := ((compileSteps pi1 hashed *> finish).run (emptySt rows.logWidth)).2
    given := ((givenSteps pi1 hashed).run (emptySt rows.logWidth)).1 }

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
element's 24 (as a scalar, or its low 20 bytes if narrow): `adapt`'s reads, in order. -/
def Plan.reads (p : Plan) (witness : Array K) : Bytes :=
  let c := p.layout
  let (roots, elements) := c.publicCounts
  let be := fun (k : K) ↦ beBytes 8 k.lane.toNat
  let hashes := (List.range c.hashed.length).flatMap fun i ↦ (p.portLimbs witness (.claimHash i)).flatMap be
  let rootBytes := (List.range roots).flatMap fun i ↦ (p.portLimbs witness (.root i)).reverse.flatMap be
  let elementBytes := (List.range elements).flatMap fun i ↦
    let l := p.portLimbs witness (.element i)
    let bytes := be (l.getD 2 0) ++ be (l.getD 1 0) ++ be (l.getD 0 0)
    if c.narrow.contains i then bytes.drop 4 else bytes
  hashes ++ rootBytes ++ elementBytes

end Spec.Pi2

end
