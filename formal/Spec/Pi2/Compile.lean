module

public import Spec.Pi2.Compile.Keccak
public import Spec.Frame.H40

/-!
# π2: the compiler

`crates/leanvm/rec_2/src/circuit/compile.rs` (`pi2`, `compile`, `compile_hashing`, `konst`, `be_bits`,
`pair_coordinate`): the recorded graph (`Compile.Recording`), expanded, compiled into π2's circuit in rows of 8 (D8t)
or 32 (S32). The seed and the hashes are the transcript chain's calls (`chainLanes`, a 40-byte state) on
the template's rows; the stream's hashed bytes and the public input are free bits (a copy in a first block, an XOR
slot of their own after it); reads, challenges (a state's bytes `16 .. 40`, a wide draw's `16 + 24k ..`), the
statement and bit fields are packings of their bits into `K` limbs; sums and products are `E` units; constants are
zeros and packings of ones (no `κ`); the claims that fit are hashed by `h40("leanPCS-claim", ·)` (SHAKE256-320 of the
tagged claim) into five-limb ports, a challenge in such a claim by the chain's bits of it; the zero checks, the
statement, the roots and the calls' elements are ports. The circuit depends on the graph, its claims and the width
only, not on a proof's stream: the witness is not transcribed (`plan.rs` replays it for the prover).
-/

@[expose] public section

namespace Spec.Pi2.Compile

open LeanVM.Parameters Spec.Pi2.Layout Builder

/-- The positions π2's circuit must fit (`FIT_LOG_N`). -/
def fitLogN : Nat := 24

/-- The bytes of the first block a hash's message holds after its 40-byte state (`primitives::hash::RATE − STATE_BYTES`). -/
def firstBlockBytes : Nat := 136 - 40

/-- `be_bits(bit, first, nbytes)`: the big-endian integer's bits as `(exponent, value)`. -/
def beBits (bit : Nat → Nat) (first nbytes : Nat) : List (Nat × Nat) :=
  (List.range (8 * nbytes)).map fun e ↦ (e, bit (8 * (first + nbytes - 1 - e / 8) + e % 8))

/-- A constant word `c` (`konst`): a fresh zero or one, else packed from ones at `c`'s set bits. -/
def konst (c : UInt64) : BM Nat := do
  if c ≤ 1 then fresh (c == 1) else
    let mut bits : List (Nat × Nat) := []
    for e in [0:64] do
      if (c >>> e.toUInt64) &&& 1 == 1 then bits := bits ++ [(e, ← fresh true)]
    pack bits

/-- An element's word (`machine::element_word`): 8 zero bytes, then `c2, c1, c0` big-endian. -/
def elementWord (x : E) : Bytes :=
  List.replicate 8 0 ++ beBytes 8 x.c2.lane.toNat ++ beBytes 8 x.c1.lane.toNat ++ beBytes 8 x.c0.lane.toNat

/-- A call word's node as a paired batch makes it (`pair_coordinate`): `y_1(z) = z·z + z` or
`y_0(z) = z + β_1 · y_1(z)` of a challenge `z`: `(z, the coordinate)`. -/
def pairCoordinate (g : Array Node) (id : Nat) : Option (Nat × Nat) :=
  let node := fun (i : Nat) ↦ g.getD i default
  let isChallenge := fun (z : Nat) ↦ match node z with | .low _ | .wide _ _ => true | _ => false
  let y1Of := fun (i : Nat) ↦ match node i with
    | .add a b => [(a, b), (b, a)].findSome? fun (sq, z) ↦ match node sq with
      | .mul x y => if x == z && y == z && isChallenge z then some z else none
      | _ => none
    | _ => none
  match y1Of id with
  | some z => some (z, 1)
  | none => match node id with
    | .add a b => [(a, b), (b, a)].findSome? fun (z, product) ↦ match node product with
      | .mul c y => [(c, y), (y, c)].findSome? fun (c, y) ↦ match node c with
        | .const l0 l1 l2 =>
          if (⟨⟨l0⟩, ⟨l1⟩, ⟨l2⟩⟩ : E) == Spec.Transcript.cantorBeta1 && y1Of y == some z then some (z, 0) else none
        | _ => none
      | _ => none
    | _ => none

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

/-- A free element's bits in a hashed claim's message (`free_element_bits`): its limbs, its 192 free bits (byte by
byte, high byte first, low bit first), their packings and the sums the zero port reads. -/
structure FreeElem where
  limbs : Array Nat
  bits : Array Nat
  packed : Array Nat
  sum : Array Nat
  deriving Inhabited

/-- A hashed claim (`compile_hashing`'s claim hashes): its call, its message, its first permutation, the hash's 320
bits, its five packed limbs, its free elements in order. -/
structure ClaimRec where
  call : Nat
  message : Array Bit
  perm : Nat
  hash : Array Nat
  limbs : Array Nat
  free : List FreeElem
  deriving Inhabited

/-- **The compiler's tables**: the given words (`compile.rs`'s `given`: a free value's or a self-referential slot's
source on the inputs, which the prover's plan reads), and the local tables a certificate of the run reads: the
expanded graph, the stream's free bits, each chain hash's first permutation, the states and rates, each element
node's limbs, the claim hashes' messages. -/
structure Trace where
  given : Array (Nat × Given)
  nodes : Array Spec.Record.Node
  map : Array Nat
  live : Array Bool
  hashed : Array Bool
  firstBlock : Array Bool
  bitSelf : Array Nat
  bitCopy : Array Nat
  publicSelf : Array Nat
  publicCopy : Array Nat
  /-- Per (expanded) node: the first permutation of its chain hash. -/
  perm : Std.HashMap Nat Nat
  digests : Std.HashMap Nat (Array Nat)
  rates : Std.HashMap Nat (Array Nat)
  statementLimb : Array Nat
  limbs : Std.HashMap Nat (Array Nat)
  claims : List ClaimRec
  deriving Inhabited

/-- **The compiler's run** (`compile_hashing`): the builder after its steps (its circuit by `finish`), and its tables. -/
def compileSteps (recording : Recording) (hashedClaims : List Nat) : BM Trace := do
  let (g, map) := expand recording
  let mapped := fun (w : Word) ↦ match w with
    | .node id => Word.node (map.getD id 0)
    | other => other
  let callWords : Array (Array Word) := (recording.calls.map fun c ↦ (c.map mapped).toArray).toArray
  let zero : List Nat := recording.zero.map (map.getD · 0)
  let outputs := (callWords.toList.flatMap fun c ↦ c.toList.filterMap fun w ↦ match w with
    | .node id => some id
    | _ => none) ++ zero
  let liveNodes := live g outputs
  let isLive := fun (id : Nat) ↦ liveNodes.getD id false
  let nodeAt := fun (id : Nat) ↦ g.getD id default
  let streamLen := recording.streamLen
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
  -- The chain's hashes, in its order; a hash a live wide challenge reads gives its rate's lanes up to it (challenge
  -- `k`: lanes `2 + 3k ..= 4 + 3k`), another its state's 5.
  let mut lanesOf : Std.HashMap Nat Nat := {}
  for (node, id) in g.zipIdx do
    if let .wide h k := node then
      if isLive id then lanesOf := lanesOf.insert h (max (lanesOf.getD h stateLanes) (stateLanes + 3 * k))
  let mut digests : Std.HashMap Nat (Array Nat) := {}
  let mut rates : Std.HashMap Nat (Array Nat) := {}
  let mut perm : Std.HashMap Nat Nat := {}
  for (node, id) in g.zipIdx do
    if isLive id then
      match node with
      | .seed =>
        let message := constantBits (recording.name ++ recording.iv) ++ publicCopy.map Bit.v
        perm := perm.insert id (← get).permutations
        digests := digests.insert id (← chainLanes message stateLanes)
      | .hash st frm upto =>
        let mut message : Array Bit := (digests.getD st #[]).map Bit.v
        for i in [frm:upto] do
          for j in [0:8] do
            let k := 8 * i + j
            message := message.push (.v (if bitCopy.getD k noneV != noneV then bitCopy.getD k 0 else streamBit k))
        let lanes := lanesOf.getD id stateLanes
        perm := perm.insert id (← get).permutations
        let out ← chainLanes message lanes
        digests := digests.insert id (out.extract 0 (64 * stateLanes))
        if lanes > stateLanes then rates := rates.insert id out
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
      let limb := fun (i : Nat) ↦ pack (beBits (d.getD · 0) (32 - 8 * i) 8)
      limbs := limbs.insert id #[← limb 0, ← limb 1, ← limb 2]
      endable := endable.insert id true
    | .wide h k =>
      let rt := rates.getD h #[]
      let limb := fun (i : Nat) ↦ pack (beBits (rt.getD · 0) (24 * k + 32 - 8 * i) 8)
      limbs := limbs.insert id #[← limb 0, ← limb 1, ← limb 2]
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
  -- The claims hashed here: `h40("leanPCS-claim", claim)`, a five-limb port each.
  let mut claims : Array ClaimRec := #[]
  for (ci, k) in hashedClaims.zipIdx do
    let words := callWords.getD ci #[]
    let n := words.size - 3
    let mut message : Array Bit := constantBits (Frame.tag32 Frame.claimTag) ++ constantBits [1, n.toUInt8]
    let mut frees : Array FreeElem := #[]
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
            let (m, fe, gs) ← freeElementBits message (limbs.getD id #[])
            message := m
            frees := frees.push fe
            given := given ++ gs
        -- A challenge's 24 bytes are its state's bytes `16 .. 40`, the bits its limbs pack.
        | .low h =>
          for bit in (digests.getD h #[]).extract (8 * 16) (8 * 40) do
            let bit ← if message.size < rateBits then copy bit else pure bit
            message := message.push (.v bit)
        | .wide h k =>
          for bit in (rates.getD h #[]).extract (8 * (16 + 24 * k)) (8 * (40 + 24 * k)) do
            let bit ← if message.size < rateBits then copy bit else pure bit
            message := message.push (.v bit)
        | _ =>
          let (m, fe, gs) ← freeElementBits message (limbs.getD id #[])
          message := m
          frees := frees.push fe
          given := given ++ gs
      | _, .stream _ => pure ()
    let p := (← get).permutations
    let hash ← shake256Lanes message 5
    let mut hl : Array Nat := #[]
    for l in [0:5] do hl := hl.push (← pack (beBits (hash.getD · 0) (8 * l) 8))
    portOf hl (.claimHash k)
    claims := claims.push ⟨ci, message, p, hash, hl, frees.toList⟩
  closeFused
  -- Ports: the zero checks (padded with constant zeros to a power of two), the statement, the roots, the elements.
  let mut zeroPorts := 0
  for id in zero do
    match nodeAt id with
    | .const .. => pure ()
    | _ =>
      portOf (limbs.getD id #[]) .zero
      zeroPorts := zeroPorts + 1
  if zeroPorts > 1 then
    for _ in [zeroPorts:nextPow2 zeroPorts] do
      portOf #[← fresh false, ← fresh false, ← fresh false] .pad
  portOf statementLimb .statement
  let encoded := fun (ci : Nat) ↦ !hashedClaims.contains ci
  let named : List Nat := (List.range callWords.size).filter encoded |>.flatMap fun ci ↦
    (callWords.getD ci #[]).toList.filterMap fun w ↦ match w with
      | .stream at_ => some at_
      | _ => none
  let mut rootOf : Std.HashMap Nat Nat := {}
  let mut roots := 0
  for at_ in recording.rootsAt.filter named.contains do
    let mut rl : Array Nat := #[]
    for l in [0:5] do rl := rl.push (← pack (beBits streamBit (at_ + 40 - 8 - 8 * l) 8))
    rootOf := rootOf.insert at_ roots
    portOf rl (.root roots)
    roots := roots + 1
  let mut elementOf : Std.HashMap Nat Nat := {}
  let mut elementNodes : Array Nat := #[]
  let mut calls : Array (List CallWord) := #[]
  for (call, ci) in callWords.zipIdx do
    if !encoded ci then continue
    let mut ws : Array CallWord := #[]
    for w in call do
      match w with
      | .const bytes => ws := ws.push (.const bytes)
      | .stream at_ =>
        ws := ws.push (match rootOf.get? at_ with
          | some i => .root i
          | none => .rootTail (rootOf.getD (at_ - 32) 0))
      | .node id =>
        match nodeAt id, pairCoordinate g id with
        | .const c0 c1 c2, _ => ws := ws.push (.const (elementWord ⟨⟨c0⟩, ⟨c1⟩, ⟨c2⟩⟩))
        | _, some (z, coordinate) =>
          let e := elementOf.getD z elementNodes.size
          if !elementOf.contains z then
            elementOf := elementOf.insert z e
            elementNodes := elementNodes.push z
          ws := ws.push (.pair e coordinate)
        | _, none =>
          let e := elementOf.getD id elementNodes.size
          if !elementOf.contains id then
            elementOf := elementOf.insert id e
            elementNodes := elementNodes.push id
          ws := ws.push (.element e)
    calls := calls.push ws.toList
  for (id, e) in elementNodes.zipIdx do portOf (limbs.getD id #[]) (.element e)
  modify fun s ↦ { s with calls := calls.toList, hashed := hashedClaims }
  return { given, nodes := g, map, live := liveNodes, hashed, firstBlock, bitSelf, bitCopy, publicSelf, publicCopy,
           perm, digests, rates, statementLimb, limbs, claims := claims.toList }
where
  /-- A claim's element of no stream read: free bits of its big-endian bytes `c2, c1, c0` (a copy in the first block,
  an XOR slot after it), packed into limbs checked equal to the element's (a sum, a zero port); bit `e` of limb `li`
  given as `Given.bit`. -/
  freeElementBits (message : Array Bit) (l : Array Nat) : BM (Array Bit × FreeElem × Array (Nat × Given)) := do
    let mut message := message
    let mut given : Array (Nat × Given) := #[]
    let mut bits : Array Nat := #[]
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
        bits := bits.push v
        given := given.push (v, .bit (l.getD li 0) e)
        limbBits := limbBits.modify li (· ++ [(e, v)])
    let packed := #[← pack (limbBits.getD 0 []), ← pack (limbBits.getD 1 []), ← pack (limbBits.getD 2 [])]
    let sum ← arith .add packed l true
    portOf sum .zero
    return (message, ⟨l, bits, packed, sum⟩, given)

/-- The builder of rows of `2^logWidth`, its units not made. -/
def emptySt (logWidth : Nat) : St := { logWidth }

/-- **The circuit of a recording with `hashed` of its claims hashed** (`compile_hashing`), and its used
positions. -/
def compileHashing (logWidth : Nat) (recording : Recording) (hashed : List Nat) : Finished :=
  ((compileSteps recording hashed *> finish).run (emptySt logWidth)).1

/-- **π2's compiler's circuit** (`compile::pi2`): as many of the recording's hashable claims hashed as fit `2^24`
positions, the last dropped first. -/
def compileLayout (rows : Rows) (recording : Recording) : Layout.Circuit :=
  let claims := recording.calls.length
  let hashed0 := recording.hashable.filter (· < claims)
  -- One try a hashable claim dropped, and the last with none.
  ((List.range (hashed0.length + 1)).foldl (fun (acc : Option Layout.Circuit) d ↦
    match acc with
    | some c => some c
    | none =>
      let f := compileHashing rows.logWidth recording (hashed0.take (hashed0.length - d))
      if (f.circuit.logN ≤ fitLogN && f.positionsUsed ≤ 2 ^ fitLogN) || d == hashed0.length then some f.circuit
      else none) none).getD default

/-- The claims the compiler hashes (`compileLayout`'s choice). -/
def hashedOf (logWidth : Nat) (recording : Recording) : List Nat :=
  let hashed0 := recording.hashable.filter (· < recording.calls.length)
  ((List.range (hashed0.length + 1)).foldl (fun (acc : Option (List Nat)) d ↦
    match acc with
    | some h => some h
    | none =>
      let h := hashed0.take (hashed0.length - d)
      let f := compileHashing logWidth recording h
      if (f.circuit.logN ≤ fitLogN && f.positionsUsed ≤ 2 ^ fitLogN) || d == hashed0.length then some h
      else none) none).getD []

end Spec.Pi2.Compile

namespace Spec.Pi2

/-- **π2's compiler's circuit of a recorded graph** (`compile::pi2`) in rows `rows`, `iv` the graph's IV (which
the seed's hash reads). -/
def compileLayout (rows : Rows) (graph : Spec.Record.Graph) (iv : Bytes) : Layout.Circuit :=
  Compile.compileLayout rows (.ofGraph graph iv)

/-- **π2's circuit compiled from a recorded graph** (`compile::pi2`, then `pi2::adapt`), `iv` the graph's IV. -/
def compile (rows : Rows) (graph : Spec.Record.Graph) (iv : Bytes) : Circuit := adapt (compileLayout rows graph iv)

end Spec.Pi2

end
