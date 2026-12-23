module

public import Spec.Pi2.Compile

/-!
# π2's compiler, traced

`compileStepsT` is `Spec.Pi2.Compile.compileSteps` with its local tables returned: the expanded graph, the stream's
free bits, each Keccak-256 call's first permutation, the digests and rates, each element node's limbs, the claim
hashes' messages. It is a **certificate**: nothing trusts it, the checks of `Pi2.Circuit.Graph` read it against the
compiled circuit and its flow, so it matters only that it passes them (it does when it replays the compiler's run,
value for value, which it does by running the same steps).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2.Layout Spec.Pi2.Compile Builder

/-- A free element's bits in a hashed claim's message (`compile::free_element_bits`): its limbs, its 192 free bits
(byte by byte, high byte first, low bit first), their packings and the sums the zero port reads. -/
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

/-- **The compiler's tables.** -/
structure Trace where
  nodes : Array Spec.Pi1.Node
  map : Array Nat
  live : Array Bool
  hashed : Array Bool
  firstBlock : Array Bool
  bitSelf : Array Nat
  bitCopy : Array Nat
  publicSelf : Array Nat
  publicCopy : Array Nat
  /-- Per (expanded) node: the first permutation of its Keccak-256 call. -/
  perm : Std.HashMap Nat Nat
  digests : Std.HashMap Nat (Array Nat)
  rates : Std.HashMap Nat (Array Nat)
  statementLimb : Array Nat
  limbs : Std.HashMap Nat (Array Nat)
  claims : List ClaimRec
  deriving Inhabited

/-- `free_element_bits`, its bits, packings and sums returned. -/
def freeElementBitsT (message : Array Bit) (l : Array Nat) : BM (Array Bit × FreeElem) := do
  let mut message := message
  let mut limbBits : Array (List (Nat × Nat)) := #[[], [], []]
  let mut bits : Array Nat := #[]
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
      limbBits := limbBits.modify li (· ++ [(e, v)])
  let packed := #[← pack (limbBits.getD 0 []), ← pack (limbBits.getD 1 []), ← pack (limbBits.getD 2 [])]
  let sum ← arith .add packed l true
  portOf sum .zero
  return (message, ⟨l, bits, packed, sum⟩)

/-- **`compile_hashing`'s steps, traced** (`Spec.Pi2.Compile.compileSteps`, the same steps in the same order). -/
def compileStepsT (pi1 : Pi1Record) (hashedClaims : List Nat) : BM Trace := do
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
  initSponge
  initBools
  initPacker
  initArith
  initPorts
  let cu ← copyUnits
  modify fun s ↦ { s with copies := cu }
  let mut hashed : Array Bool := Array.replicate streamLen false
  let mut firstBlock : Array Bool := Array.replicate streamLen false
  for (node, id) in g.zipIdx do
    if let .hash _ frm upto := node then
      if isLive id then
        for i in [frm:upto] do hashed := hashed.set! i true
        for i in [frm:min upto (frm + firstBlockBytes)] do firstBlock := firstBlock.set! i true
  let mut bitSelf : Array Nat := Array.replicate (8 * streamLen) noneV
  let mut bitCopy : Array Nat := Array.replicate (8 * streamLen) noneV
  for i in [0:streamLen] do
    if hashed.getD i false then
      for j in [0:8] do
        if firstBlock.getD i false then
          let (v, c) ← bitAndCopy
          bitSelf := bitSelf.set! (8 * i + j) v
          bitCopy := bitCopy.set! (8 * i + j) c
        else
          let (v, r, role) ← bitFused
          modify fun s ↦ { s with fused := s.fused.insert v (r, role) }
          bitSelf := bitSelf.set! (8 * i + j) v
  let mut publicSelf : Array Nat := #[]
  let mut publicCopy : Array Nat := #[]
  for _ in [0:256] do
    let (v, c) ← bitAndCopy
    publicSelf := publicSelf.push v
    publicCopy := publicCopy.push c
  let streamBit := fun (i : Nat) ↦ bitSelf.getD i 0
  let mut lanesOf : Std.HashMap Nat Nat := {}
  for (node, id) in g.zipIdx do
    if let .wide h k := node then
      if isLive id then lanesOf := lanesOf.insert h (max (lanesOf.getD h 4) (4 + 3 * k))
  let mut digests : Std.HashMap Nat (Array Nat) := {}
  let mut rates : Std.HashMap Nat (Array Nat) := {}
  let mut perm : Std.HashMap Nat Nat := {}
  for (node, id) in g.zipIdx do
    if isLive id then
      match node with
      | .seed =>
        let message := constantBits pi1Name ++ constantBits pi1.iv ++ publicCopy.map Bit.v
        perm := perm.insert id (← get).permutations
        digests := digests.insert id (← keccak256 message)
      | .hash st frm upto =>
        let mut message : Array Bit := (digests.getD st #[]).map Bit.v
        for i in [frm:upto] do
          for j in [0:8] do
            let k := 8 * i + j
            message := message.push (.v (if bitCopy.getD k noneV != noneV then bitCopy.getD k 0 else streamBit k))
        let lanes := lanesOf.getD id 4
        perm := perm.insert id (← get).permutations
        let out ← keccak256Lanes message lanes
        digests := digests.insert id (out.extract 0 256)
        if lanes > 4 then rates := rates.insert id out
      | _ => pure ()
  let mut statementLimb : Array Nat := #[]
  for k in [0:4] do statementLimb := statementLimb.push (← pack (beBits (publicSelf.getD · 0) (8 * k) 8))
  let mut uses : Array Nat := Array.replicate g.size 0
  for (node, id) in g.zipIdx do
    if isLive id then
      match node with
      | .add a c | .mul a c =>
        uses := uses.modify a (· + 1)
        if a != c then uses := uses.modify c (· + 1)
      | _ => pure ()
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
        limbs := limbs.insert id #[← free, ← free, ← free]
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
  let mut claims : Array ClaimRec := #[]
  for (ci, k) in hashedClaims.zipIdx do
    let words := callWords.getD ci #[]
    let n := words.size - 4
    let mut message : Array Bit := constantBits (Spec.Frame.tag32 Spec.Frame.claimTag) ++ constantBits [1, n.toUInt8]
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
            let (m, fe) ← freeElementBitsT message (limbs.getD id #[])
            message := m
            frees := frees.push fe
        | _ =>
          let (m, fe) ← freeElementBitsT message (limbs.getD id #[])
          message := m
          frees := frees.push fe
      | _, .stream _ => pure ()
    let p := (← get).permutations
    let hash ← k320 message
    let mut hl : Array Nat := #[]
    for l in [0:5] do hl := hl.push (← pack (beBits (hash.getD · 0) (8 * l) 8))
    portOf hl (.claimHash k)
    claims := claims.push ⟨ci, message, p, hash, hl, frees.toList⟩
  return { nodes := g, map, live := liveNodes, hashed, firstBlock, bitSelf, bitCopy, publicSelf, publicCopy, perm,
           digests, rates, statementLimb, limbs, claims := claims.toList }

/-- The trace of the compiler's run with `hashed` of π1's claims hashed. -/
def traceOf (logWidth : Nat) (pi1 : Pi1Record) (hashed : List Nat) : Trace :=
  ((compileStepsT pi1 hashed).run (emptySt logWidth)).1

end Pi2.Circuit

end
