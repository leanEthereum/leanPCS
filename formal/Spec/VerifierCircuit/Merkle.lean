module

public import Spec.VerifierCircuit.Multilinear

@[expose] public section

namespace Spec.VerifierCircuit.Merkle

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM LeanVM.Protocol LeanVM.Semantics
open LeanVM.Protocol.Compile (Opening)

def absorb (ws : List Word) : Build (List Digest) := do
  guard (ws.length % 17 = 0)
  let mut state : Option Lanes := none
  let mut digests : Array Digest := #[]
  for i in [:ws.length / 17] do
    let block := (ws.drop (17 * i)).take 17
    let input := Vector.ofFn (n := 17) fun j => block.getD j.val 0
    let mut lanes := state.getD (Vector.replicate 25 0)
    if state.isNone then
      lanes := Vector.ofFn fun j => if h : j.val < 17 then input[j.val] else 0
    else
      for group in [:6] do
        let start := 3 * group
        let grab := fun (l : List Word) => Val.fromLimbs (Vector.ofFn fun j => l.getD (start + j.val) 0)
        if ((input.toList.drop start).take 3).any (· != 0) then
          let sum ← (← (grab (lanes.toList.take 17)).add (grab input.toList)).limbs
          for j in [:min 3 (17 - start)] do lanes := lanes.set! (start + j) sum[j]!
    let next ← keccak_f lanes
    digests := digests.push #v[next[0], next[1], next[2], next[3]]
    state := some next
  return digests.toList

def grab (xs : List Word) (start : Nat) : Ext := Vector.ofFn fun j => xs.getD (start+j.val) 0

def write (start : Nat) (sum : Ext) (xs : List Nat) (lanes : Lanes) : Lanes :=
  xs.foldl (fun a j => a.set! (start+j) sum[j]!) lanes

/-- Adds group `group` of three input words to the rate of `lanes`. A group of zero cells is skipped. -/
def mix (input : Vector Word 17) (lanes : Lanes) (group : Nat) : Build Lanes := do
  let start := 3*group
  if !((input.toList.drop start).take 3).any (· != 0) then return lanes
  let out ← (← (Val.fromLimbs (grab (lanes.toList.take 17) start)).add (.fromLimbs (grab input.toList start))).limbs
  return write start out (List.range (min 3 (17-start))) lanes

/-- The state after one block of 17 words. The first block fills the rate, a later block is added to the state. -/
def absorbBlock (s : Option Lanes) (input : Vector Word 17) : Build Lanes := do
  let mixed ← match s with
    | none => pure (Vector.ofFn fun j : Fin 25 => if h : j.val < 17 then input[j.val] else 0)
    | some prev => (List.range 6).foldlM (mix input) prev
  keccak_f mixed

def pad (n j : Nat) : UInt64 :=
  ((if j = n then 1 else 0) + (if j = 17 * (n / 17 + 1) - 1 then 2 ^ 63 else 0) : Nat).toUInt64

def hash (ws : List Word) : Build Digest := do
  let padded ← (List.range (17 * (ws.length / 17 + 1))).mapM fun j => do
    if let some w := ws[j]? then return w
    Word.constant (pad ws.length j)
  liftM (← absorb padded).getLast?

def pair (a b : Digest) := hash (a.toList ++ b.toList)

abbrev Packed := Val × Val

def packed (d : Digest) : Packed := (.fromLimbs #v[d[0], d[1], d[2]], .ofWord d[3])

def digest (p : Packed) : Build Digest := do
  let lo ← p.1.limbs
  let hi ← p.2.limbs
  return #v[lo[0], lo[1], lo[2], hi[0]]

def switch (b : Val) (a s : Packed) : Build (Packed × Packed) := do
  let lo ← a.1.add s.1
  let hi ← a.2.add s.2
  let x ← (← b.mul lo).add a.1
  let y ← (← b.mul hi).add a.2
  return ((x, y), ← x.add lo, ← y.add hi)

def readPaths (sorted : List Nat) (height width : Nat) : Walk (List Opening) := do
  let distinct := sorted.eraseDups
  let mut indices := distinct
  let mut len := 8 * width * indices.length
  for _ in [:height] do
    let parents := (indices.map (· / 2)).eraseDups
    len := len + 32 * (2 * parents.length - indices.length)
    indices := parents
  let mut rest ← Transcript.read .back len
  let mut rows := #[]
  for q in distinct do
    let some (ws, tail) := LeanVM.Protocol.Compile.takeRowBack width rest | failure
    rows := rows.push (q, ws)
    rest := tail
  let nodes := rows.toList.map fun (q, ws) =>
    (q, Id.run (LeanVM.Protocol.Compile.merkleLeafDigestWith (m := Id) keccakF1600 ws))
  let some (levels, _, tail) := Id.run (LeanVM.Protocol.Compile.climbLevels (m := Id) keccakF1600 height nodes rest)
    | failure
  guard tail.isEmpty
  sorted.mapM fun q => do
    let some (_, ws) := rows.toList.find? (·.1 == q) | failure
    return ⟨q, ws, levels.zipIdx.map fun (ps, i) => LeanVM.Protocol.Compile.siblingIn ps (q / 2 ^ i)⟩

def prefixes (prev next : List Val) : Build (List Val) := do
  guard (prev.length = next.length)
  let mut same := [Val.constant 1]
  let mut greater := Val.constant 0
  for (a, b) in (prev.zip next).reverse do
    let eq ← same.head!.mul (← (← (Val.constant 1).add a).add b)
    greater ← greater.add (← (← same.head!.add eq).mul a)
    same := eq :: same
  greater.assertEq (.constant 0)
  return same

def equalIf (b x y : Val) : Build Unit := do
  (← b.mul (← x.add y)).assertEq (.constant 0)

def capDest (sorted : List Nat) (lower n : Nat) : List Nat := Id.run do
  let mut used := Array.replicate n false
  let mut dest := Array.replicate n n
  for (q, i) in sorted.zipIdx do
    let slot := q / 2 ^ lower
    if !used[slot]! then
      used := used.set! slot true
      dest := dest.set! i slot
  let mut free := (List.range n).filter fun i => !used[i]!
  for i in [:n] do
    if dest[i]! = n then
      dest := dest.set! i free.head!
      free := free.tail!
  return dest.toList

def capNode (live : Val) (d : Digest) (hint : Digest256) : Build Digest := do
  let p := packed (← hint.mapM Word.free)
  let q := packed d
  digest (← p.1.add (← live.mul (← q.1.add p.1)), ← p.2.add (← live.mul (← q.2.add p.2)))

structure Cap where
  root : Digest
  levels : Array (Array Digest)

def capRoot (records : List Packed) (opaqueLevels : Array (Array Digest256)) (dest : List Nat) : Build Cap := do
  let mut level : Array (Val × Digest) := #[]
  for ((lo, metadata), i) in (← shuffle records dest).zipIdx do
    let w ← metadata.limbs
    let live := Val.ofWord w[2]
    if i < opaqueLevels[0]!.size then
      equalIf live (.ofWord w[1]) (.constant (ofK (K.ofBits i)))
      level := level.push (live, ← capNode live (← digest (lo, .ofWord w[0])) opaqueLevels[0]![i]!)
    else live.assertEq (.constant 0)
  let mut levels := #[level.map Prod.snd]
  for hints in opaqueLevels.toList.drop 1 do
    let mut parents := #[]
    for (hint, i) in hints.toList.zipIdx do
      let (a, l) := level[2 * i]!
      let (b, r) := level[2 * i + 1]!
      let live ← (← a.add b).add (← a.mul b)
      parents := parents.push (live, ← capNode live (← pair l r) hint)
    level := parents
    levels := levels.push (level.map Prod.snd)
  let some (live, d) := level[0]? | failure
  live.assertEq (.constant 1)
  return ⟨d, levels⟩

/-- Raw cell addresses used to recover a pruned opening. Upper siblings are selected by the
assigned index in the cap levels. -/
structure PathCells where
  indexBits : List Word
  row : List Word
  siblings : List Digest

structure OpeningCells where
  paths : List PathCells
  cap : Array (Array Digest)
  deriving Inhabited

def opening (root : Digest) (height : Nat) (queries : List Val) (width : Nat)
    (fold : List Word → Build Val) : Walk (List Val × OpeningCells) := do
  if queries.isEmpty then return ([], ⟨[], #[]⟩)
  let n := 2 ^ log2Ceil queries.length
  let cap := min (log2Ceil queries.length) height
  let lower := height - cap
  let qs ← liftM (queries.mapM Val.value)
  let order := (qs.zipIdx.map fun (v, i) => (v.c0.lane.toNat, i)).mergeSort
    (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))
  let sorted := order.map Prod.fst
  let paths ← readPaths sorted height width
  let mut hints := ((List.range (cap + 1)).map fun j => Array.replicate (2 ^ (cap - j)) (default : Digest256)).toArray
  for p in paths do
    for j in [:cap] do
      let idx := (p.leafIndex / 2 ^ (lower + j)) ^^^ 1
      hints := hints.modify j (·.set! idx p.path[lower + j]!)
  let mut entries := #[]
  let mut rows := #[]
  let mut prevBits := []
  let mut prevRow := []
  let mut prevChildren : Array (Packed × Packed) := #[]
  let mut cells := #[]
  for (p, i) in paths.zipIdx do
    let bits ← booleans ((List.range height).map p.leafIndex.testBit)
    let same ← if i = 0 then pure (List.replicate (height + 1) (Val.constant 0)) else prefixes prevBits bits
    let ws ← p.leaf.mapM fun v => liftM (Word.free v.lane)
    let packedRow := (groupsOfThree ws).map fun g => Val.fromLimbs (Vector.ofFn fun j => g.getD j.val 0)
    for (a, b) in packedRow.zip prevRow do equalIf same[0]! a b
    let mut node ← hash ws
    let mut children := #[]
    let mut siblings := #[]
    for j in [:lower] do
      let sib ← liftM (p.path[j]!.mapM Word.free)
      siblings := siblings.push sib
      let ordered ← switch bits[j]! (packed node) (packed sib)
      if i > 0 then
        let prev := prevChildren[j]!
        for (a, b) in [(ordered.1.1, prev.1.1), (ordered.1.2, prev.1.2),
            (ordered.2.1, prev.2.1), (ordered.2.2, prev.2.2)] do equalIf same[j+1]! a b
      node ← pair (← digest ordered.1) (← digest ordered.2)
      children := children.push ordered
    let first ← (Val.constant 1).add same[lower]!
    let high ← pack (bits.drop lower) 0
    let metadata := Val.fromLimbs #v[node[3], (← high.limbs)[0], (← first.limbs)[0]]
    entries := entries.push ((packed node).1, metadata)
    let index ← (← pack (bits.take lower) 0).add (← high.mul (.constant (ofK (K.ofBits (2 ^ lower)))))
    rows := rows.push (index, ← fold ws)
    let bitWords ← bits.mapM fun b => do pure (← b.limbs)[0]
    cells := cells.push ⟨bitWords, ws, siblings.toList⟩
    prevBits := bits
    prevRow := packedRow
    prevChildren := children
  let zero := Val.constant 0
  let capTree ← capRoot (entries.toList ++ List.replicate (n - entries.size) (zero, zero))
    hints (capDest sorted lower n)
  for (a, b) in capTree.root.toList.zip root.toList do (Val.ofWord a).assertEq (.ofWord b)
  let sentinel := Val.constant (ofK (K.ofBits (2 ^ height)))
  let result ← shuffle (rows.toList ++ List.replicate (n - rows.size) (sentinel, zero))
    (order.map Prod.snd ++ (List.range' queries.length (n - queries.length)))
  for ((index, _), i) in result.zipIdx do index.assertEq (queries.getD i sentinel)
  return ((result.take queries.length).map Prod.snd, ⟨cells.toList, capTree.levels⟩)

end Spec.VerifierCircuit.Merkle
