module

public import Pi2.Eval.Circuit.Expand

/-!
# π2's compiled circuit: the checks of the ports and of the hashed claims

`crates/leanvm/rec_2/src/circuit/compile.rs`'s ports and claim hashes, as evaluable checks against the circuit, its flow
and the compiler's trace:

* the statement port's limbs are the statement limbs, each packing the public input's bytes (`stmtPortOk`);
* each of the graph's zero checks is a constant zero, or a zero port's limbs are its image's limbs (`zeroPortsOk`);
* each hashed claim (`claimOk`): its message spells `tag32("leanPCS-claim") ‖ claim` (the claim's words as chunks:
  constant bytes, stream bytes, an element's 24 bytes, `claimChunks`; a challenge spelled by its hash's bits, from a
  live hash before it (`sourceOk`); another element neither constant nor a hashed read spelled by free bits whose
  packings equal its limbs, by a zero port of their sums); SHAKE256-320's chain on it; its hash's five limbs packed
  into its port.

The definitions alone, without the proofs about them, so that `pi1-witness-check` compiles no proof module;
`Pi2.Circuit.Claims` joins them to the proofs.
-/

@[expose] public section

namespace Pi2.Circuit

open Spec.Pi2 Spec.Pi2.Compile Lay

/-- **A chunk of a hashed claim's message**: constant bytes, stream bytes `at .. at + len`, an (expanded) node's
element's 24 bytes. -/
inductive Chunk where
  | bytes (b : Spec.Bytes)
  | stream (at_ len : Nat)
  | elem (node : Nat)
  deriving Inhabited

/-- The words of a claim after its root (`compile_hashing`'s words `2 ..`). -/
def restChunks (map : Array Nat) : List Spec.Record.Word → Option (List Chunk)
  | [] => some []
  | .const x :: rest => (restChunks map rest).map (.bytes ((Spec.beBytes 32 x).drop 8) :: ·)
  | .node id :: rest => (restChunks map rest).map (.elem (map.getD id 0) :: ·)
  | .stream _ :: _ => none

/-- **A claim's chunks**: the tag and header, the root (the stream's 40 bytes, or a constant root), the other words. -/
def claimChunks (map : Array Nat) (words : List Spec.Record.Word) : Option (List Chunk) :=
  let header := Chunk.bytes (Spec.Frame.tag32 Spec.Frame.claimTag ++ [1, (words.length - 3).toUInt8])
  match words with
  | .stream a :: .stream b :: rest =>
    if b = a + 32 then (restChunks map rest).map (header :: .stream a 40 :: ·) else none
  | .const x :: .const y :: rest =>
    (restChunks map rest).map (header :: .bytes (Spec.beBytes 32 x ++ (Spec.beBytes 32 y).take 8) :: ·)
  | _ => none

/-- **A message bit's source**: a constant, the stream's bit `k`, bit `q` of free element `e`, the chain's bit `id`. -/
inductive MBit where
  | const (b : Bool)
  | stream (k : Nat)
  | free (e q : Nat)
  | forward (id : Nat)
  deriving Inhabited

/-- The bits of constant bytes. -/
def constMBits (b : Spec.Bytes) : List MBit := (List.range (8 * b.length)).map fun i ↦ .const (bitOf b i)

/-- The bits of stream bytes `at .. at + len`. -/
def streamMBits (at_ len : Nat) : List MBit := (List.range (8 * len)).map fun k ↦ .stream (8 * at_ + k)

/-- The bits `8 (16 + 24k) .. 8 (40 + 24k)` of a state or a rate, the bytes of its challenge `k`. -/
def challengeSlice (src : Array Nat) (k : Nat) : Array Nat :=
  src.extract (8 * (16 + 24 * k)) (8 * (40 + 24 * k))

/-- The chain's bits of challenge `k` of a state or a rate. -/
def forwardedBits (src : Array Nat) (k : Nat) : List MBit :=
  (challengeSlice src k).toList.map .forward

/-- A chunk's bits (`compile_hashing`'s cases), `e` the free elements before it; and the free elements' nodes it adds:
a constant node's element is constant bits, a hashed 24-byte read's its stream bits, a challenge the chain's bits, any
other element free bits. -/
def chunkBits (tr : Trace) (e : Nat) : Chunk → List MBit × List Nat
  | .bytes b => (constMBits b, [])
  | .stream a len => (streamMBits a len, [])
  | .elem x =>
    match tr.nodes.getD x default with
    | .const c0 c1 c2 => (constMBits ((elementWord ⟨⟨c0⟩, ⟨c1⟩, ⟨c2⟩⟩).drop 8), [])
    | .input o 24 =>
      if (List.range 24).all fun i ↦ tr.hashed.getD (o + i) false then (streamMBits o 24, [])
      else ((List.range 192).map (.free e ·), [x])
    | .low h => (forwardedBits (tr.digests.getD h #[]) 0, [])
    | .wide h k => (forwardedBits (tr.rates.getD h #[]) k, [])
    | _ => ((List.range 192).map (.free e ·), [x])

/-- The chunks' bits and the free elements' nodes, in order. -/
def chunksBits (tr : Trace) : List Chunk → Nat → List MBit × List Nat
  | [], _ => ([], [])
  | ch :: rest, e =>
    let (b, f) := chunkBits tr e ch
    let (b', f') := chunksBits tr rest (e + f.length)
    (b ++ b', f ++ f')

/-- A challenge's source is a live hash before it, and a wide challenge `1 ≤ k ≤ 4` has its rate's bits. -/
def sourceOk (tr : Trace) (x : Nat) : Bool :=
  let valid (h : Nat) := decide (h < x) && tr.live.getD h false && isHashNode (tr.nodes.getD h default)
  match tr.nodes.getD x default with
  | .low h => valid h
  | .wide h k => valid h && decide (1 ≤ k ∧ k ≤ 4 ∧ 8 * (40 + 24 * k) ≤ (tr.rates.getD h #[]).size)
  | _ => true

section Checks

variable (c : Layout.Circuit) (F : Flow) (tr : Trace) (insts : Array InstIO) (stop : Nat → Bool)

/-- The first position of the row of port `J`. -/
def portRow (J : Nat) : Nat := (c.ports.getD J default).position / width c * width c

/-- Port `J`'s limbs `0 .. n` are the values `L` (placed in range). -/
def portLimbsOk (J : Nat) (L : List Nat) : Bool :=
  L.zipIdx.all fun (u, l) ↦ decide (portRow c J + l < size c) && u != noneV && F.cellAt (portRow c J + l) == u

/-- **The statement port**: its four limbs the statement limbs, each packing its 8 bytes of the public bits. -/
def stmtPortOk : Bool :=
  let J := portOf c .statement
  (c.ports.getD J default).source == .statement && tr.statementLimb.size == 4 &&
    portLimbsOk c F J tr.statementLimb.toList &&
    (List.range 4).all fun k ↦ packEq c F (tr.statementLimb.getD k 0) (beBits (tr.publicSelf.getD · 0) (8 * k) 8)

/-- **The graph's zero checks**: each a constant zero, or a live element node whose limbs a zero port holds. -/
def zeroPortsOk (graph : Spec.Record.Graph) : Bool :=
  graph.zero.all fun id ↦
    decide (id < graph.nodes.size) &&
    let x := tr.map.getD id 0
    match tr.nodes.getD x default with
    | .const a b c' => a == 0 && b == 0 && c' == 0 && decide (x < tr.nodes.size)
    | n => !isHashNode n && tr.live.getD x false && decide (x < tr.nodes.size) &&
      (List.range c.ports.length).any fun J ↦
        (c.ports.getD J default).source == .zero && portLimbsOk c F J (limbsOf tr x).toList

/-- A message bit as its source says. -/
def mbitOk (cr : ClaimRec) (m : Bit) : MBit → Bool
  | .const b => m == if b then .one else .zero
  | .stream k => tr.hashed.getD (k / 8) false &&
    match m with
    | .v u => linEq (linAll c F u) (.atom (tr.bitSelf.getD k 0))
    | _ => false
  | .free e q =>
    match m with
    | .v u => linEq (linAll c F u) (.atom ((cr.free.getD e default).bits.getD q 0))
    | _ => false
  | .forward id =>
    match m with
    | .v u => linEq (linAll c F u) (.atom id)
    | _ => false

/-- The exponent of free bit `q` (byte `q / 8`, bit `q mod 8`) in its limb `2 − q / 64`. -/
def freeExp (q : Nat) : Nat := 8 * (7 - q / 8 % 8) + q % 8

/-- **A free element**: its limbs the node's (a live element), its bits free bits, each limb's packing of its 64
bits plus the limb a sum a zero port holds. -/
def freeOk (fe : FreeElem) (x : Nat) : Bool :=
  let L := limbsOf tr x
  fe.limbs == L && L.size == 3 && !isHashNode (tr.nodes.getD x default) && tr.live.getD x false &&
    decide (x < tr.nodes.size) && fe.bits.size == 192 && fe.sum.size == 3 &&
    (List.range 192).all (fun q ↦ Flow.isBit c F (fe.bits.getD q 0)) &&
    (List.range 3).all (fun li ↦ linEq (linE c F stop (fe.sum.getD li 0))
      ((LinForm.sum (((List.range 192).filter fun q ↦ 2 - q / 64 = li).map fun q ↦
        (LinForm.atom (fe.bits.getD q 0)).scale (mono (freeExp q)))).add (.atom (L.getD li 0)))) &&
    (List.range c.ports.length).any fun J ↦ (c.ports.getD J default).source == .zero && portLimbsOk c F J fe.sum.toList

/-- SHAKE256-320's chain (`Sponge::shake256_lanes`): the instances from the first permutation, one a block. -/
def shakeChain (p n : Nat) : List Nat := (List.range (n / 1088 + 1)).map (p + ·)

/-- **A hashed claim's hash**: SHAKE256-320's chain on its message checked; its 320 bits the last instance's first
five lanes; its five limbs packing its bytes into its port. -/
def hashOk (i : Nat) (cr : ClaimRec) : Bool :=
  let ks := shakeChain cr.perm cr.message.size
  let last := insts.getD (ks.getLast?.getD 0) default
  let J := portOf c (.claimHash i)
  chainOk c F shakeDomain insts ks cr.message 5 &&
    cr.hash.size == 320 &&
    (List.range 320).all (fun j ↦ F.producerOf (cr.hash.getD j 0) != noneV &&
      F.producerOf (cr.hash.getD j 0) == last.outPos (j / 64) (j % 64)) &&
    cr.limbs.size == 5 && (List.range 5).all (fun l ↦ packBytes c F (cr.limbs.getD l 0) cr.hash (8 * l) 8) &&
    (c.ports.getD J default).source == .claimHash i && portLimbsOk c F J cr.limbs.toList

/-- **A hashed claim**: its message as its chunks' bits, its free elements, its hash. -/
def claimOk (graph : Spec.Record.Graph) (i : Nat) (cr : ClaimRec) : Bool :=
  let words := graph.calls.getD cr.call []
  decide (3 ≤ words.length) && decide (words.length - 3 < 256) &&
  match claimChunks tr.map words with
  | none => false
  | some chunks =>
    let (bits, frees) := chunksBits tr chunks 0
    cr.message.size == bits.length && cr.free.length == frees.length &&
      bits.zipIdx.all (fun (b, j) ↦ mbitOk c F tr cr (cr.message.getD j .zero) b) &&
      (cr.free.zip frees).all (fun (fe, x) ↦ freeOk c F tr stop fe x) &&
      chunks.all (fun ch ↦ match ch with
        | .elem x => decide (x < tr.nodes.size) && sourceOk tr x
        | _ => true) &&
      hashOk c F insts i cr

end Checks

end Pi2.Circuit

end
