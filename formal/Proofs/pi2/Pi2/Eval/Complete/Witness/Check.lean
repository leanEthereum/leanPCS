module

public import Pi2.Eval.Sound.Checks
public import Spec.Pi1.Data.Shapes

/-!
# π2's honest witness: the evaluated check

The plan's witness (`Spec.Pi2.Plan.witness` of `Plan.words`) is a function of π1's public input and stream; what makes
it satisfy the compiled circuit is not: the builder's state (`Plan.state`), its row map (`rowMap`), its free ends
(`freeEndValues`), the given words' sources (`Plan.given`), and the compiler's flow and trace (π2b's certificates).
`witnessCheck`, evaluable, asks of them:

* `rowsOk`: the row map one-to-one into the final rows (`invRow` its inverse);
* `wordsOk`: every value made in value order (a given one, or produced by an expression slot whose read cells hold
  earlier values), `κ` empty;
* `slotsOk`: at every final position, the push `σ` sends inside meets the value pulled there (a port's goes
  outside): a forward passes its pull on; an expression slot is the producer of the value pulled where `σ` sends it
  (its formula the layout's, a given bit's the square of its own cell), or a dead slot pushing `0` (its constant zero,
  its read cells pulling nothing) to itself;
* `reachOk`: a position no push reaches pulls nothing;
* `givensOk`: the given words are the trace's free bits and free limbs (the stream's, the public input's, the claims'
  free elements'), each placed where its flow puts it; every stream byte is hashed or owned by a read;
* `portsKindOk`: every port is the statement's, a claim hash's, a zero check's, a free element's sum or a padding of
  zero limbs;
* `oneOk`: some final position pulls a produced value whose formula is the constant one (so `W` is not zero);

besides soundness's checks (`Pi2.Sound.setupCheck`: the compiled circuit computes π1's graph, the layout's shape).

The definitions alone, without the proofs about them, so that `pi2-witness-check` compiles no proof module;
`Pi2.Complete.Witness.Check` joins them to the proofs. `witnessParts` names `witnessCheck`'s parts, which the runner
evaluates by tasks (`witnessCheck_eq_parts`).
-/

@[expose] public section

namespace Pi2.Complete

open LeanVM.Parameters Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit Lay

/-- The final rows' creation rows (`noneV`: none), the inverse of the row map, among `count` final rows. -/
def invRowOf (rows : Array Nat) (count : Nat) : Array Nat :=
  rows.zipIdx.foldl (fun a (fr, r) ↦ a.set! fr r) (Array.replicate count noneV)

/-- The given words' sources by value (`Plan.words`' map). -/
def givenMap (p : Plan) : Std.HashMap Nat Given := p.given.foldl (fun m (v, g) ↦ m.insert v g) {}

/-- **The value a creation position pulls** (`Plan.witness`): the value its slot holds, or the value ending at it. -/
def pullC (s : St) (ends : Std.HashMap Nat Nat) (q : Nat) : Nat :=
  if s.cell.getD q noneV == noneV then ends.getD q noneV else s.cell.getD q noneV

/-- **The value a final position pulls**: its creation position's, none in a row made by no creation row. -/
def pullF (s : St) (ends : Std.HashMap Nat Nat) (invRow : Array Nat) (k : Nat) : Nat :=
  let r := invRow.getD (k / 2 ^ s.logWidth) noneV
  if r == noneV then noneV else pullC s ends (r * 2 ^ s.logWidth + k % 2 ^ s.logWidth)

section Checks

variable (p : Plan) (rows invRow : Array Nat) (ends : Std.HashMap Nat Nat) (given : Std.HashMap Nat Given)

/-- **The row map is one-to-one** into the `2^(logN − logWidth)` final rows, `invRow` its inverse. -/
def rowsOk : Bool :=
  let s := p.state
  let fr := 2 ^ (p.layout.logN - s.logWidth)
  p.layout.logWidth == s.logWidth && decide (s.logWidth ≤ p.layout.logN) && decide (s.rowRegion.size < noneV) &&
    invRow.size == fr &&
    (List.range s.rowRegion.size).all (fun r ↦ decide (rows.getD r 0 < fr) && invRow.getD (rows.getD r 0) noneV == r) &&
    (List.range fr).all fun y ↦ invRow.getD y noneV == noneV ||
      (decide (invRow.getD y noneV < s.rowRegion.size) && rows.getD (invRow.getD y noneV) 0 == y)

/-- **Value `v` is made in value order**: a given bit of an earlier value, another given word, or a value produced
by an expression slot whose read cells hold earlier values. -/
def wordOk (v : Nat) : Bool :=
  let s := p.state
  let w := 2 ^ s.logWidth
  match given.get? v with
  | some (.bit u _) => decide (u < v)
  | some _ => true
  | none =>
    let q := s.producer.getD v noneV
    q != noneV && decide (q < s.rowRegion.size * w) &&
      match s.formulaAt q with
      | .expr P => P.reads.all fun r ↦ decide (r < w) &&
          (let u := s.cell.getD (q / w * w + r) noneV; u != noneV && decide (u < v))
      | _ => false

/-- **Every value is made in value order** (`wordOk`); no `κ`. -/
def wordsOk : Bool :=
  p.state.kappa.isEmpty && p.layout.kappa.isEmpty && (List.range p.state.producer.size).all (wordOk p given)

/-- A given word's kind is a bit (the stream's, the public input's, a free element's). -/
def givenIsBit : Given → Bool
  | .streamBit _ | .publicBit _ | .bit .. => true
  | .limb .. => false

/-- **The producer case**: the expression slot `i` (formula `P`) produces the value `v` (`noneV`: no). -/
def producesOk (i : Nat) (P : Layout.Poly) (v : Nat) : Bool :=
  let s := p.state
  let w := 2 ^ s.logWidth
  let q := s.producer.getD v noneV
  v != noneV && decide (v < s.producer.size) && q != noneV && decide (q < s.rowRegion.size * w) &&
    fposOf s rows q == i && s.formulaAt q == .expr P &&
    match given.get? v with
    | some g => givenIsBit g && P == Flow.sqPoly (i % w) && decide (i % w < 255) &&
        pullF s ends invRow (i / w * w + i % w) == v
    | none => P.reads.all fun r ↦ decide (r < w) && s.cell.getD (q / w * w + r) noneV != noneV

/-- **The dead case**: the expression slot `i` (formula `P`) pushes `0` to itself, its read cells pulling nothing. -/
def deadOk (i : Nat) (P : Layout.Poly) : Bool :=
  let s := p.state
  let w := 2 ^ s.logWidth
  P.constant == 0 && pullF s ends invRow i == noneV &&
    P.reads.all fun r ↦ decide (r < w) && pullF s ends invRow (i / w * w + r) == noneV

/-- **Final position `i`'s push meets the pull where `σ` sends it.** -/
def slotOk (i : Nat) : Bool :=
  let L := p.layout
  let s := p.state
  let t := L.sigma.getD i 0
  if t < 2 ^ L.logN then
    match formulaAt L i with
    | .forward => pullF s ends invRow t == pullF s ends invRow i
    | .port _ => false
    | .expr P => producesOk p rows invRow ends given i P (pullF s ends invRow t) || (t == i && deadOk p invRow ends i P)
  else true

/-- **Every final position's push meets its pull.** -/
def slotsOk : Bool := allFrom (slotOk p rows invRow ends given) 0 (2 ^ p.layout.logN)

/-- **A position no push reaches pulls nothing**: one that pulls a value is `σ` of its `σ`-preimage `sinv`. -/
def reachOk (sinv : Array Nat) : Bool :=
  let L := p.layout
  allFrom (fun k ↦ pullF p.state ends invRow k == noneV ||
    (decide (sinv.getD k noneV < 2 ^ L.logN) && L.sigma.getD (sinv.getD k noneV) 0 == k)) 0 (2 ^ L.logN)

/-- `σ`'s inverse on the positions. -/
def sinvOf (L : Layout.Circuit) : Array Nat :=
  (List.range (2 ^ L.logN)).foldl (fun a i ↦
    let t := L.sigma.getD i 0
    if t < 2 ^ L.logN then a.set! t i else a) (Array.replicate (2 ^ L.logN) noneV)

variable (F : Flow) (tr : Trace)

/-- A given value sits where the flow puts it, and pulls itself there. -/
def placedHere (u : Nat) : Bool :=
  let pl := Pi2.Sound.placeOf F u
  decide (u < p.state.producer.size) && Pi2.Sound.placedOk p.layout F u && pullF p.state ends invRow pl == u

/-- A value is produced where the flow says, by a slot producing it (`producesOk`). -/
def producedHere (u : Nat) : Bool :=
  let i := fposOf p.state rows (p.state.producer.getD u noneV)
  F.producerOf u == i && F.producerOf u != noneV && decide (i < 2 ^ p.layout.logN) &&
    match formulaAt p.layout i with
    | .expr P => producesOk p rows invRow ends given i P u
    | _ => false

/-- **The stream's given words**: each hashed byte's bits the stream's, each other byte owned by a 24-byte read whose
free limbs are the stream's; each placed. -/
def givensStreamOk : Bool :=
  let owner := freeOwner tr
  tr.bitSelf.size == 8 * tr.hashed.size &&
  (List.range tr.hashed.size).all fun i ↦
    if tr.hashed.getD i false then
      (List.range 8).all fun j ↦ let u := tr.bitSelf.getD (8 * i + j) 0
        given.get? u == some (.streamBit (8 * i + j)) && placedHere p invRow ends F u
    else
      let id := owner.getD i noneV
      match tr.nodes.getD id default with
      | .input o 24 =>
        decide (o ≤ i) && decide (i < o + 24) && (limbsOf tr id).size == 3 &&
          (List.range 3).all fun l ↦ let u := (limbsOf tr id).getD l 0
            given.get? u == some (.limb o l) && placedHere p invRow ends F u
      | _ => false

/-- **The public input's given words**: its bits, each placed. -/
def givensPublicOk : Bool :=
  tr.publicSelf.size == 256 &&
  (List.range 256).all fun j ↦ let u := tr.publicSelf.getD j 0
    given.get? u == some (.publicBit j) && placedHere p invRow ends F u

/-- **The claims' free elements' given words**: each bit the bit of its limb, placed; each limb produced or placed. -/
def givensFreeOk : Bool :=
  tr.claims.all fun cr ↦ cr.free.all fun fe ↦
    fe.limbs.size == 3 && fe.bits.size == 192 &&
    (List.range 3).all (fun l ↦ let u := fe.limbs.getD l 0
      placedHere p invRow ends F u || producedHere p rows invRow ends given F u) &&
    (List.range 192).all fun q ↦ let u := fe.bits.getD q 0
      given.get? u == some (.bit (fe.limbs.getD (2 - q / 64) 0) (freeExp q)) && placedHere p invRow ends F u

/-- **The given words are the trace's free bits and limbs**, each placed (`givensStreamOk`, `givensPublicOk`,
`givensFreeOk`). -/
def givensOk : Bool :=
  givensStreamOk p invRow ends given F tr && givensPublicOk p invRow ends given F tr &&
    givensFreeOk p rows invRow ends given F tr

/-- **Every port is named or carries zero limbs**: the statement's, a claim hash's, a zero check's (a live element
node's limbs), a claim's free element's sum, or a padding whose limbs are zero values. -/
def portsKindOk (graph : Spec.Pi1.Graph) : Bool :=
  let L := p.layout
  (List.range L.ports.length).all fun J ↦
    match (L.ports.getD J default).source with
    | .statement => portOf L .statement == J
    | .claimHash i => decide (i < L.hashed.length) && portOf L (.claimHash i) == J
    | .zero =>
      graph.zero.any (fun id ↦ decide (id < graph.nodes.size) &&
        let x := tr.map.getD id 0
        match tr.nodes.getD x default with
        | .const .. => false
        | n => !isHashNode n && tr.live.getD x false && decide (x < tr.nodes.size) &&
          portLimbsOk L F J (limbsOf tr x).toList) ||
      tr.claims.any fun cr ↦ cr.free.any fun fe ↦ portLimbsOk L F J fe.sum.toList
    | .pad => (List.range 3).all fun l ↦ decide (portRow L J + l < 2 ^ L.logN) &&
        F.cellAt (portRow L J + l) != noneV && zeroVal L F (F.cellAt (portRow L J + l))
    | _ => false

/-- A final position pulling a `one`: a produced value (not given) whose formula is the constant `1`, reading no
cell. -/
def oneAt (k : Nat) : Bool :=
  let v := pullF p.state ends invRow k
  v != noneV && decide (v < p.state.producer.size) && (given.get? v).isNone &&
    match p.state.formulaAt (p.state.producer.getD v noneV) with
    | .expr P => P.reads.isEmpty && P.constant == 1
    | _ => false

/-- **Some final position pulls a `one`.** -/
def oneOk : Bool := !allFrom (fun k ↦ !oneAt p invRow ends given k) 0 (2 ^ p.layout.logN)

end Checks

/-- **The plan's checks** at a plan, its flow and trace, and π1's graph. -/
def planCheck (p : Plan) (F : Flow) (tr : Trace) (graph : Spec.Pi1.Graph) : Bool :=
  let s := p.state
  let rows := rowMap s
  let invRow := invRowOf rows (2 ^ (p.layout.logN - s.logWidth))
  let ends := freeEndValues s
  let given := givenMap p
  rowsOk p rows invRow && wordsOk p given && slotsOk p rows invRow ends given &&
    reachOk p invRow ends (sinvOf p.layout) && givensOk p rows invRow ends given F tr && portsKindOk p F tr graph &&
    oneOk p invRow ends given

/-- **The evaluated check of a deployment at π1's setup commitment**: soundness's (`Pi2.Sound.setupCheck`), and the
plan's against the compiler's flow and trace (`planCheck`). -/
def witnessCheck (d : Spec.Recursion.Deployment) (s : LeanPcs.Commitment) : Bool :=
  let graph := Spec.Pi1.record d.pi1Shape s
  let iv := Spec.Pi1.contractIv d.pi1Shape Spec.Pi1.Data.programIv s
  Pi2.Sound.setupCheck d s &&
    planCheck (planAt d.fold d.pi1Shape Spec.Pi1.Data.programIv s) (runFlow d.fold.rows graph iv)
      (runTrace d.fold.rows graph iv) graph

/-- **`witnessCheck`'s parts**, named, as `pi2-witness-check` evaluates them by tasks: soundness's `setupCheck`, then
`planCheck`'s, `givensOk` in its three (`witnessCheck_eq_parts`). -/
def witnessParts (d : Spec.Recursion.Deployment) (s : LeanPcs.Commitment) : List (String × (Unit → Bool)) :=
  let graph := Spec.Pi1.record d.pi1Shape s
  let iv := Spec.Pi1.contractIv d.pi1Shape Spec.Pi1.Data.programIv s
  let p := planAt d.fold d.pi1Shape Spec.Pi1.Data.programIv s
  let F := runFlow d.fold.rows graph iv
  let tr := runTrace d.fold.rows graph iv
  let rows := rowMap p.state
  let invRow := invRowOf rows (2 ^ (p.layout.logN - p.state.logWidth))
  let ends := freeEndValues p.state
  let given := givenMap p
  [("soundness's setupCheck", fun _ ↦ Pi2.Sound.setupCheck d s),
    ("rowsOk", fun _ ↦ rowsOk p rows invRow),
    ("wordsOk", fun _ ↦ wordsOk p given),
    ("slotsOk", fun _ ↦ slotsOk p rows invRow ends given),
    ("reachOk", fun _ ↦ reachOk p invRow ends (sinvOf p.layout)),
    ("givensStreamOk", fun _ ↦ givensStreamOk p invRow ends given F tr),
    ("givensPublicOk", fun _ ↦ givensPublicOk p invRow ends given F tr),
    ("givensFreeOk", fun _ ↦ givensFreeOk p rows invRow ends given F tr),
    ("portsKindOk", fun _ ↦ portsKindOk p F tr graph),
    ("oneOk", fun _ ↦ oneOk p invRow ends given)]

/-- `witnessCheck` is the conjunction of its parts. -/
theorem witnessCheck_eq_parts (d : Spec.Recursion.Deployment) (s : LeanPcs.Commitment) :
    witnessCheck d s = (witnessParts d s).all fun c ↦ c.2 () := by
  simp only [witnessCheck, witnessParts, planCheck, givensOk, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_assoc]

end Pi2.Complete

/-- info: 'Pi2.Complete.witnessCheck_eq_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.witnessCheck_eq_parts

end
