-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.Sumcheck

/-!
# π1-rec4's verifier on `E`, its computations pure

`Spec.Pi1.reduce` is generic over its scalar; on `E` every scalar operation is `pure` (`Pi1.Flock.const_eq`, …), so
what it computes between its reads and draws is a pure function. This file transcribes those functions, step for step
in `Spec.Pi1`'s order (`Spec/Pi1/{Scalar,Domain,Tables,Tower,Flock,Verifier}.lean`, themselves
`crates/leanvm/univariate/src/verifier.rs` and `crates/leanvm/statement/src/*.rs`), with the names of `Spec.Pi1`'s
functions suffixed `E`. A function that reads (`tablePart`) takes the values it reads as a list and returns those it
did not use. `Pure/Eq.lean` proves each equal to `Spec.Pi1`'s on `ChannelM`.

`digitCount` and `digitsAt` name the count of `t`'s digits the verifier takes at a shape and those digits; `layoutOf`,
`batch`'s lookup of a stack's layout.
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 Spec.KeccakVm LeanVM.Parameters

/-! ## Scalars (`Scalar.lean`) -/

/-- `squareN`: `a` squared `k` times. -/
def squareNE (a : E) : Nat → E
  | 0 => a
  | k + 1 => squareNE (a * a) k

/-- `powLoop`. -/
def powLoopE : Nat → E → E → Nat → E
  | 0, _, out, _ => out
  | fuel + 1, base, out, n =>
    if n = 0 then out
    else powLoopE fuel (base * base) (if n % 2 = 1 then out * base else out) (n / 2)

/-- `pow`. -/
def powE (a : E) (n : Nat) : E := powLoopE (n + 1) a 1 n

/-- `squares(first, count)`. -/
def squaresE (first : E) : Nat → List E
  | 0 => []
  | count + 1 =>
    ((List.range count).foldl (fun (acc : Array E × E) _ ↦ (acc.1.push (acc.2 * acc.2), acc.2 * acc.2))
      (#[first], first)).1.toList

/-! ## The domain (`Domain.lean`) -/

/-- `successors(Some(first), next).take(count)`. -/
def successorsTakeE (first : E) (next : E → E) (count : Nat) : List E :=
  if count = 0 then []
  else ((List.range count).foldl (fun (acc : Array E × E) _ ↦ (acc.1.push acc.2, next acc.2))
    ((#[] : Array E), first)).1.toList

/-- `digits(t, count)`. -/
def digitsE (t : E) (count : Nat) : List E := successorsTakeE t (fun w ↦ w * w + w) count

/-- **The count of `t`'s digits** the verifier takes at a shape (`reduce`'s `max h (r_W + 4) + 2`). -/
def digitCount (shape : Shape) : Nat := max shape.heap.h (shape.constraintVars + 4) + 2

/-- **The digits of `t`** the verifier takes at a shape (`digitCount shape` of them). -/
def digitsAt (shape : Shape) (t : E) : List E := digitsE t (max shape.heap.h (shape.constraintVars + 4) + 2)

/-- `coordinates_at(t, functionals)`. -/
def coordinatesAtE (t : E) (functionals : Array (Array K)) : List E :=
  let frobenius := successorsTakeE t (fun x ↦ x * x) functionals.size
  functionals.toList.map fun row ↦
    UniStatement.esum (((row.toList.zip frobenius).filter fun (a, _) ↦ a ≠ 0).map fun (a, x) ↦ ofK a * x)

/-- `coordinates_at` gives one coordinate a functional. -/
theorem length_coordinatesAtE (t : E) (fs : Array (Array K)) : (coordinatesAtE t fs).length = fs.size := by
  simp [coordinatesAtE]

/-- `active_vanishing_from_bits(w, bits, r)`. -/
def activeVanishingFromBitsE (w bits : List E) (r : Nat) : E :=
  (List.range r).foldl (fun product b ↦ product * (1 + bits[b]! * (w[b]! + (cosetOffset r b + 1))))
    (1 + bits[r]! * (w[r]! + 1))

/-- `vanishing_ratio(w, r, m)`. -/
def vanishingRatioE (w : List E) (r m : Nat) : E :=
  (List.range' r (m - r)).foldl (fun acc j ↦ acc * (w[j]! + 1)) 1

/-! ## Relations and their combination (`Tables.lean`) -/

/-- `samePoint` on `E`. -/
def samePointE (p q : List E) : Bool := p.length == q.length && (p.zip q).all fun (x, y) ↦ x == y

/-- `mergeTerm`. -/
def mergeTermE (terms : Array (Column × Nat × Nat × E)) (column : Column) (p twist : Nat) (coefficient : E) :
    Array (Column × Nat × Nat × E) :=
  match terms.findIdx? fun (c, q, k, _) ↦ c == column && q == p && k == twist with
  | some i =>
    let (c, q, k, existing) := terms[i]!
    terms.set! i (c, q, k, existing + coefficient)
  | none => terms.push (column, p, twist, coefficient)

/-- `Relations::combine(commitment, ρ)`. -/
def combineE (relations : List (Relation E)) (commitment : Commitment) (rho : E) : Option (Combined E) :=
  let mine := relations.filter (·.commitment == commitment)
  if mine.isEmpty then none
  else
    let (points, terms, value, _) := mine.foldl (fun (acc : Array (List E) × Array (Column × Nat × Nat × E) × E × E)
        relation ↦
      let (points, terms, value, scale) := acc
      let value := value + scale * relation.value
      let (points, terms) := relation.terms.foldl (fun (pt : Array (List E) × Array (Column × Nat × Nat × E)) t ↦
        let (points, p) := match pt.1.findIdx? (samePointE · t.point) with
          | some p => (pt.1, p)
          | none => (pt.1.push t.point, pt.1.size)
        (points, mergeTermE pt.2 t.column p t.twist (scale * t.coefficient))) (points, terms)
      (points, terms, value, scale * rho))
      ((#[] : Array (List E)), (#[] : Array (Column × Nat × Nat × E)), (0 : E), (1 : E))
    let n := points.size
    let isPrefix := fun (q p : Nat) ↦
      let (pq, pp) := (points[q]!, points[p]!)
      pq.length ≥ pp.length && samePointE (pq.take pp.length) pp
    let longest : Array Nat := (Array.range n).map fun p ↦
      let candidates := (List.range n).filter fun q ↦ isPrefix q p
      let top := candidates.foldl (fun m q ↦ max m points[q]!.length) 0
      (candidates.find? fun q ↦ points[q]!.length == top).getD p
    let kept := (List.range n).filter fun p ↦ longest[p]! == p
    let renumber := fun p ↦ kept.idxOf longest[p]!
    let merged := terms.foldl (fun merged (column, p, twist, coefficient) ↦
      mergeTermE merged column (renumber p) twist coefficient) #[]
    some ⟨kept.map (points[·]!), merged.toList, value, mine.length⟩

/-! ## The batch's eq products (`Tables.lean`) -/

/-- `EqCache::new(r)`. -/
def cacheNewE (r : List E) : EqCache E := ⟨r, r.map fun x ↦ 1 + x, [], [], []⟩

/-- `twisted_point`. -/
def twistedPointE (c : EqCache E) (id : Nat) (point : List E) : Nat → List E × EqCache E
  | 0 => (point, c)
  | twist + 1 =>
    match c.twisted.lookup (id, twist + 1) with
    | some v => (v, c)
    | none =>
      let (previous, c) := twistedPointE c id point twist
      let v := previous.map fun x ↦ x * x
      (v, { c with twisted := c.twisted ++ [((id, twist + 1), v)] })

/-- `row(id, point, len, twist)`. -/
def cacheRowE (c : EqCache E) (id : Nat) (point : List E) (len twist : Nat) : E × EqCache E :=
  match c.rows.lookup (id, len, twist) with
  | some v => (v, c)
  | none =>
    let (coordinates, c) := twistedPointE c id point twist
    let product := (List.range len).foldl (fun product k ↦ product * (c.onePlusR[k]! + coordinates[k]!)) 1
    (product, { c with rows := c.rows ++ [((id, len, twist), product)] })

/-- `row_from(id, point, from)`. -/
def cacheRowFromE (c : EqCache E) (id : Nat) (point : List E) («from» : Nat) : E × EqCache E :=
  let key := (id, 2 ^ 64 - 1 - «from», 0)
  match c.rows.lookup key with
  | some v => (v, c)
  | none =>
    let product := (point.zip (c.onePlusR.drop «from»)).foldl (fun acc (p, a) ↦ acc * (a + p)) 1
    (product, { c with rows := c.rows ++ [(key, product)] })

/-- `selector(from, offset)`. -/
def selectorE (c : EqCache E) («from» offset : Nat) : Nat → E × EqCache E
  | 0 => (1, c)
  | fuel + 1 =>
    if «from» ≥ c.r.length then (1, c)
    else
      match c.selectors.lookup («from», offset >>> «from») with
      | some v => (v, c)
      | none =>
        let (rest, c) := selectorE c («from» + 1) offset fuel
        let r := c.r[«from»]!
        let factor := if offset.testBit «from» then r else 1 + r
        let v := factor * rest
        (v, { c with selectors := c.selectors ++ [((«from», offset >>> «from»), v)] })

/-- `limb_basis()`. -/
def limbBasisE : List E := [eNew 1 0 0, eNew 0 1 0, eNew 0 0 1]

/-! ## The ring switch's target (`Tower.lean`) -/

/-- The pairs of one level of `target`. -/
def targetPairsE (t f : E) (j : Nat) : List E → List E
  | a :: b :: rest =>
    ((a + t * b) + f * (squareNE a (2 ^ j) + t * squareNE b (2 ^ j))) :: targetPairsE t f j rest
  | _ => []

/-- One level of `target`. -/
def targetLevelE (nodes : List E) (j : Nat) (f : E) : List E := targetPairsE (Tower.theta.getD j 0) f j nodes

/-- `target(slices, map)`. -/
def targetE (slices map : List E) : E :=
  let (xors, sums) := Tower.xorNetwork
  let vars := xors.foldl (fun (vars : Array E) (a, b) ↦ vars.push (vars[a]! + vars[b]!)) slices.toArray
  let nodes := sums.toList.map fun sum ↦ sum.foldl (fun acc v ↦ acc + vars[v]!) 0
  let nodes := (map.zip (List.range map.length)).foldl (fun nodes (f, j) ↦ targetLevelE nodes j f) nodes
  match nodes with
  | root :: _ => root
  | [] => 0

/-! ## The verifier's parts (`Verifier.lean`) -/

/-- `linearise`'s `add`. -/
def addTermE (terms : Array (Nat × E)) (column : Nat) (coefficient : E) : Array (Nat × E) :=
  match terms.findIdx? (·.1 == column) with
  | some i => terms.set! i (column, terms[i]!.2 + coefficient)
  | none => terms.push (column, coefficient)

/-- `linearise`'s step on one monomial of a form of weight `weight`. -/
def lineariseStepE (sent : Array (Option E)) (weight : E) (acc : E × Array (Nat × E)) (mc : List Nat × E) :
    E × Array (Nat × E) :=
  let (known, terms) := acc
  if mc.2 = 0 then (known, terms)
  else
    let c := weight * mc.2
    match mc.1 with
    | [] => (known + c, terms)
    | [i] => match sent[i]?.join with
      | some value => (known + c * value, terms)
      | none => (known, addTermE terms i c)
    | [i, j] => match sent[i]?.join, sent[j]?.join with
      | some a, some b => (known + c * a * b, terms)
      | some a, none => (known, addTermE terms j (c * a))
      | none, some b => (known, addTermE terms i (c * b))
      | none, none => (known, terms)
    | _ => (known, terms)

/-- `linearise(tuple, weights, sent)`. -/
def lineariseE (tuple : List Form) (weights : List E) (sent : Array (Option E)) : E × List (Nat × E) :=
  let acc := (tuple.zip weights).foldl (fun acc fw ↦ fw.1.terms.foldl (lineariseStepE sent fw.2) acc)
    ((0 : E), (#[] : Array (Nat × E)))
  (acc.1, acc.2.toList)

/-- `linearise`'s `add` on the columns alone. -/
def addColE (cols : Array Nat) (column : Nat) : Array Nat :=
  match cols.findIdx? (· == column) with
  | some _ => cols
  | none => cols.push column

/-- One monomial's step of `linearise` on the columns alone (`sent` the sent columns). -/
def lineariseColStepE (sent : Array Bool) (cols : Array Nat) (mc : List Nat × E) : Array Nat :=
  if mc.2 = 0 then cols
  else
    match mc.1 with
    | [i] => if sent.getD i false then cols else addColE cols i
    | [i, j] => match sent.getD i false, sent.getD j false with
      | true, false => addColE cols j
      | false, true => addColE cols i
      | _, _ => cols
    | _ => cols

/-- **The columns `linearise(tuple, weights, sent)` leaves**, from the weights' number and the sent columns. -/
def lineariseColsE (tuple : List Form) (nw : Nat) (sent : Array Bool) : Array Nat :=
  (tuple.take nw).foldl (fun cols form ↦ form.terms.foldl (lineariseColStepE sent) cols) #[]

/-- **A fold that reads**: each item `a` takes the next `k a` values. -/
def foldReads {σ α : Type} (step : σ → α → List E → σ) (k : α → Nat) : List α → σ → List E → σ
  | [], s, _ => s
  | a :: l, s, vs => foldReads step k l (step s a (vs.take (k a))) (vs.drop (k a))

/-- A table's sent columns. -/
def sentPatternE (t : KeccakVm.Table) : Array Bool :=
  (sentColumns t).foldl (fun s c ↦ s.set! c true) (Array.replicate t.width false)

/-- The fingerprints a flush reads: its pull's where `linearise` leaves terms, its push's where the difference's
does (the bus's 16 weights). -/
def flushReadsE (pattern : Array Bool) (pp : List Form × List Form) : Nat :=
  (if (lineariseColsE pp.1 16 pattern).isEmpty then 0 else 1) +
    if (lineariseColsE (flushDifference pp.2 pp.1) 16 pattern).isEmpty then 0 else 1

/-- **The values a table part reads**: its sent values and its flushes' fingerprints. -/
def tableReadsE (t : KeccakVm.Table) : Nat :=
  (sentColumns t).length + ((t.flushes.pull.zip t.flushes.push).map (flushReadsE (sentPatternE t))).sum

/-- A table's sent values (each bound by a relation at the point). -/
def tableSentE (t : KeccakVm.Table) (pt : List E) (vals : List E) : Array (Option E) × Array (Relation E) :=
  ((sentColumns t).zip vals).foldl (fun (acc : Array (Option E) × Array (Relation E)) cv ↦
    (acc.1.set! cv.1 (some cv.2), acc.2.push ⟨[term (.table t.opcode cv.1) pt 1], cv.2⟩))
    (Array.replicate t.width (none : Option E), (#[] : Array (Relation E)))

/-- **A flush's step** on the fingerprints it reads (`vs`): its pull and push fingerprints, read where the sent values
do not give them, the products updated. -/
def flushStepE (t : KeccakVm.Table) (pt weights : List E) (beta : E) (sent : Array (Option E))
    (acc : E × E × Array (Relation E)) (pp : List Form × List Form) (vs : List E) : E × E × Array (Relation E) :=
  let (pull, push, rels) := acc
  let (pulled, pushed) := pp
  let boundTerms := fun (terms : List (Nat × E)) ↦ terms.map fun (c, k) ↦ term (.table t.opcode c) pt k
  let (known, terms) := lineariseE pulled weights sent
  let (dPull, rels, i) := if terms.isEmpty then (beta + known, rels, 0)
    else (vs.getD 0 0, rels.push ⟨boundTerms terms, vs.getD 0 0 + beta + known⟩, 1)
  let (knownDifference, differenceTerms) := lineariseE (flushDifference pushed pulled) weights sent
  let (dPush, rels) := if differenceTerms.isEmpty then (dPull + knownDifference, rels)
    else
      let (known, terms) := lineariseE pushed weights sent
      (vs.getD i 0, rels.push ⟨boundTerms terms, vs.getD i 0 + beta + known⟩)
  (pull * dPull, push * dPush, rels)

/-- **`table_part`** on the values it reads: the table's part, its relations, the values left. -/
def tablePartE (t : KeccakVm.Table) (logHeight : Nat) (weights : List E) (beta : E) (point : List E)
    (vals : List E) : (TablePart E × List (Relation E)) × List E :=
  let pt := point.take logHeight
  let n := (sentColumns t).length
  let (sent, rels) := tableSentE t pt (vals.take n)
  let (pull, push, rels) := foldReads (flushStepE t pt weights beta sent) (flushReadsE (sentPatternE t))
    (t.flushes.pull.zip t.flushes.push) ((1 : E), (1 : E), rels) (vals.drop n)
  ((⟨pull, push, sent⟩, rels.toList), vals.drop (tableReadsE t))

/-- `quotient_terms(column, sizes, w, scale)`. -/
def quotientTermsE (column : Nat → Column) (sizes : List Nat) (w : List E) (scale : E) : List (Term E) :=
  (sizes.zipIdx.foldl (fun (acc : Array (Term E) × E) (e, chunk) ↦
    (acc.1.push (term (column chunk) (w.take e) acc.2), acc.2 * w[e]!)) ((#[] : Array (Term E)), scale)).1.toList

/-- The column a part of `weight_at` sums (`weightPart`). -/
def weightPartE (layout : StackLayout) (basis : List E) (parts : List (Column × Nat × E)) (cache : EqCache E)
    (column : Column) : (Nat × E) × List (Column × Nat × E) × EqCache E :=
  match parts.find? (·.1 == column) with
  | some (_, vars, sum) => ((vars, sum), parts, cache)
  | none =>
    let limbs := layout.limbs column
    let vars := (limbs.head?.map (·.2.1)).getD 0
    let (sum, cache) := limbs.foldl (fun (acc : E × EqCache E) (limb, _, offset) ↦
      let (sum, cache) := acc
      let (selector, cache) := selectorE cache vars offset 64
      let v := if limb = 0 then selector else basis[limb]! * selector
      (sum + v, cache)) ((0 : E), cache)
    ((vars, sum), parts ++ [(column, vars, sum)], cache)

/-- `weight_at`'s accumulator over the claim's terms: the rows' sums, the slots' sums, each slot point's bits, the
columns summed so far, the cache. -/
abbrev WeightAcc : Type :=
  Array ((Nat × Nat × Nat) × E) × Array (Nat × E) × List (Nat × Nat) × List (Column × Nat × E) × EqCache E

/-- `weight_at`'s step on a term. -/
def weightTermStepE (claim : Combined E) (layout : StackLayout) (r : List E) (qflockVars : Nat) (acc : WeightAcc)
    (t : Column × Nat × Nat × E) : WeightAcc :=
  let (rows, slots, slotBitsOf, parts, cache) := acc
  let (column, p, twist, coefficient) := t
  match column with
  | .qflockSlot j =>
    let slotBits := qflockVars - (claim.points.getD p []).length
    let bits := (List.range slotBits).foldl (fun acc b ↦
      acc * (if j.testBit b then r[b]! else cache.onePlusR[b]!)) 1
    let c := coefficient * bits
    let slotBitsOf := if slotBitsOf.any (·.1 == p) then slotBitsOf else slotBitsOf ++ [(p, slotBits)]
    let slots := match slots.findIdx? (·.1 == p) with
      | some i => slots.set! i (p, slots[i]!.2 + c)
      | none => slots.push (p, c)
    (rows, slots, slotBitsOf, parts, cache)
  | _ =>
    let ((vars, sum), parts, cache) := weightPartE layout limbBasisE parts cache column
    let c := coefficient * sum
    let rows := match rows.findIdx? (·.1 == (p, vars, twist)) with
      | some i => rows.set! i ((p, vars, twist), rows[i]!.2 + c)
      | none => rows.push ((p, vars, twist), c)
    (rows, slots, slotBitsOf, parts, cache)

/-- `weight_at`'s step on a row sum. -/
def weightRowStepE (claim : Combined E) (baseId : Nat) (ringMap : List E) (acc : E × EqCache E)
    (x : (Nat × Nat × Nat) × E) : E × EqCache E :=
  let (total, cache) := acc
  let ((p, len, twist), sum) := x
  let point := claim.points.getD p []
  let (row, cache) := if twist = ringTwist then
      (Tower.ringWeightE (point.take len) (cache.onePlusR.take len) ringMap, cache)
    else cacheRowE cache (baseId + p) point len twist
  (total + row * sum, cache)

/-- `weight_at`'s step on a slot sum. -/
def weightSlotStepE (claim : Combined E) (layout : StackLayout) (baseId : Nat) (slotBitsOf : List (Nat × Nat))
    (acc : E × List (Column × Nat × E) × EqCache E) (x : Nat × E) : E × List (Column × Nat × E) × EqCache E :=
  let (total, parts, cache) := acc
  let (p, sum) := x
  let point := claim.points.getD p []
  let ((_, qflock), parts, cache) := weightPartE layout limbBasisE parts cache .qflock
  let slotBits := ((slotBitsOf.find? (·.1 == p)).map (·.2)).getD 0
  let (inst, cache) := cacheRowFromE cache (baseId + 1000 + p) point slotBits
  (total + sum * inst * qflock, parts, cache)

/-- **`weight_at(claim, layout, r, base_id, ring_map)`**. -/
def weightAtE (claim : Combined E) (layout : StackLayout) (r : List E) (baseId : Nat) (ringMap : List E) : E :=
  let acc := claim.terms.foldl (weightTermStepE claim layout r ((layout.limbs .qflock).head?.map (·.2.1) |>.getD 0))
    ((#[] : Array ((Nat × Nat × Nat) × E)), (#[] : Array (Nat × E)), ([] : List (Nat × Nat)),
      ([] : List (Column × Nat × E)), cacheNewE r)
  let rowsDone := acc.1.foldl (weightRowStepE claim baseId ringMap) ((0 : E), acc.2.2.2.2)
  (acc.2.1.foldl (weightSlotStepE claim layout baseId acc.2.2.1) (rowsDone.1, acc.2.2.2.1, rowsDone.2)).1

/-- `pair_point(z)`. -/
def pairPointE (z : E) : E × E := (z + cantorBeta1 * (z * z + z), z * z + z)

/-- `pair_round_poly(degree, claim)` on its `4 degree` coefficients read. -/
def pairRoundPolyE (degree : Nat) (claim : E) (vals : List E) : List E :=
  let low := vals.take 3
  let high := (vals.drop 3).take (4 * degree - 3)
  let c3 := (high.zip (List.range high.length)).foldl (fun c3 (c, k) ↦ if (k + 4) % 3 = 0 then c3 + c else c3) claim
  low ++ [c3] ++ high

/-- **`sumcheck_pairs_drawn(claim, degree, vars, narrow)`** on its rounds (coefficients read, challenge drawn): the
point, the challenges, the last claim. -/
def sumcheckPairsE (claim : E) (degree vars : Nat) (rounds : List (List E × E)) : List E × List E × E :=
  let (point, challenges, claim) := ((rounds.take (vars / 2)).foldl
    (fun (acc : Array E × Array E × E) (vals, z) ↦
      let (point, challenges, claim) := acc
      let message := pairRoundPolyE degree claim vals
      let (y0, y1) := pairPointE z
      ((point.push y0).push y1, challenges.push z, polyEvalE message z))
    ((#[] : Array E), (#[] : Array E), claim))
  if vars % 2 = 1 then
    let (last, claim) := sumcheckFold [none] (rounds.drop (vars / 2)) claim
    ((point ++ last.toArray).toList, (challenges ++ last.toArray).toList, claim)
  else (point.toList, challenges.toList, claim)

/-- **`batch`** after its sumcheck: its target (the claims combined by `λ`), and from the sumcheck's point and last
claim and the stacks' values, the openings and the value it requires zero. -/
def batchTargetE (combined : List (Commitment × Combined E)) (lambda : E) : E :=
  (combined.foldl (fun (acc : E × E) (_, claim) ↦ (acc.1 + acc.2 * claim.value, acc.2 * lambda)) (0, 1)).1

/-- The batch's largest stack. -/
def batchVarsOf (layouts : List (Commitment × StackLayout)) : Nat := layouts.foldl (fun m (_, l) ↦ max m l.vars) 0

/-- A stack's layout by its commitment (`batch`'s lookup, `batchProve`'s `layoutOf`). -/
def layoutOf (layouts : List (Commitment × StackLayout)) (c : Commitment) : StackLayout :=
  ((layouts.find? (·.1 == c)).map (·.2)).getD default

/-- `batch`'s step on a stack's claim and value: its weight at the point, extended to the batch's variables. -/
def batchStepE (layouts : List (Commitment × StackLayout)) (ringMap : List E) (lambda : E) (r : List E)
    (acc : E × E × Array (Commitment × List E × E)) (x : ((Commitment × Combined E) × E) × Nat) :
    E × E × Array (Commitment × List E × E) :=
  let (sum, scale, openings) := acc
  let (((commitment, claim), value), k) := x
  let layout := ((layouts.find? (·.1 == commitment)).map (·.2)).getD default
  let weight := weightAtE claim layout r (10000 * k) ringMap
  let extension := (List.range' layout.vars (batchVarsOf layouts - layout.vars)).foldl
    (fun (acc : E) j ↦ acc * (1 + r[j]!)) 1
  (sum + scale * weight * extension * value, scale * lambda, openings.push (commitment, r.take layout.vars, value))

/-- **`batch`'s end** on the sumcheck's point `r`, its last claim `last` and the stacks' values: the openings, the
value required zero. -/
def batchEndE (combined : List (Commitment × Combined E)) (layouts : List (Commitment × StackLayout))
    (ringMap : List E) (lambda : E) (r : List E) (last : E) (values : List E) :
    List (Commitment × List E × E) × E :=
  let acc := (combined.zip values).zipIdx.foldl (batchStepE layouts ringMap lambda r)
    ((0 : E), (1 : E), (#[] : Array (Commitment × List E × E)))
  (acc.2.2.toList, acc.1 + last)

/-- The constraint relation's accumulator: what the sent values give, the terms, the next power of `γ`. -/
abbrev ConstraintAcc : Type := E × Array (Term E) × E

/-- The constraint relation's step on one of `SHA3`'s columns: a lane is tied to its `q_flock` slot. -/
def constraintSlotStepE (table : KeccakVm.Table) (r : Nat) (w y : List E) (lift gamma : E) (acc : ConstraintAcc)
    (nc : String × Nat) : ConstraintAcc :=
  let (known, terms, power) := acc
  let (name, column) := nc
  match keccakSlot name with
  | none => (known, terms, power)
  | some slot =>
    let g := power * lift
    let terms := (terms.push (term (.table table.opcode column) (w.take r) g)).push (term (.qflockSlot slot) y g)
    let offset := keccakSlotOffset name
    let known := if offset ≠ 0 then known + g * eK offset else known
    (known, terms, power * gamma)

/-- The constraint relation's step on a table: `JUMP`'s two constraints, the counters nonzero, `SHA3`'s lanes. -/
def constraintTableStepE (shape : Shape) (gamma t : E) (w : List E) (acc : ConstraintAcc)
    (tp : KeccakVm.Table × TablePart E) : ConstraintAcc :=
  let (known, terms, power) := acc
  let (table, part) := tp
  let r := shape.heights.getD table.opcode 0
  let lift := vanishingRatioE w r shape.constraintVars
  let sentOf := fun name ↦ (part.sent.getD (colIndex table.columns name) none).getD default
  let (known, terms, power) := if table.opcode = opJump then
      let (cond, flag) := (sentOf "v_cond", sentOf "b")
      let g1 := power * lift
      let known := known + g1 * flag
      let terms := terms.push (term (.table table.opcode (colIndex table.columns "w")) (w.take r) (g1 * cond))
      let power := power * gamma
      let g2 := power * lift
      let known := known + g2 * cond * (flag + 1)
      (known, terms, power * gamma)
    else (known, terms, power)
  let counters := table.countColumns.foldl (fun acc c ↦ acc * (part.sent.getD c none).getD default) 1
  let g := power * lift
  let terms := terms.push (term (.inverse table.opcode) (w.take r) (g * counters))
  let known := known + g
  let power := power * gamma
  if table.opcode = opSha3 then
    table.columns.zipIdx.foldl
      (constraintSlotStepE table r w (coordinatesAtE t (coordinateFunctionals r)) lift gamma) (known, terms, power)
  else (known, terms, power)

/-- The constraint relation's step on a public line. -/
def constraintLineStepE (lm : Nat) (w : List E) (lift gamma t : E) (acc : ConstraintAcc) (line : (E × E) × Nat) :
    ConstraintAcc :=
  let (known, terms, power) := acc
  let ((low, high), k) := line
  let g := power * lift
  (known + g * (low + t * (low + high)), terms.push (term (.memory k) (w.take lm) g), power * gamma)

/-- **The constraint quotient's identity** (`constraintRelation`). -/
def constraintRelationE (shape : Shape) (parts : List (TablePart E)) (publicWords : List E) (gamma t : E)
    (w : List E) (constraintValue : E) : Relation E :=
  let acc := (tables.zip parts).foldl (constraintTableStepE shape gamma t w) ((0 : E), (#[] : Array (Term E)), (1 : E))
  let lines := [(publicWords[0]!, publicWords[2]!), (publicWords[1]!, publicWords[3]!), ((0 : E), (0 : E))]
  let acc := lines.zipIdx.foldl
    (constraintLineStepE shape.logMemory w (vanishingRatioE w 1 shape.constraintVars) gamma t) acc
  ⟨acc.2.1.toList, constraintValue * w[shape.constraintVars]! + acc.1⟩

end Pi1.Sound.Code

end
