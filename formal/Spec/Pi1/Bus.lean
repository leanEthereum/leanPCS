-- Transcribed from `crates/leanvm/rec_1/src/bus.rs`.
module

public import Spec.Pi1.Domain
public import Spec.Pi1.Layout

/-!
# π1's bus

`crates/leanvm/rec_1/src/bus.rs`, the identities at `t` as the bus. The bus is pairs `(X_s, Y_s)` of affine forms of
reads with `Σ_s X_s Y_s = 0`, on the scalar `S` of `Spec.Scalar.Channel S M`.

A read is the multilinear extension of one column of `K` at a point. Its weight on the column is `eq` at the point or
1 on each word. Reads share their points. The identities are `I_0` (gate, masks and lanes with `Q_W`), one `I_X` for
each copy block, `I_T` of the shuffle and `I_glob` of the copy argument, batched by `η`.

A `BTreeMap` of the Rust is a list of entries here. A map that the Rust iterates is kept in the order of its keys
(`insertOrdered`), because the order of its operations is part of the recorded graph. A map that the Rust only reads
by key keeps its entries in the order of insertion. The builder's `&mut self` is an argument and a result.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters Spec.Scalar.Channel
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Chain (eNew)
open Spec.Scalar (Channel zero one square powers sumMap eqKernel)

/-! ## Maps in the order of their keys -/

/-- The value at `key` of a map in the order of its keys (`BTreeMap::get`). -/
def lookupOrdered {κ α : Type} [Ord κ] (map : List (κ × α)) (key : κ) : Option α :=
  (map.find? fun entry ↦ compare entry.1 key == .eq).map (·.2)

/-- `map` with `entry` at the place of its key, in place of an entry with the same key (`BTreeMap::insert`). -/
def insertOrdered {κ α : Type} [Ord κ] (entry : κ × α) : List (κ × α) → List (κ × α)
  | [] => [entry]
  | head :: tail =>
    match compare entry.1 head.1 with
    | .lt => entry :: head :: tail
    | .eq => entry :: tail
    | .gt => head :: insertOrdered entry tail

/-! ## Reads, points and forms -/

/-- Where a read takes its column (`At`). -/
inductive At where
  /-- At `t`, `w_(<v)(t)`. -/
  | t
  /-- A column of values at `t`, `y(t)`. -/
  | y
  /-- The pulls of a block, `w_(<v)(α + ω_o)`. -/
  | pulls (o : Nat)
  /-- The second half of the records at `t`, `(w_(<m)(t + β_m), 1)`. -/
  | upper
  /-- The first half of the records at the pulls of the shuffle, `(w_(<m)(α + ω_(o_sh)), 0)`. -/
  | lower
  /-- The sum of the words. -/
  | sum
  deriving DecidableEq, Repr, Inhabited

/-- The weight of a read on a column, low variable first (`Point`). -/
inductive Point (S : Type) where
  /-- `eq` at the coordinates. -/
  | eq (coordinates : List S)
  /-- 1 on each word. -/
  | sum

/-- A read is a column at a point, by the index of the point (`Read`). -/
structure Read where
  column : Column
  point : Nat
  deriving Inhabited

/-- A constant plus a combination of reads, by their index (`Aff`). The terms are in the order of the index. -/
structure Aff (S : Type) where
  constant : S
  terms : List (Nat × S)
  deriving Inhabited

/-- The draws that the identities take (`Draws`). -/
structure Draws (S : Type) where
  alpha : S
  zeta : S
  gamma : S
  t : S
  eta : S

/-- The points, the reads and the pairs, at most 128 (`Bus`). -/
structure Bus (S : Type) where
  points : Array (Point S)
  reads : Array Read
  pairs : Array (Aff S × Aff S)

/-- The rounds of the bus that share the folds, on the low bits of the pair index (`BUS_ROUNDS`). The last bit stays. -/
def busRounds : Nat := Keccak.folds.length

/-- The power of `γ` of the second limb of masked operand `operand`, the next power for its third limb
(`mask_power`). -/
abbrev maskPower (operand : Nat) : Nat := 1 + 2 * operand

/-- The power of `γ` of lane `lane` (`lane_power`). -/
abbrev lanePower (lane : Nat) : Nat := 9 + lane

/-- `Y_POWERS`, the powers `1, y, y^2` of the generator `y` of `E` over `K`. -/
def yPowers : List E := [eNew 1 0 0, eNew 0 1 0, eNew 0 0 1]

/-- The state of `bus` (`Builder`). -/
structure Builder (S : Type) where
  layout : Layout
  draws : Draws S
  w : List S
  index : List ((Column × At) × Nat)
  points : List ((At × Nat) × Nat)
  list : Array (Point S)
  /-- The digits that `Builder.pulls` gives for each offset (the field `pulls`). -/
  pulled : List (Nat × List S)
  reads : Array Read

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

/-- `*map.entry(key).or_insert_with(S::zero) += value` on a map in the order of its keys. `S::zero()` for a new key
comes first, then the value, then the sum. -/
def entryAdd {κ : Type} [Ord κ] (map : List (κ × S)) (key : κ) (value : M S) : M (List (κ × S)) := do
  let old ← match lookupOrdered map key with
    | some old => pure old
    | none => zero
  pure (insertOrdered (key, ← add old (← value)) map)

/-- The multilinear extension of the weight at `r` (`Point::at`). -/
def Point.at (point : Point S) (r : List S) : M S :=
  match point with
  | .eq p => do (p.zip r).foldlM (fun product (p, x) ↦ do mul product (← add (← add (← one) p) x)) (← one)
  | .sum => one

/-- The table of the weight on the variables `from_ .. to`, as a tensor factor (`Point::table`). -/
def Point.table (point : Point S) (from_ to : Nat) : M (List S) :=
  match point with
  | .eq p => do pure (← eqKernel ((p.drop from_).take (to - from_))).toList
  | .sum => do pure (List.replicate (2 ^ (to - from_)) (← one))

/-- `Aff::constant`. -/
def Aff.ofConstant (constant : S) : Aff S := ⟨constant, []⟩

/-- `form + k · other` (`Aff::add`). The constant comes first, then each read of `other` in the order of the index. -/
def Aff.add (form other : Aff S) (k : S) : M (Aff S) := do
  let constant ← Channel.add form.constant (← mul k other.constant)
  let terms ← other.terms.foldlM (fun terms (read, x) ↦ entryAdd terms read (mul k x)) form.terms
  pure ⟨constant, terms⟩

/-- `k · form` (`Aff::scaled`). -/
def Aff.scaled (form : Aff S) (k : S) : M (Aff S) := do (Aff.ofConstant (← zero)).add form k

/-- The form at the values of the reads (`Aff::at`). -/
def Aff.at (form : Aff S) (values : List S) : M S := do
  Channel.add form.constant (← sumMap form.terms fun (read, k) ↦ mul k values[read]!)

/-- `w_0 … w_v` at `α + ω_o`, computed once for each `o` (`Builder::pulls`). -/
def Builder.pulls (b : Builder S) (o v : Nat) : M (List S × Builder S) := do
  if let some pulled := b.pulled.lookup o then return (pulled, b)
  let alpha := b.draws.alpha
  let pulled ← digits (← add alpha (← const (ofK (tag o)))) (v + 1)
  pure (pulled, { b with pulled := b.pulled ++ [(o, pulled)] })

/-- The index of the point of `at_` for a column of `v` variables, made once (`Builder::point`). -/
def Builder.point (b : Builder S) (at_ : At) (v : Nat) : M (Nat × Builder S) := do
  if let some point := b.points.lookup (at_, v) then return (point, b)
  let m := b.layout.records.vars
  let (point, b) ← match at_ with
    | .t => pure (Point.eq (b.w.take v), b)
    | .y => do pure (Point.eq (← coordinates b.draws.t v), b)
    | .pulls o => do
      let (pulled, b) ← b.pulls o v
      pure (Point.eq (pulled.take v), b)
    | .upper => do pure (Point.eq ((← digits (← add b.draws.t (← const (ofK (tag (2 ^ m))))) m) ++ [← one]), b)
    | .lower => do
      let (pulled, b) ← b.pulls b.layout.records.offset m
      pure (Point.eq (pulled.take m ++ [← zero]), b)
    | .sum => pure (Point.sum, b)
  let b := { b with list := b.list.push point }
  pure (b.list.size - 1, { b with points := b.points ++ [((at_, v), b.list.size - 1)] })

/-- The form of one read of `column` at `at_`, the read made once (`Builder::read`). -/
def Builder.read (b : Builder S) (column : Column) (at_ : At) : M (Aff S × Builder S) := do
  let next := b.reads.size
  let read := (b.index.lookup (column, at_)).getD next
  let b ← if read == next then do
      let b := { b with index := b.index ++ [((column, at_), next)] }
      let (point, b) ← b.point at_ column.vars
      pure { b with reads := b.reads.push ⟨column, point⟩ }
    else pure b
  let aff := Aff.ofConstant (← zero)
  pure ({ aff with terms := [(read, ← one)] }, b)

/-- `Σ_j y^j limbs[j]` (`Builder::limbs`). -/
def Builder.limbs (b : Builder S) (limbs : List Column) (at_ : At) : M (Aff S × Builder S) := do
  limbs.zipIdx.foldlM (fun (aff, b) (column, j) ↦ do
    let (read, b) ← b.read column at_
    pure (← aff.add read (← const yPowers[j]!), b)) (Aff.ofConstant (← zero), b)

/-- For each entry, the product of the others (`others`). -/
def others (values : List S) : M (List S) := do
  let out := Array.replicate values.length (← one)
  let (out, _) ← values.zipIdx.foldlM (fun (out, before) (x, o) ↦ do
    pure (out.set! o before, ← mul before x)) (out, ← one)
  let (out, _) ← values.zipIdx.reverse.foldlM (fun (out, after) (x, o) ↦ do
    pure (out.set! o (← mul out[o]! after), ← mul after x)) (out, ← one)
  pure out.toList

/-- The bus of `layout` with the public values `ports` (in the order of the ports) and the draws (`bus`). -/
def bus (layout : Layout) (ports : List S) (draws : Draws S) : M (Bus S) := do
  let ⟨alpha, zeta, gamma, t, eta⟩ := draws
  let (gateVars, h, records) := (layout.gateVars, layout.packs.callVars, layout.records)
  let maxHeight := max gateVars (records.vars + 1)
  let b : Builder S := ⟨layout, draws, ← digits t (maxHeight + 1), [], [], #[], [], #[]⟩
  let (w, one) := (b.w, ← one)
  let eta ← powers eta (layout.blocks.length + 3)
  let gammas ← powers gamma (lanePower layout.lanes.length)
  let pairs : Array (Aff S × Aff S) := #[]
  let linear := Aff.ofConstant (← zero)

  -- I_0, the gate, the masks, the lanes and `Q_W`.
  let (operands, b) ← layout.operands.foldlM (fun (operands, b) x ↦ do
    let (form, b) ← b.limbs x .t
    pure (operands.push form, b)) (#[], b)
  let (a, operandB, c, d) := (operands[0]!, operands[1]!, operands[2]!, operands[3]!)
  let pairs := pairs.push (a, operandB)
  let linear ← linear.add c one
  let linear ← linear.add d one
  let (pairs, b) ← (layout.masks.zip layout.operands).zipIdx.foldlM (fun (pairs, b) ((mask, operand), x) ↦ do
    let (read, b) ← b.read operand[1]! .t
    let right ← read.scaled gammas[maskPower x]!
    let (read, b) ← b.read operand[2]! .t
    let right ← right.add read gammas[maskPower x + 1]!
    let (read, b) ← b.read mask .t
    pure (pairs.push (read, right), b)) (pairs, b)
  let lanes ← ratio w h gateVars
  let (linear, b) ← (layout.lanes.zip layout.raw).zipIdx.foldlM (fun (linear, b) ((lane, raw), l) ↦ do
    let k ← mul gammas[lanePower l]! lanes
    let (read, b) ← b.read lane .t
    let linear ← linear.add read k
    let (read, b) ← b.read raw .y
    pure (← linear.add read k, b)) (linear, b)
  let (quotient, b) ← b.limbs layout.quotient .t
  let linear ← linear.add quotient w[gateVars]!

  -- I_X, `b_X (α + σ_X) + w_X + w_r q_X`, a pair with `σ_X` on the left.
  let (pairs, linear, b) ← layout.blocks.zipIdx.foldlM (fun (pairs, linear, b) (block, x) ↦ do
    let k := eta[1 + x]!
    let (push, b) ← b.limbs block.b .t
    let (sigma, b) ← b.read block.sigma .t
    let pairs := pairs.push (sigma, ← push.scaled k)
    let linear ← linear.add push (← mul k alpha)
    let (value, b) ← b.limbs block.value .t
    let linear ← linear.add value k
    let (q, b) ← b.limbs block.q .t
    pure (pairs, ← linear.add q (← mul k w[block.vars]!), b)) (pairs, linear, b)

  -- I_T, `b_T (α + ord) + N_T + w_m q_T`, the fields of the second half read as a coset.
  let k := eta[1 + layout.blocks.length]!
  let fieldForm (b : Builder S) (at_ : At) : M (Aff S × Builder S) := do
    let form := Aff.ofConstant one
    let (read, b) ← b.read records.lev at_
    let form ← form.add read zeta
    let (limbs, b) ← b.limbs records.fields[0]! at_
    let form ← form.add limbs (← square zeta)
    let (limbs, b) ← b.limbs records.fields[1]! at_
    pure (← form.add limbs (← mul (← square zeta) zeta), b)
  let (push, b) ← b.limbs records.b .t
  let (ord, b) ← b.read records.ord .t
  let pairs := pairs.push (ord, ← push.scaled k)
  let linear ← linear.add push (← mul k alpha)
  let (form, b) ← fieldForm b .upper
  let linear ← linear.add form k
  let (q, b) ← b.limbs records.q .t
  let linear ← linear.add q (← mul k w[records.vars]!)

  -- I_glob times the product of its denominators, the pulls of each block and of the shuffle, the pushes, the ports.
  let (pulls, b) ← layout.blocks.foldlM (fun (pulls, b) block ↦ do
    let (pulled, b) ← b.pulls block.offset block.vars
    let denominator := pulled[block.vars]!
    let (form, b) ← b.limbs block.value (.pulls block.offset)
    pure (pulls.push (form, denominator), b)) (#[], b)
  let (pulled, b) ← b.pulls records.offset records.vars
  let denominator := pulled[records.vars]!
  let (form, b) ← fieldForm b .lower
  let pulls := (pulls.push (form, denominator)).toList
  let portTags ← layout.ports.zipIdx.mapM fun (sigma, j) ↦ do
    pure (← add alpha (← const (ofK (tag (layout.«public» + j)))), ← add alpha (← const (ofK sigma)))
  let denominators := pulls.map (·.2) ++ portTags.flatMap fun (a, b) ↦ [a, b]
  let others ← others denominators
  let k := eta[2 + layout.blocks.length]!
  let all ← mul others[0]! denominators[0]!
  let linear ← (pulls.zip others).foldlM (fun linear ((form, _), other) ↦ do linear.add form (← mul k other)) linear
  let (linear, b) ← layout.blocks.foldlM (fun (linear, b) block ↦ do
    let (limbs, b) ← b.limbs block.b .sum
    pure (← linear.add limbs (← mul k all), b)) (linear, b)
  let (limbs, b) ← b.limbs records.b .sum
  let linear ← linear.add limbs (← mul k all)
  let portOthers := others.drop pulls.length
  let portsTerms ← sumMap ((List.range (portOthers.length / 2)).zip ports) fun (j, value) ↦ do
    mul value (← add portOthers[2 * j]! portOthers[2 * j + 1]!)
  let linear := { linear with constant := ← add linear.constant (← mul k portsTerms) }

  let pairs := pairs.push (linear, Aff.ofConstant one)
  pure ⟨b.list, b.reads, pairs⟩

/-- `Π_(l ≥ from_) eq(bit_l(offset), r_l)`, the place of an aligned block in its stack, each suffix computed once
(`selector`). -/
def selector (places : List ((Nat × Nat) × S)) (offset from_ : Nat) (r : List S) :
    M (S × List ((Nat × Nat) × S)) :=
  if r.length ≤ from_ then do pure (← one, places)
  else match places.lookup (from_, offset >>> from_) with
    | some place => pure (place, places)
    | none => do
      let factor ← if (offset >>> from_) % 2 = 1 then pure r[from_]! else add (← one) r[from_]!
      let (rest, places) ← selector places offset (from_ + 1) r
      let place ← mul factor rest
      pure (place, places ++ [((from_, offset >>> from_), place)])
termination_by r.length - from_

/-- After the bus rounds at `rb` and the sent `a = (X̃(rb, 0), X̃(rb, 1))`, the form
`ρ X̃(rb, 0) + ρ^2 X̃(rb, 1) + ρ^3 (a_0 Ỹ(rb, 0) + a_1 Ỹ(rb, 1))`, affine in the reads (`Bus::combine`). The term
`ρ^4 Σ_i eq(p_bc, i) bc_i` of the bytecode joins it as one more read. -/
def Bus.combine (bus : Bus S) (rb a : List S) (rho : S) (bytecode : Column) (point : List S) :
    M (Aff S × Bus S) := do
  let eq ← eqKernel rb
  let half := eq.size
  let form ← bus.pairs.toList.zipIdx.foldlM (fun form ((x, y), i) ↦ do
    let (j, k) := (i / half, ← mul eq[i % half]! rho)
    let form ← form.add x (← if j == 0 then pure k else mul k rho)
    form.add y (← mul (← mul k (← square rho)) a[j]!)) (Aff.ofConstant (← zero))
  let bus := { bus with points := bus.points.push (.eq point) }
  let bus := { bus with reads := bus.reads.push ⟨bytecode, bus.points.size - 1⟩ }
  pure ({ form with terms := insertOrdered (bus.reads.size - 1, ← square (← square rho)) form.terms }, bus)

/-- The weight that the form puts on each stack, at the point `r` of the common variables of the stacks, with each
stack extended by zero (`Bus::weights`). The weight of each point and the place of each column are computed once. -/
def Bus.weights (bus : Bus S) (form : Aff S) (r : List S) : M (List S) := do
  let at_ ← bus.points.toList.mapM (·.at r)
  let columns ← form.terms.foldlM (fun columns (read, k) ↦ do
    let ⟨column, point⟩ := bus.reads[read]!
    entryAdd columns column (mul k at_[point]!)) ([] : List (Column × S))
  let out := List.replicate 3 (← zero)
  let (out, _) ← columns.foldlM (fun (out, places) (column, sum) ↦ do
    let (place, places) ← selector places column.offset column.vars r
    pure (out.set column.stack (← add out[column.stack]! (← mul sum place)), places))
    (out, ([] : List ((Nat × Nat) × S)))
  pure out

end Generic

end Spec.Pi1

end
