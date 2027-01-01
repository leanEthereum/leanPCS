import Spec.Pi1.Prover
import Pi1.Proof.HonestSpecBasic

/-!
# A fast `prove`

`gateQuotientFast` is the text of `Spec.Pi1.Prover.gateQuotient` with two changes. The values of the four operands
are computed once before the rows, where `gateQuotient` computes them again in each row. The raw lanes are added with
their weights `γ^(9 + l)` once before the rows (`rawSum`), so that a row takes one product with the kernel and not
one for each lane. The cost of `gateQuotient` grows with the square of the gate rows. `secondStackFast`, `streamWithFast` and `proveFast` are the texts of `secondStack`, `streamWith` and `prove`
with the fast function below each.

`prove_eq_proveFast` is a `csimp` lemma, so that each compiled call of `prove` runs `proveFast`. A `csimp` lemma on
`secondStack` alone does not reach the call in `streamWith`, which is compiled in the Spec package.
-/

namespace Spec.Pi1.Prover

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Transcript (KeccakChannel ChannelM)
open Spec.VerifierCircuit (Circuit)

/-- The words of the raw lanes with the weights `γ^(9 + l)`, `Σ_l γ^(9 + l) words_l`. -/
def sumOfRaw (gamma : E) (lanes : List ((Array K × Array K) × Nat)) : Array E :=
  Array.ofFn (n := (lanes.map fun x ↦ x.1.2.size).sum) fun k ↦
    (lanes.map fun x ↦ gamma ^ (9 + x.2) * ofK (x.1.2.getD k 0)).sum

theorem getD_sumOfRaw (gamma : E) (lanes : List ((Array K × Array K) × Nat)) (k : Nat) :
    (sumOfRaw gamma lanes).getD k 0 = (lanes.map fun x ↦ gamma ^ (9 + x.2) * ofK (x.1.2.getD k 0)).sum := by
  unfold sumOfRaw
  by_cases hk : k < (lanes.map fun x ↦ x.1.2.size).sum
  · simp [Array.getD_eq_getD_getElem?, hk]
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk, dite_false, Option.getD_none]
    refine (List.sum_eq_zero fun y hy ↦ ?_).symm
    obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hy
    have hsize : x.1.2.size ≤ (lanes.map fun x ↦ x.1.2.size).sum := List.le_sum_of_mem (List.mem_map_of_mem hmem)
    simp [show x.1.2.size ≤ k by omega]

/-- The lanes' terms of a row, each lane's dot with the kernel taken after the sum over the lanes. -/
theorem sum_lanes (gamma ratio : E) (kernel : Array E) (i : Nat) (lanes : List ((Array K × Array K) × Nat)) :
    (lanes.map fun x ↦
        gamma ^ (9 + x.2) * ratio * (ofK (x.1.1.getD i 0) + kernelDot kernel fun k ↦ x.1.2.getD k 0)).sum =
      (lanes.map fun x ↦ gamma ^ (9 + x.2) * ratio * ofK (x.1.1.getD i 0)).sum +
        ratio * (List.range kernel.size).foldl (fun acc k ↦ acc + kernel.getD k 0 * (sumOfRaw gamma lanes).getD k 0) 0 := by
  simp only [getD_sumOfRaw, Pi1.Proof.foldl_add_range, zero_add]
  induction lanes with
  | nil => simp
  | cons x lanes ih =>
    simp only [List.map_cons, List.sum_cons, Pi1.Proof.Honest.kernelDot_eq, mul_add, Finset.sum_add_distrib] at ih ⊢
    rw [ih, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have : ∀ k ∈ Finset.range kernel.size, ratio * (kernel.getD k 0 * (gamma ^ (9 + x.2) * ofK (x.1.2.getD k 0))) =
        gamma ^ (9 + x.2) * ratio * (kernel.getD k 0 * ofK (x.1.2.getD k 0)) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl this]
    ring

/-- `gateQuotient` with the operands' values computed once. -/
def gateQuotientFast (S : Nat → Array K) (layout : Layout) (gamma : E) : Array E :=
  let g := layout.gateVars
  let h := layout.packs.log + 4
  let on (c : Column) : Array K := sweep S g c
  let op (x : Nat) : List (Array K) := (layout.operands.getD x []).map on
  let op0 := op 0
  let op1 := op 1
  let op2 := op 2
  let op3 := op 3
  let masks := (layout.masks.zip layout.operands).map fun (mask, operand) ↦
    (on mask, on (operand.getD 1 default), on (operand.getD 2 default))
  let lanes := (layout.lanes.zip layout.raw).map fun (lane, raw) ↦ (on lane, columnWords S raw)
  let rawSum := sumOfRaw gamma lanes.zipIdx
  let quotient := layout.quotient.map on
  let rows := functionals h
  Array.ofFn (n := 2 ^ g) fun i ↦
    let t := ofK (tag (2 ^ g + i))
    let w := Spec.Membership.chain t (g + 1)
    let ratio := ((w.drop h).take (g - h)).foldl (fun acc x ↦ acc * (1 + x)) 1
    let kernel := eqKernel (coordinatesAt rows t)
    limbsOn op0 i * limbsOn op1 i + limbsOn op2 i + limbsOn op3 i +
      (masks.zipIdx.map fun ((mask, b, c), x) ↦ ofK (mask.getD i 0) *
        (gamma ^ (1 + 2 * x) * ofK (b.getD i 0) + gamma ^ (2 + 2 * x) * ofK (c.getD i 0))).sum +
      ((lanes.zipIdx.map fun ((lane, _), l) ↦ gamma ^ (9 + l) * ratio * ofK (lane.getD i 0)).sum +
        ratio * (List.range kernel.size).foldl (fun acc k ↦ acc + kernel.getD k 0 * rawSum.getD k 0) 0) +
      w.getD g 0 * limbsOn quotient i

theorem gateQuotient_eq_gateQuotientFast : @gateQuotient = @gateQuotientFast := by
  funext S layout gamma
  simp only [gateQuotient, gateQuotientFast, sum_lanes]

/-- `secondStack` with `gateQuotientFast`. -/
def secondStackFast (setup : Setup) (W1 : Array K) (alpha zeta gamma : E) : Array K :=
  let L := setup.layout
  let zeros : Array K := Array.replicate (2 ^ L.stacks.getD c2 0) 0
  let «stacks» (C2 : Array K) (g : Nat) : Array K := if g = c1 then W1 else if g = c2 then C2 else setup.fixed
  let S := «stacks» zeros
  let put (words : Array K) (limbs : Limbs) (basis : Nat → (Nat → K) → Array K) (vars : Nat) (values : Array E) :=
    writeLimbs words limbs (basis vars) fun i ↦ values.getD i 0
  let W := L.blocks.foldl (fun W X ↦ put W X.b basisWords X.vars (blockB S alpha X)) zeros
  let W := put W L.records.b basisWords L.records.vars (shuffleB S alpha zeta L)
  let Sb := «stacks» W
  let W := L.blocks.foldl (fun W X ↦ put W X.q cosetWords X.vars (blockQ S alpha Sb X)) W
  let W := put W L.records.q cosetWords L.records.vars (shuffleQ S alpha zeta Sb L)
  put W L.quotient cosetWords L.gateVars (gateQuotientFast S L gamma)

/-- The kernel of a point, `none` for the sum. -/
def kernelOf : Point E → Option (Array E)
  | .eq p => some (eqKernel p)
  | .sum => none

/-- The weight on word `i` of a point with the kernel `kernel` (`pointWeights`). -/
def weightAt (kernel : Option (Array E)) (i : Nat) : E :=
  match kernel with
  | some kernel => kernel.getD (i % kernel.size) 0
  | none => 1

theorem weightAt_kernelOf (point : Point E) : weightAt (kernelOf point) = pointWeights point := by
  cases point <;> rfl

/-- `readValue` with the kernel computed once. -/
def readValueFast (b : Bus E) (S : Nat → Array K) (j : Nat) : E :=
  let read := b.reads[j]!
  let c := read.column
  let kernel := kernelOf (b.points.getD read.point .sum)
  (List.range (2 ^ c.vars)).foldl (fun acc i ↦ acc + scale ((S c.stack).getD (c.offset + i) 0) (weightAt kernel i)) 0

/-- `formTables` with each kernel computed once. -/
def formTablesFast (b : Bus E) (form : Aff E) (vars : Nat → Nat) : Array (Array E) :=
  let kernels := b.points.map kernelOf
  form.terms.foldl (fun t (j, k) ↦
    let c := b.reads[j]!.column
    let kernel := kernels.getD b.reads[j]!.point none
    t.modify c.stack fun table ↦ (List.range (2 ^ c.vars)).foldl (fun table i ↦
      table.modify (c.offset + i) (· + k * weightAt kernel i)) table)
    (Array.ofFn (n := 3) fun g ↦ Array.replicate (2 ^ vars g) 0)

theorem readValue_eq_readValueFast : @readValue = @readValueFast := by
  funext b S j
  simp only [readValue, readValueFast, weightAt_kernelOf]

theorem formTables_eq_formTablesFast : @formTables = @formTablesFast := by
  funext b form vars
  have h (n : Nat) : weightAt ((b.points.map kernelOf).getD n none) = (b.points.map pointWeights).getD n fun _ ↦ 1 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases b.points[n]? <;> simp [weightAt_kernelOf]; rfl
  simp only [formTables, formTablesFast, h]

section With

variable {m : Type → Type} [Monad m] (fs π : KeccakState → m KeccakState)

/-- `sumcheck` with `readValueFast` and `formTablesFast`. -/
def sumcheckFast (layout : Layout) (S : Nat → Array K) (ports : List E) (draws : List E) (c : KeccakChannel) :
    m KeccakChannel := do
  let x (i : Nat) : E := draws.getD i 0
  let (u, v) := (x 3, x 4)
  let packs := layout.packs
  let tables := packs.tables
  let vars (g : Nat) : Nat := layout.stacks.getD g 0
  let b := (runPure (bus layout ports ⟨x 0, x 1, x 2, x 5, x 6⟩)).getD ⟨#[], #[], #[]⟩
  let reads := Array.ofFn (n := b.reads.size) fun j ↦ readValueFast b S j
  let pair (side : Nat) := Array.ofFn (n := 2 ^ 7) fun s ↦ match b.pairs[s.val]? with
    | some (f, g) => formValue b S reads (if side = 0 then f else g)
    | none => 0
  let weights := Weights.new v
  let linear := tables.map (linearTables packs u weights)
  let (xFolded, rb, lambdas, c) ← foldRounds fs (pair 0, pair 1) (terms packs u weights (S c1) linear) c
  let a := [xFolded.getD 0 0, xFolded.getD 1 0]
  let (rho, c) ← (send c a).sampleWith fs
  let point := (ports.drop inputPorts).dropLast
  let (form, b') := (runPure (Bus.combine b rb a rho layout.bytecode point)).getD (default, b)
  let f := factors lambdas
  let words (g : Nat) : Array E := Array.ofFn (n := 2 ^ vars g) fun i ↦ ofK ((S g).getD i 0)
  let formWeights := formTablesFast b' form vars
  let column (t : Table) (σ : Nat) : Array E :=
    Array.ofFn (n := 2 ^ t.rowVars) fun i ↦ ofK ((S c1).getD (t.start + σ * 2 ^ t.rowVars + i) 0)
  let first := (tables.map (·.rowVars)).foldl min layout.rows
  let chi (t : Table) (lin : Array (Array E)) : Joint :=
    let products := productTables packs u weights t f
    ⟨(List.range 5).map (fun k ↦ ((lin.getD k #[]).map (f.getD 0 0 * ·), column t k)),
      (List.range 5).map fun k ↦ (products.getD k #[], column t ((k + 1) % 5), column t ((k + 2) % 5))⟩
  let raw := (rawTable packs u weights f first,
    Array.ofFn (n := 2 ^ first) fun i ↦ ofK ((S c1).getD (packs.bWords + i) 0))
  let J : Joint := ⟨(List.range 3).map (fun g ↦ (formWeights.getD g #[], words g)) ++ [raw], []⟩
  let (J, _, rowPoint, c) ← (List.range layout.rows).foldlM (fun (J, chis, r, c) _ ↦ do
    let live := (tables.zip chis).filter fun (t, _) ↦ r.length < t.rowVars
    let (c0, c2, c3) := live.foldl (fun (c0, c2, c3) (_, K) ↦
      let (k0, k2, k3) := Joint.message K
      (c0 + k0, c2 + k2, c3 + k3)) (Joint.message J)
    let (y, c) ← (send c [c0, c2, c3]).sampleWith fs
    let r := r ++ [y]
    let (J, chis) := (J.bind y, (tables.zip chis).map fun (t, K) ↦ if r.length ≤ t.rowVars then K.bind y else K)
    match (tables.zip chis).find? fun (t, _) ↦ t.rowVars == r.length with
    | none => pure (J, chis, r, c)
    | some (t, K) =>
      let values := (List.range 5).map fun k ↦ ((K.pairs.getD k default).2).getD 0 0
      let even := [values.getD 0 0, values.getD 2 0, values.getD 4 0]
      let (xi, c) ← (send c even).sampleWith fs
      let w := terminal t u v f r
      let (cover, _) := Keccak.cover w.linear w.product even xi
      let at_ := t.start >>> r.length
      -- The raw lanes' weight joins `C1`'s weights at the first cover.
      let (pairs, rawWeight) := if r.length = first then (J.pairs.take 3, ((J.pairs.getD 3 default).1).getD 0 0)
        else (J.pairs, 0)
      let pairs := pairs.mapIdx fun g (weight, W) ↦ if g = c1 then
          ((List.range 5).foldl (fun weight σ ↦ weight.modify (at_ + σ) (· + cover σ))
            (if r.length = first then weight.modify (packs.bWords >>> r.length) (· + rawWeight) else weight), W)
        else (weight, W)
      pure (⟨pairs, []⟩, chis, r, c)) (J, (tables.zip linear).map (fun (t, lin) ↦ chi t lin), [], c)
  let (slotPoint, c) ← slotRounds fs layout.slots J c
  let r := rowPoint ++ slotPoint
  let values := (List.range 3).map fun g ↦ wordsAt (fun i ↦ (S g).getD i 0) (r.take (vars g))
  pure (send c values)

/-- `streamWith` with `secondStackFast` and `sumcheckFast`. -/
def streamWithFast (setup : Setup) (circuit : Circuit) (witness : Array UInt64) (iv publicInput : Bytes) :
    m (Option (Bytes × Spec.LeanPcs.Prover.Committed (stackShape setup.layout c1) ×
      Spec.LeanPcs.Prover.Committed (stackShape setup.layout c2))) := do
  let L := setup.layout
  let W1 := c1Words setup circuit witness
  let ports := Prover.ports circuit witness
  let some first ← Spec.LeanPcs.Prover.commit π (stackShape L c1) (stackVector _ W1) | pure none
  let seed ← seedWith fs iv publicInput
  let (front, c) ← (writeBytes (KeccakChannel.start seed []) (Spec.LeanPcs.digestBytes first.commitment.root ++
    (ports.drop inputPorts).flatMap Spec.Chain.scalarBytes)).sampleWideWith fs 5
  let W2 := secondStackFast setup W1 (front.getD 0 0) (front.getD 1 0) (front.getD 2 0)
  let some second ← Spec.LeanPcs.Prover.commit π (stackShape L c2) (stackVector _ W2) | pure none
  let (tw, c) ← (writeBytes c (Spec.LeanPcs.digestBytes second.commitment.root)).sampleWideWith fs 2
  let S (g : Nat) : Array K := if g = c1 then W1 else if g = c2 then W2 else setup.fixed
  let c ← sumcheckFast fs L S ports (front ++ tw) c
  pure (some (c.stream.toList, first, second))

/-- `prove` with `streamWithFast`. -/
def proveFast (setup : Setup) (circuit : Circuit) (witness : Array UInt64) (iv publicInput : Bytes) :
    m (Option (Bytes × Vector (Bytes × Bytes) 3)) := do
  let some (stream, first, second) ← streamWithFast fs π setup circuit witness iv publicInput | pure none
  let some fixed ← Spec.LeanPcs.Prover.commit π (stackShape setup.layout f) (stackVector _ setup.fixed) | pure none
  match ← claimsOf fs setup.layout iv publicInput stream with
  | some [k1, k2, k3] =>
    let some o1 ← openingWith π first k1.point | pure none
    let some o2 ← openingWith π second k2.point | pure none
    let some o3 ← openingWith π fixed k3.point | pure none
    pure (some (stream, #v[o1, o2, o3]))
  | _ => pure none

end With

/-- **`proveFast` is `prove`.** -/
@[csimp] theorem prove_eq_proveFast : @prove = @proveFast := by
  unfold proveFast streamWithFast secondStackFast sumcheckFast
  rw [← gateQuotient_eq_gateQuotientFast, ← readValue_eq_readValueFast, ← formTables_eq_formTablesFast]
  rfl

end Spec.Pi1.Prover

/-- info: 'Spec.Pi1.Prover.prove_eq_proveFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Pi1.Prover.prove_eq_proveFast
