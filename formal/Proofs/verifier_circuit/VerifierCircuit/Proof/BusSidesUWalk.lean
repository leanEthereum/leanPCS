module

public import VerifierCircuit.Proof.BusFront
public import VerifierCircuit.Proof.BusGkrUWalk
public import VerifierCircuit.Proof.BusSides
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusTableWalk

/-! # The bus balance of a range as a front and a body

The universal bus balance reads its front (the fingerprint, the GKR at the slots of the bus depth, the masked memory
point, the framework columns, the bytecode value and the input terms, `busFrontU`) and then records its body (the
padding weights, the fingerprints and the three sides, `busBodyU`) with no read (`busU_split`). Each side takes its
selectors from the placements (`sideU`), and the rest of a side is the present `sideTerms`. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open Spec.VerifierCircuit.Universal (Counts Placements GkrSlots)

/-- The front of the bus balance after the GKR, and the masked memory point. -/
def busFrontTail (l : Layout) (counts : Counts) (slotPoint ws : List Val) (beta count : Val) (point trees : List Val)
    (input : Digest) : Walk (BusFront Val × List Val) := do
  count.assertNonzero
  let mask ← liftM counts.memory.mask
  let m ← liftM (Universal.Bus.masked point mask)
  let b := point.take l.logBytecode
  let mem ← Transcript.nextScalars 3
  let mf ← Transcript.nextScalar
  let bf ← Transcript.nextScalar
  let mi ← indexMle m
  let bi ← indexMle b
  let value ← Transcript.nextScalar
  let z := point[0]!
  let w := input.map Val.ofWord
  let inputs ← liftM ([(w[0],w[2]), (w[1],w[3])].mapM fun (low, high) => do
    (← (← (Val.constant 1).add z).mul low).add (← z.mul high))
  let ii ← indexMle (point.take 1)
  return (⟨slotPoint, ws, beta, point, trees, mem, mf, bf, mi, bi, value, ii, inputs⟩, m)

/-- The front of the bus balance, and the masked memory point. -/
def busFrontU (l : Layout) (counts : Counts) (input : Digest) : Walk (BusFront Val × List Val) := do
  let slotPoint ← Transcript.samples LeanVM.Protocol.Verifier.busBits
  let ws ← eqKernel slotPoint
  let beta ← Transcript.sample
  let slots ← liftM (GkrSlots.new counts.stacking.depth)
  let (count, point, trees) ← Universal.verifyGkrGrandProducts slots
  busFrontTail l counts slotPoint ws beta count point trees input

/-- A side with its selectors given adds the framework fingerprints, the table blocks, the ones and the tree value. -/
def accumulateWith (fs : FormGrid) (side : Nat) (blocks : List LeanVM.Protocol.Verifier.BusBlock) (selectors ts : List
                                                                                                    Val)
    (knownForms ws : List Val) (shift : Val) (pads : List Val) (tree : Val) : Build (FormGrid × Val) := do
  let known ← dot selectors (← knownForms.mapM shift.add)
  let (grid, pad) ← sideTerms blocks ts ws pads shift side fs
  let ones ← (← sum (selectors ++ ts)).add (.constant 1)
  return (grid, ← (← (← tree.add known).add ones).add pad)

/-- A side whose selectors the placements give. -/
def sideU (fs : FormGrid) (side : Nat) (blocks : List LeanVM.Protocol.Verifier.BusBlock) (knownForms ws : List Val)
    (shift : Val) (point pads : List Val) (tree : Val) (placements : Placements) :
    Build ((FormGrid × Val) × Placements) := do
  let (selectors, next) ← (Placements.busSelectors side point).run placements
  return (← accumulateWith fs side blocks selectors[0] selectors[1] knownForms ws shift pads tree, next)

/-- The three sides push, pull and count. -/
def sidesU (l : Layout) (placements : Placements) (point pads ws : List Val) (beta : Val) (trees push pull : List Val) :
    Build (FormGrid × List Val) := do
  let ((a, x), p₁) ← sideU grid0 0 l.push push ws beta point pads trees[0]! placements
  let ((b, y), p₂) ← sideU a 1 l.pull pull ws beta point pads trees[1]! p₁
  let ((c, z), _) ← sideU b 2 l.count [] [.constant 1] (.constant 0) point pads trees[2]! p₂
  return (c, [x, y, z])

/-- The body of the bus balance computes the padding weights at the masked points, the fingerprints and the sides. -/
def busBodyU (l : Layout) (counts : Counts) (placements : Placements) (rows : List (List Val)) (v : BusFront Val)
    (m : List Val) : Build BusResult := do
  let pads ← (rows.zip counts.heights).mapM fun (bs, h) => do
    paddingWeight (← Universal.Bus.masked v.point (← h.mask)) bs
  let fp := fingerprints v.weights v.memory v.inputs v.mi v.bi v.ii v.value
  let p ← fp (.constant 1) (.constant (LeanVM.Protocol.Verifier.gpow 1)) (.constant 1) (.constant 1)
  let q ← fp (.constant (LeanVM.Protocol.Verifier.gpow (2 ^ l.logBytecode - 1))) (.constant 1) v.mf v.bf
  let (forms, totals) ← sidesU l placements v.point pads v.weights v.beta v.trees p q
  return ⟨frameworkClaims m (v.point.take l.logBytecode) v.memory v.mf v.bf, v.point.take l.logBytecode ++ v.slotPoint,
    v.value, v.point, forms, totals⟩

theorem busU_split (l : Layout) (counts : Counts) (placements : Placements) (rows : List (List Val))
    (input : Digest) :
    Universal.verifyBusBalance l counts placements rows input = (do
      let (v, m) ← busFrontU l counts input
      liftM (busBodyU l counts placements rows v m)) := by
  simp only [Universal.verifyBusBalance, busFrontU, busBodyU, frameworkClaims, fingerprints, sidesU,
    busFrontTail, sideU, accumulateWith, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil, sideTerms,
    ← forIn_fold, sideBlock, blockFormCells, grid0, lift_forIn, liftM_bind, liftM_pure, bind_assoc, pure_bind,
    bind_pure, Array.toList_push, List.nil_append, List.cons_append]

end VerifierCircuit.Proof
