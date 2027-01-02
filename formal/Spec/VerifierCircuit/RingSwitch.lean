module

public import Spec.VerifierCircuit.Multilinear

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def frobenius8 (v : Val) (p : Nat) : Build Val :=
  (List.range (8 * p)).foldlM (fun v _ => v.mul v) v

def ringPsi (v : Val) (g : List Val) : Build Val := do
  let mut psi := Val.constant 0
  let mut power := v
  for b in g do
    psi ← psi.add (← b.mul power)
    power ← power.mul power
  return psi

def ringTarget (s f g : List Val) : Build Val := do
  let images ← s.mapM (ringPsi · g)
  let mut target := Val.constant 0
  let mut z := gen
  for (fp, p) in f.zipIdx.reverse do
    z := (List.range 8).foldl (fun v _ => v * v) z
    target ← target.add (← fp.mul (← frobenius8 (← polyEval images (.constant z)) p))
  return target

def ringCoefficients (f g : List Val) : Build (List Val) := do
  let mut cs := []
  let mut powers := g
  for fp in f do
    cs := cs ++ (← powers.mapM fp.mul)
    powers ← powers.mapM (frobenius8 · 1)
  return cs

def ringWeight (r point cs : List Val) : Build Val := do
  guard (r.length = point.length)
  let mut total := Val.constant 0
  let mut frob := r
  for c in cs do
    let mut prod := c
    let mut next := #[]
    for (v, x) in frob.zip point do
      prod ← prod.mul (← (← (Val.constant 1).add v).add x)
      next := next.push (← v.mul v)
    total ← total.add prod
    frob := next.toList
  return total

abbrev Weight := List Val → Build Val

def ringSwitch (point s : List Val) : Walk (Val × Weight) := do
  let challenges ← Transcript.samples 16
  let (f, g) := challenges.splitAt 8
  let cs ← ringCoefficients f g
  return (← ringTarget s f g, fun x => ringWeight point x cs)

end Spec.VerifierCircuit
