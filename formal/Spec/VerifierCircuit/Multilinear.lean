module

public import Spec.VerifierCircuit.Transcript

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def sum (xs : List Val) := xs.foldlM Val.add (.constant 0)
def product (xs : List Val) := xs.foldlM Val.mul (.constant 1)

def eqKernel (point : List Val) : Build (List Val) :=
  point.foldlM (fun low r => do
    let pairs ← low.mapM fun v => do
      let hi ← v.mul r
      return (← v.add hi, hi)
    return pairs.map Prod.fst ++ pairs.map Prod.snd) [.constant 1]

def foldPairs (f : Val → Val → Build Val) : List Val → Build (List Val)
  | a :: b :: rest => do return (← f a b) :: (← foldPairs f rest)
  | [] => return []
  | [_] => failure

def multilinearEval (values point : List Val) : Build Val := do
  guard (values.length = 2 ^ point.length)
  let xs ← point.foldlM (fun xs r => foldPairs (fun a b => do a.add (← r.mul (← a.add b))) xs) values
  liftM xs.head?

def eqEval (left right : List Val) : Build Val := do
  guard (left.length = right.length)
  (left.zip right).foldlM (fun acc (x,y) => do acc.mul (← (← (Val.constant 1).add x).add y)) (.constant 1)

def dot (left right : List Val) : Build Val := do
  guard (left.length = right.length)
  (left.zip right).foldlM (fun acc (x,y) => do acc.add (← x.mul y)) (.constant 0)

def powers (base : Val) (count : Nat) : Build (List Val) := do
  let mut acc := Val.constant 1
  let mut xs := #[]
  for _ in [:count] do
    xs := xs.push acc
    acc ← acc.mul base
  return xs.toList

def selectorPoint (selector length : Nat) : List Val :=
  (List.range length).map fun i => Val.constant (if selector.testBit i then 1 else 0)

def paddingWeight (point bs : List Val) : Build Val := do
  guard (bs.length = point.length + 1)
  let mut pad := Val.constant 1
  for (r, b) in point.zip bs do
    let z ← (Val.constant 1).add b
    pad ← (← z.mul r).add (← (← z.add r).mul pad)
  (← (Val.constant 1).add bs.getLast!).mul pad

def indexMle (point : List Val) : Build Val := do
  let mut result := Val.constant 1
  let mut g := gen
  for r in point do
    result ← result.mul (← (Val.constant 1).add (← r.mul (.constant (1 + g))))
    g := g * g
  return result

def stackPoint (p : LeanVM.Protocol.Verifier.Placement) (point : List Val) (log : Nat) : List Val :=
  point ++ selectorPoint (p.index / 2 ^ p.variableCount) (log - p.variableCount)

def eqAbove (p : LeanVM.Protocol.Verifier.Placement) (point : List Val) : Build Val :=
  eqEval (selectorPoint (p.index / 2 ^ p.variableCount) (point.length - p.variableCount)) (point.drop p.variableCount)

end Spec.VerifierCircuit
