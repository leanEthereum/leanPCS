module

public import Spec.VerifierCircuit.Merkle
public import Spec.VerifierCircuit.RingSwitch
public import Spec.Verifier.Whir

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

structure Opening where
  root : Digest
  logN : Nat
  levels : List LeanVM.Parameters.Whir.Level
  lanes : Nat
  target : Val
  basis : Weight

namespace Whir

def queries (depth count : Nat) : Walk (List Val) := do
  guard (0 < depth ∧ depth ≤ 64)
  let windows := 192 / depth
  let mut values := #[]
  for _ in [:(count + windows - 1) / windows] do
    let ws ← (← Transcript.sample).limbs
    let n := min windows (count - values.size)
    let mut bs := #[]
    for w in ws.toList.take ((n * depth + 63) / 64) do
      bs := bs ++ (← bits w 0).toArray
    for j in [:n] do
      values := values.push (← pack (bs.extract (j * depth) ((j+1) * depth)).toList 0)
  return values.toList

def coordinates (mu : Nat) (qs : List Val) : Build (List (List Val)) :=
  let roots := (LeanVM.Protocol.Verifier.subspaceRoots mu).take mu
  qs.mapM fun q => do
    let mut w := q
    let mut out := #[]
    for (r, i) in roots.zipIdx do
      out := out.push (← w.mul (.constant (ofK r⁻¹)))
      if i + 1 < mu then w ← w.mul (← w.add (.constant (ofK r)))
    return out.toList

def novelEval (coefficients what : List Val) : Build Val := do
  let terms ← what.foldlM (fun xs w => foldPairs (fun a b => do a.add (← w.mul b)) xs) coefficients
  liftM terms.head?

structure Glued where
  start : Nat
  lam : Val
  ood : List Val
  what : List (List Val)
  weights : List Val

def Glued.atPoint (g : Glued) (point : List Val) : Build Val := do
  let p := point.drop g.start
  let mut induced := Val.constant 0
  for (coords, weight) in g.what.zip g.weights do
    let mut w := weight
    for (r, x) in p.zip coords do
      w ← w.mul (← (Val.constant 1).add (← r.mul (← (Val.constant 1).add x)))
    induced ← induced.add w
  g.lam.mul (← (← eqEval g.ood p).add (← g.lam.mul induced))

structure Folding where
  claim : Val
  root : Digest
  folds : List Val := []
  glued : List Glued := []
  openings : Array Merkle.OpeningCells := #[]

def Folding.level (st : Folding) (o : Opening) (i : Nat) (l : LeanVM.Parameters.Whir.Level) : Walk Folding := do
  let (alphas, claim) ← sumcheck st.claim 3 (List.replicate l.fold none)
  let folds := st.folds ++ alphas
  let mu := o.logN - folds.length
  let height := mu + l.logInvRate
  let last := i + 1 = o.levels.length
  let residual ← if last then Transcript.nextScalars (2 ^ mu) else pure []
  let next ← if last then pure none else do
    pure (some (← Transcript.nextDigest, ← Transcript.samples mu, ← Transcript.nextScalar))
  Transcript.grindCheck LeanVM.Parameters.Whir.queryGrindingBits
  let qs ← queries height l.queries
  let width := if i = 0 then o.lanes else 3 * 2 ^ l.fold
  let eq ← eqKernel alphas
  let fold := fun ws => do
    let vals ← if i = 0 then pure (ws.map Val.ofWord ++ List.replicate (2 ^ l.fold - ws.length) (.constant 0)) else
      (groupsOfThree ws).mapM fun g => do
        let [a,b,c] := g | failure
        pure (Val.fromLimbs #v[a,b,c])
    dot eq vals
  let next ← next.mapM fun (r, z, v) => do return (r, z, v, ← Transcript.sample)
  let (vs, cells) ← Merkle.opening st.root height qs width fold
  let openings := st.openings.push cells
  let what ← coordinates mu qs
  match next with
  | some (root, z, v, lam) =>
    let weights ← powers lam qs.length
    let claim ← claim.add (← lam.mul (← v.add (← lam.mul (← dot weights vs))))
    return ⟨claim, root, folds, st.glued ++ [⟨folds.length, lam, z, what, weights⟩], openings⟩
  | none =>
    for (v, coords) in vs.zip what do (← novelEval residual coords).assertEq v
    let (tail, target) ← sumcheck claim 3 (List.replicate mu none)
    let p := folds ++ tail
    let some first := o.levels.head? | failure
    let basis ← o.basis (p.drop first.fold ++ p.take first.fold)
    let glued ← liftM (st.glued.foldlM (fun acc g => do acc.add (← g.atPoint p)) (.constant 0))
    let weight ← basis.add glued
    (← weight.mul (← multilinearEval residual tail)).assertEq target
    return { st with claim, folds, openings }

def verifyWhir (o : Opening) : Walk Folding := do
  guard !o.levels.isEmpty
  o.levels.zipIdx.foldlM (fun st (l,i) => st.level o i l) { claim := o.target, root := o.root }

end Whir
end Spec.VerifierCircuit
