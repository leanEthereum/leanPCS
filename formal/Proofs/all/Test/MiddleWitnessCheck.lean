import Test.Fast.Chain
import Test.Common

/-!
# `middle-witness-check`: π2's check on M's recorded verifier at the deployed fixed root

For both folds (D8t's rows of 8, S32's rows of 32), evaluates `Chain.Eval.witnessCheckAt` on M's recorded verifier and
IV of the deployment (`Spec.Inner.Data.Class.graph`, `ivAt`) at its fixed root: the hypothesis `witness` of
`EipFormal.Hypotheses` (`Chain.Complete.witnessCheck_eq`). The deployment is `xmss`. Each fold is a task. With D8t it
also evaluates the check on the graph with one node that reads a later node, which the check must reject. With
`--points`, it evaluates the check at other fixed roots instead, what the assumption `witnessUniform` says of every
root. It exits `1` when a check fails, and `2` when all hold but the run is partial (`--points` or a fold label).
-/

open LeanPCS

open Spec Spec.Pi2

def folds : List (String × Fold) := [("D8t", .values), ("S32", .block)]

def classes : List (String × Spec.Inner.Data.Class) := [("xmss", Spec.Inner.Data.xmss)]

/-- Other fixed roots: degenerate roots and two pseudo-random ones. -/
def otherRoots : List (String × Spec.LeanPcs.Commitment) :=
  let xorshift (x : UInt64) : UInt64 := let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)
  let pseudo (seed : UInt64) : Spec.LeanPcs.Commitment :=
    ⟨Vector.ofFn fun (i : Fin 5) ↦ (List.range (i.val + 1)).foldl (fun x _ ↦ xorshift x) seed⟩
  [("zero root", ⟨Vector.replicate 5 0⟩), ("a root of one bit", ⟨(Vector.replicate 5 0).set 0 1⟩),
    ("all-ones root", ⟨Vector.replicate 5 0xffffffffffffffff⟩),
    ("pseudo-random 1", pseudo 0x9e3779b97f4a7c15), ("pseudo-random 2", pseudo 0x2545f4914f6cdd1d)]

/-- The graph with its first sum changed to read the node after it. -/
def changed (graph : Spec.Record.Graph) : Spec.Record.Graph :=
  let i := (graph.nodes.findIdx? fun | .add .. => true | _ => false).getD 0
  { graph with nodes := graph.nodes.modify i fun | .add a _ => .add a (i + 1) | n => n }

/-- The check at a root, on the graph there or on its change, and whether it gives the value it must. -/
def runOne (k : Spec.Inner.Data.Class) (label : String) (fold : Fold) (root : Spec.LeanPcs.Commitment)
    (change : Bool) : IO Bool := do
  let t0 ← IO.monoMsNow
  let graph := k.graph root
  let ok := Chain.Eval.witnessCheckAt fold (if change then changed graph else graph) (k.ivAt root)
  IO.println s!"{label}: witnessCheck {ok} ({(← IO.monoMsNow) - t0} ms)"
  return ok != change

def main (args : List String) : IO UInt32 := do
  let points := args.contains "--points"
  let (name, k) := (classes.find? fun (n, _) ↦ args.contains n).getD ("xmss", Spec.Inner.Data.xmss)
  let labels := args.filter fun a ↦ a != "--points" && !classes.any (·.1 == a)
  let selected := folds.filter fun (l, _) ↦ labels.isEmpty || labels.contains l
  let checks := if points
    then selected.flatMap fun (l, fold) ↦ otherRoots.map fun (r, root) ↦ (s!"{l}, {r}", fold, root, false)
    else selected.flatMap fun (l, fold) ↦ (l, fold, k.fixedRoot, false) ::
      if fold == .values then [(s!"{l}, one node reads a later node", fold, k.fixedRoot, true)] else []
  let tasks ← checks.mapM fun (l, fold, root, change) ↦
    IO.asTask (prio := .dedicated) (runOne k s!"{name} {l}" fold root change)
  let code ← Test.runCases "middle-witness-check" tasks fun t ↦ do
    match ← IO.wait t with
    | .ok ok => return ok
    | .error e => IO.println s!"error: {e}"; return false
  let isPartial := points || selected.length < folds.length
  if isPartial then IO.println "partial"
  return if code != 0 then code else if isPartial then 2 else 0
