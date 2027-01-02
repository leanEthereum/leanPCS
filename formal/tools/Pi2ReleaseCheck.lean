import Test.Pi2Release
import Test.Fast.Contracts
import Test.Common
import Spec.Inner.View

/-!
# `pi2-release-check`: π2's release on π1, evaluated

For both folds, π2's instance on π1 at the released roots (`Test.Pi2Release.deployed`) and `decide` of each fact of the
release that data decides: the facts of `Security.Pi1.ModelIsDeployed` and of `EipFormal.Hypotheses.views`, which the
replay of the contract takes. A root of `σ` with one changed bit must fail the first fact. `Spec.Inner.Release` holds
what the Rust writes.

`lake exe pi2-release-check` decides the facts at the deployment `xmss`, and `lake exe pi2-release-check print xmss`
writes the module of its views, `Spec/Inner/View/Xmss.lean`, to the standard output.
-/

open Spec LeanVM.Parameters Spec.Pi2 Std
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

open Test.Pi2Release (deployed)

deriving instance DecidableEq for VerifierSpec

/-- The deployments by name, with π1's data, π2's release and the written-out views. -/
def classes : List (String × Spec.Inner.Data.Class × Spec.Inner.Release.Class × (Fold → VerifierSpec)) :=
  [("xmss", Spec.Inner.Data.xmss, Spec.Inner.Release.xmss, Spec.Inner.View.xmss)]

/-- The facts at the instance of a fold with the root of `σ`, the contract and the written-out view, each with what it
says. -/
def facts (fold : Fold) (sigma : Spec.LeanPcs.Commitment) (contract : Spec.Evm.Graph) (view : VerifierSpec) :
    List (String × (Instance → Bool)) := [
  ("σ's root is leanPCS's commitment with Keccak-f[1600] of the setup's words", fun inst ↦
    decide (Security.Contracts.keccakCommitment inst.circuit.setupShape (setupWords inst.circuit) = some sigma)),
  ("a root with one changed bit is not", fun inst ↦
    decide (Security.Contracts.keccakCommitment inst.circuit.setupShape (setupWords inst.circuit) ≠
      some ⟨sigma.root.set 0 (sigma.root[0] ^^^ 1)⟩)),
  ("the view's fold", fun inst ↦ decide (inst.spec.fold = fold)),
  ("no inner claim to encode", fun inst ↦ decide (inst.innerCalls = [])),
  ("three claim hashes read", fun inst ↦ decide (inst.circuit.reads = [.hash, .hash, .hash])),
  ("the verifier view is the written-out one", fun inst ↦ decide (inst.spec = view)),
  ("the contract's seed prefix is the name and the IV", fun inst ↦
    decide (contract.seedPrefix = view.fold.name ++ inst.iv))]

/-- One fold's lines and verdict. -/
def runFold (label : String) (inst : Unit → Instance) (facts : List (String × (Instance → Bool))) :
    IO (List String × Bool) := do
  let t0 ← IO.monoMsNow
  let inst ← IO.lazyPure inst
  let mut lines := [s!"{label}: π2's circuit on π1, 2^{inst.circuit.logN} positions ({(← IO.monoMsNow) - t0} ms)"]
  let mut ok := true
  for (what, holds) in facts do
    let t0 ← IO.monoMsNow
    let r ← IO.lazyPure fun _ ↦ holds inst
    lines := lines ++ [s!"  {if r then "ok  " else "FAIL"} {what} ({(← IO.monoMsNow) - t0} ms)"]
    ok := ok && r
  return (lines, ok)

/-! ## The view, written out -/

namespace Print

def seq (l r : String) (fs : List Format) : Format :=
  .fill (.nest 1 (.text l ++ .joinSep fs ("," ++ .line) ++ .text r))

def list {α : Type} (f : α → Format) (l : List α) : Format := seq "[" "]" (l.map f)

def tuple (fs : List Format) : Format := seq "⟨" "⟩" fs

def opt {α : Type} (f : α → Format) : Option α → Format
  | none => "none"
  | some a => "some " ++ f a

def nat (n : Nat) : Format := toString n

def k (x : K) : Format := s!"⟨{x.lane.toNat}⟩"

def coeff (c : Coeff) : Format := tuple [tuple [k c.value.c0, k c.value.c1, k c.value.c2], nat c.gamma]

def lin (l : Lin) : Format := tuple [list (fun (c, i) ↦ seq "(" ")" [coeff c, nat i]) l.terms, opt coeff l.constant]

def formula (f : Formula) : Format :=
  tuple [lin f.lin, list (fun (c, a, b) ↦ seq "(" ")" [coeff c, lin a, lin b]) f.products]

def read : Read → Format
  | .integer b => s!".integer {b}"
  | .root => ".root"
  | .scalar => ".scalar"
  | .hash => ".hash"

def specPair (p : SpecPair) : Format := tuple [nat p.logRows, k p.z]

def pairs (l : List (Nat × Nat)) : Format := list (fun (a, b) ↦ seq "(" ")" [nat a, nat b]) l

/-- A view's fields, one a line. -/
def fields (spec : VerifierSpec) : List (String × Format) := [
  ("logN", nat spec.logN), ("logRow", nat spec.logRow), ("pairs", "#" ++ list specPair spec.pairs.toList),
  ("groups", list (fun g ↦ tuple [nat g.role, formula g.formula, toString g.pulls, list nat g.pairs]) spec.groups),
  ("pullLess", list nat spec.pullLess), ("c", list k spec.c), ("reads", list read spec.reads),
  ("portTerms", list (fun t ↦ tuple [nat t.tag, lin t.value]) spec.portTerms),
  ("kappa", list (fun (p, x) ↦ seq "(" ")" [specPair p, k x]) spec.kappa), ("ports", nat spec.ports),
  ("maxGamma", nat spec.maxGamma),
  ("sums", opt (fun s ↦ tuple [pairs s.products, pairs s.pairs,
    list (opt fun (c, l) ↦ seq "(" ")" [k c, list nat l]) s.groups]) spec.sums),
  ("fold", match spec.fold with | .values => ".values" | .block => ".block"),
  ("runs", list (list fun r ↦ tuple [nat r.pair, list k r.steps]) spec.runs)]

end Print

open Print in
def viewDef (name label : String) (spec : VerifierSpec) : String :=
  s!"/-- {label}'s verifier view of π2's circuit on π1 (`VerifierSpec.of`). -/\ndef {name} : VerifierSpec where\n" ++
    String.join ((fields spec).map fun (f, v) ↦ (Format.nest 4 (s!"  {f} := " ++ v)).pretty 120 ++ "\n")

/-- The module `Spec.Inner.View.<Class>` of the class `name`. -/
def viewModule (name : String) (d8t s32 : VerifierSpec) : String :=
  let ns := s!"Spec.Inner.View.{name.capitalize}"
  s!"-- Written by `formal/tools/Pi2ReleaseCheck.lean` (`lake exe pi2-release-check print {name}`).\nmodule\n\n" ++
  s!"public import Spec.Pi2.VerifierSpec\n\n@[expose] public section\n\nnamespace {ns}\n\n" ++
  "open LeanVM.Parameters Spec.Pi2\nopen LeanVM.Protocol.KeccakHash (digestHalves)\n" ++
  "open LeanVM.Protocol.Verifier (eOfNat gen)\n\n" ++
  viewDef "d8t" "D8t" d8t ++ "\n" ++ viewDef "s32" "S32" s32 ++
  "\n/-- The verifier view of π2's circuit on π1 in a fold (`VerifierSpec.of`). -/\ndef view : Fold → VerifierSpec\n" ++
  s!"  | .values => d8t\n  | .block => s32\n\nend {ns}\n\nend\n"

/-- Runs the folds at once and prints their lines in order. -/
def runFolds (runs : List (IO (List String × Bool))) : IO UInt32 := do
  let tasks ← runs.mapM fun run ↦ IO.asTask (prio := .dedicated) run
  Test.runCases "pi2-release-check" tasks fun t ↦ do
    match ← IO.wait t with
    | .ok (lines, ok) =>
      lines.forM IO.println
      return ok
    | .error e =>
      IO.println s!"error: {e}"
      return false

/-- One class's folds, each with its instance at the released roots and its facts. -/
def runClass (label : String) (m : Spec.Inner.Data.Class) (r : Spec.Inner.Release.Class)
    (view : Fold → VerifierSpec) : List (IO (List String × Bool)) :=
  [("D8t", Fold.values), ("S32", .block)].map fun (name, fold) ↦
    runFold (label ++ name) (fun _ ↦ deployed m r fold) (facts fold (r.sigma fold) (r.contract fold) (view fold))

def main (args : List String) : IO UInt32 := do
  let usage := IO.userError "usage: pi2-release-check [xmss | print xmss]"
  match args with
  | [] | ["xmss"] => runFolds <| classes.flatMap fun (name, m, r, view) ↦ runClass s!"{name} " m r view
  | ["print", name] =>
    let some (_, m, r, _) := classes.find? (·.1 == name) | throw usage
    IO.print (viewModule name (deployed m r .values).spec (deployed m r .block).spec)
    return 0
  | _ => throw usage
