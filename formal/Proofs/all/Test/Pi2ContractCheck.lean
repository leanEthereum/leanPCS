import Spec.Pi2.Contract
import Test.Fast.Pi2Verifier
import Pi2.Contract.Data.D8tSpec
import Pi2.Contract.Data.S32Spec
import Test.Common

/-!
# `pi2-contract-check`: the facts of π2's deployment the kernel does not evaluate

`Pi2.Contract.Deployed fold spec` for both folds: the instance's verifier view (`VerifierSpec.of` of the deployed
circuit, by `GF(2^64)` arithmetic the kernel runs out of memory on) is the written-out one
(`Pi2.Contract.Data.{d8tSpec,s32Spec}`), and the contract graph's seed prefix is the transcript's name and the
instance's IV (Keccak-256 of the circuit's encoding, minutes of kernel time). Evaluated here.

`lake exe pi2-contract-check`; `lake exe pi2-contract-check print d8t|s32` writes the view's module
(`Pi2/Contract/Data/{D8tSpec,S32Spec}.lean`) to the standard output.
-/

open Spec Spec.Pi2 LeanVM.Parameters

deriving instance DecidableEq for VerifierSpec

def check (ok : IO.Ref Bool) (what : String) (b : Bool) : IO Unit := do
  IO.println s!"  {if b then "ok  " else "FAIL"} {what}"
  unless b do ok.set false

/-! ## The view, written out -/

def pList {α : Type} (f : α → String) (l : List α) : String := "[" ++ ", ".intercalate (l.map f) ++ "]"

def pOpt {α : Type} (f : α → String) : Option α → String
  | none => "none"
  | some a => s!"some ({f a})"

def pNat (n : Nat) : String := toString n

def pNN (p : Nat × Nat) : String := s!"({p.1}, {p.2})"

def pK (k : K) : String := s!"⟨{k.lane.toNat}⟩"

def pE (e : E) : String := s!"⟨{pK e.c0}, {pK e.c1}, {pK e.c2}⟩"

def pCoeff (c : Coeff) : String := s!"⟨{pE c.value}, {c.gamma}⟩"

def pLin (l : Lin) : String :=
  s!"⟨{pList (fun (c, i) ↦ s!"({pCoeff c}, {i})") l.terms}, {pOpt pCoeff l.constant}⟩"

def pFormula (f : Formula) : String :=
  s!"⟨{pLin f.lin}, {pList (fun (c, a, b) ↦ s!"({pCoeff c}, {pLin a}, {pLin b})") f.products}⟩"

def pGroup (g : Group) : String := s!"⟨{g.role}, {pFormula g.formula}, {g.pulls}, {pList pNat g.pairs}⟩"

def pRead : Read → String
  | .integer b => s!".integer {b}"
  | .root => ".root"
  | .scalar => ".scalar"
  | .hash => ".hash"

def pPair (p : SpecPair) : String := s!"⟨{p.logRows}, {pK p.z}⟩"

def pPort (t : PortTerm) : String := s!"⟨{t.tag}, {pLin t.value}⟩"

def pPlan (plan : SumPlan) : String :=
  s!"⟨{pList pNN plan.products}, {pList pNN plan.pairs}, " ++
    s!"{pList (pOpt fun (k, l) ↦ s!"({pK k}, {pList pNat l})") plan.groups}⟩"

def pRun (r : IndicatorRun) : String := s!"⟨{r.pair}, {pList pK r.steps}⟩"

def pFold : Fold → String
  | .values => ".values"
  | .block => ".block"

/-- The module of a fold's written-out view. -/
def specModule (label name : String) (spec : VerifierSpec) : String :=
  "module\n\npublic import Spec.Pi2.VerifierSpec\n\n/-!\n" ++
  s!"# π2: {label}'s verifier view, written out (generated)\n\n" ++
  s!"`VerifierSpec.of` of {label}'s circuit at the reference shape, evaluated and written by\n" ++
  s!"`lake exe pi2-contract-check print {label.toLower}`, checked by `lake exe pi2-contract-check`. Do not edit.\n" ++
  "-/\n\n@[expose] public section\n\nnamespace Pi2.Contract.Data\n\nopen Spec.Pi2 LeanVM.Parameters\n\n" ++
  s!"/-- {label}'s verifier view. -/\ndef {name} : VerifierSpec where\n" ++
  s!"  logN := {spec.logN}\n" ++
  s!"  logRow := {spec.logRow}\n" ++
  s!"  pairs := #{pList pPair spec.pairs.toList}\n" ++
  s!"  groups := {pList pGroup spec.groups}\n" ++
  s!"  pullLess := {pList pNat spec.pullLess}\n" ++
  s!"  c := {pList pK spec.c}\n" ++
  s!"  reads := {pList pRead spec.reads}\n" ++
  s!"  portTerms := {pList pPort spec.portTerms}\n" ++
  s!"  kappa := {pList (fun (p, k) ↦ s!"({pPair p}, {pK k})") spec.kappa}\n" ++
  s!"  ports := {spec.ports}\n" ++
  s!"  maxGamma := {spec.maxGamma}\n" ++
  s!"  sums := {pOpt pPlan spec.sums}\n" ++
  s!"  fold := {pFold spec.fold}\n" ++
  s!"  runs := {pList (pList pRun) spec.runs}\n" ++
  "\nend Pi2.Contract.Data\n\nend\n"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["print", "d8t"] =>
    IO.print (specModule "D8t" "d8tSpec" (referenceInstance .values).spec)
    return 0
  | ["print", "s32"] =>
    IO.print (specModule "S32" "s32Spec" (referenceInstance .block).spec)
    return 0
  | _ =>
    Test.runCases "pi2-contract-check" [(Fold.values, Pi2.Contract.Data.d8tSpec, "D8t"),
        (Fold.block, Pi2.Contract.Data.s32Spec, "S32")] fun (fold, spec, name) ↦ do
      IO.println name
      let ok ← IO.mkRef true
      check ok "the verifier view is the written-out one" (decide ((referenceInstance fold).spec = spec))
      check ok "the seed prefix is the name and the IV"
        (fold.graph.seedPrefix == spec.fold.name ++ (referenceInstance fold).iv)
      ok.get
