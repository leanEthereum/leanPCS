module

public import Test.Fast.Pi2Verifier
public import Test.Fast.Membership
public import Spec.Pi2.Prover
public import Spec.Pi2.Data.Setup
public import Spec.Recursion
public import Test.Fast.Packed
public import Test.Fast.Transform
import Fast.Copy

/-!
# π2 and the recursion compiled with the fast forms

π2's prover and the recursion's deployments, copied after `Test/Fast/Pi2Verifier.lean` and
`Test/Fast/Membership.lean` (`Test/Fast/Base.lean` says how); `h` and `q` on `V_m` and `D`, their entries computed by
tasks (`Test/Fast/Par.lean`), copied by hand.
-/

@[expose] public section

fast_copy_modules Spec holding Spec.Pi2.setupWords Spec.Pi2.hValues Spec.Pi2.qValues Spec.Pi2.limbwise
    Spec.Pi2.streamWith

namespace Test.Fast

open Spec.Field Spec.Keccak Spec.LeanIsa Spec.Verifier Spec Spec.Pi2

/-- A linear form with its coefficients evaluated at `γ`'s powers. -/
structure LinE where
  terms : List (E × Nat)
  constant : E

/-- `l`'s coefficients evaluated. -/
def preLin (l : Lin) (gammas : Nat → E) : LinE :=
  ⟨l.terms.map (fun (c, i) ↦ (c.eval gammas, i)), match l.constant with | none => 0 | some c => c.eval gammas⟩

/-- `Lin.eval` with the coefficients evaluated. -/
def LinE.eval (l : LinE) (cell : Nat → E) : E := l.terms.foldl (fun acc (c, i) ↦ acc + c * cell i) l.constant

theorem eval_preLin (l : Lin) (gammas cell : Nat → E) : (preLin l gammas).eval cell = l.eval cell gammas := by
  obtain ⟨terms, constant⟩ := l
  cases constant <;> simp only [preLin, LinE.eval, Lin.eval, List.foldl_map]

/-- A formula with its coefficients evaluated at `γ`'s powers. -/
structure FormulaE where
  lin : LinE
  products : List (E × LinE × LinE)

/-- `f`'s coefficients evaluated. -/
def preFormula (f : Formula) (gammas : Nat → E) : FormulaE :=
  ⟨preLin f.lin gammas, f.products.map fun (c, a, b) ↦ (c.eval gammas, preLin a gammas, preLin b gammas)⟩

/-- `Formula.eval` with the coefficients evaluated. -/
def FormulaE.eval (f : FormulaE) (cell : Nat → E) : E :=
  f.products.foldl (fun acc (c, a, b) ↦ acc + c * a.eval cell * b.eval cell) (f.lin.eval cell)

theorem eval_preFormula (f : Formula) (gammas cell : Nat → E) :
    (preFormula f gammas).eval cell = f.eval cell gammas := by
  simp only [preFormula, FormulaE.eval, Formula.eval, List.foldl_map, eval_preLin, Coeff.eval]

/-- `LinE.eval` on a row's cells `i ⊕ c ⊕ role`, read from packed words. -/
def LinE.evalAt (l : LinE) (wP : ByteArray) (i role : Nat) : E :=
  l.terms.foldl (fun acc (c, j) ↦ acc + mulEK c (kAt wP (i ^^^ (j ^^^ role)))) l.constant

/-- `FormulaE.eval` on a row's cells `i ⊕ c ⊕ role`, read from packed words. -/
def FormulaE.evalAt (f : FormulaE) (wP : ByteArray) (i role : Nat) : E :=
  f.products.foldl (fun acc (c, a, b) ↦ acc + c * a.evalAt wP i role * b.evalAt wP i role) (f.lin.evalAt wP i role)

theorem LinE.evalAt_eq (l : LinE) (wP : ByteArray) (wD : Array K) (hw : ∀ j, kAt wP j = wD.getD j 0)
    (i role : Nat) : l.evalAt wP i role = l.eval (fun c ↦ kE (wD.getD (i ^^^ (c ^^^ role)) 0)) := by
  simp only [LinE.evalAt, LinE.eval, hw, kE, mul_ofK]

theorem FormulaE.evalAt_eq (f : FormulaE) (wP : ByteArray) (wD : Array K) (hw : ∀ j, kAt wP j = wD.getD j 0)
    (i role : Nat) : f.evalAt wP i role = f.eval (fun c ↦ kE (wD.getD (i ^^^ (c ^^^ role)) 0)) := by
  simp only [FormulaE.evalAt, FormulaE.eval, LinE.evalAt_eq _ _ _ hw]

/-- `LinE.eval` on the cells `base + c`, read from packed words. -/
def LinE.evalOff (l : LinE) (wP : ByteArray) (base : Nat) : E :=
  l.terms.foldl (fun acc (c, j) ↦ acc + mulEK c (kAt wP (base + j))) l.constant

/-- `FormulaE.eval` on the cells `base + c`, read from packed words. -/
def FormulaE.evalOff (f : FormulaE) (wP : ByteArray) (base : Nat) : E :=
  f.products.foldl (fun acc (c, a, b) ↦ acc + c * a.evalOff wP base * b.evalOff wP base) (f.lin.evalOff wP base)

theorem FormulaE.evalOff_eq (f : FormulaE) (wP : ByteArray) (w : Array K) (hw : ∀ j, kAt wP j = w.getD j 0)
    (base : Nat) : f.evalOff wP base = f.eval (fun c ↦ ofK (w.getD (base + c) 0)) := by
  simp only [FormulaE.evalOff, FormulaE.eval, LinE.evalOff, LinE.eval, hw, mul_ofK]

/-- Each pair's formula with its coefficients evaluated (a task's, for `hValuesPar`). -/
def pairFormulas (c : Circuit) (gammas : Nat → E) : Array FormulaE :=
  c.pairs.map fun pr ↦ preFormula (c.formulas.getD pr.formula default) gammas

/-- Position `i`'s push (`Spec.Pi2.pushAt`) from the pairs' formulas `fs` and the packed words. -/
def hPush (c : Circuit) (gammas : Nat → E) (fs : Array FormulaE) (pairAt : Array Nat) (wP : ByteArray) (i : Nat) :
    E :=
  match pairAt.getD i 0 with
  | 0 => ofK (kAt wP i)
  | p + 1 =>
    let f := if h : p < fs.size then fs[p] else preFormula (c.formulas.getD (default : Pair).formula default) gammas
    f.evalOff wP (i / 2 ^ c.logRow * 2 ^ c.logRow)

theorem hPush_eq (c : Circuit) (gammas : Nat → E) (pairAt : Array Nat) (w : Array K) (i : Nat) :
    hPush c gammas (pairFormulas c gammas) pairAt (packK w) i = pushAt c pairAt w gammas i := by
  unfold hPush pushAt
  split
  · rename_i heq; simp only [heq, kAt_packK]
  · rename_i p heq
    have hf : (if h : p < (pairFormulas c gammas).size then (pairFormulas c gammas)[p]
        else preFormula (c.formulas.getD (default : Pair).formula default) gammas) =
        preFormula (c.formulas.getD (c.pairs.getD p default).formula default) gammas := by
      split
      · rename_i h
        simp only [pairFormulas, Array.size_map] at h
        simp [pairFormulas, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
      · rename_i h
        simp only [pairFormulas, Array.size_map] at h
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show c.pairs.size ≤ p by omega)]
    simp only [heq]
    rw [hf, FormulaE.evalOff_eq _ _ w (kAt_packK w), eval_preFormula]

/-- Position `i`'s value of `h` (`Spec.Pi2.hValues`' entry) from a task's formulas and the packed words. -/
def hPoint (c : Circuit) (gammas : Nat → E) (fs : Array FormulaE) (pairAt : Array Nat) (wP kP : ByteArray)
    (alpha : E) (i : Nat) : E :=
  let x := kE (point i)
  let sigma := kE (point (c.sigma.getD i 0))
  let p := hPush c gammas fs pairAt wP i + kE (kAt kP i)
  let wi := kE (kAt wP i)
  (wi * (alpha + sigma) + p * (alpha + x)) * ((alpha + x) * (alpha + sigma))⁻¹

/-- `Spec.Pi2.hValues`: the words packed, the positions' values by tasks, each task with its own formulas. -/
def hValuesPar (c : Circuit) (w : Array K) (alpha : E) (gammas : Nat → E) : Array E :=
  let pairAt := pairCover c
  let wP := packK w
  let kP := packK (kappaValues c)
  parOfFnLocal (n := 2 ^ c.logN) (fun _ ↦ pairFormulas c gammas) fun fs i ↦ hPoint c gammas fs pairAt wP kP alpha i.val

@[csimp] theorem hValues_eq : @Spec.Pi2.hValues = @hValuesPar := by
  funext c w alpha gammas
  simp only [Spec.Pi2.hValues, hValuesPar]
  symm
  apply parOfFnLocal_eq
  intro _ i
  simp only [hPoint, hPush_eq, kAt_packK]

/-- `Spec.Pi2.zhats` on the constants' array. -/
def zhatsA (count : Nat) (cs : Array K) (x : K) : Array K :=
  (List.range count).foldl (fun zt s ↦ let z := zt.back!; zt.push (z + cs.getD s 0 * (z * z))) #[x]

theorem zhats_eq (spec : VerifierSpec) (x : K) : zhats spec x = zhatsA spec.maxLogRows spec.c.toArray x := by
  simp only [zhats, zhatsA, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

theorem foldl_add_acc (a : Nat → K) (l : List Nat) (s : K) :
    l.foldl (fun s p ↦ s + a p) s = s + l.foldl (fun s p ↦ s + a p) 0 := by
  induction l generalizing s with
  | nil => simp only [List.foldl_nil, K.add_zero']
  | cons p l ih =>
    simp only [List.foldl_cons, ih (s + a p), K.zero_add']
    rw [ih (a p), K.add_assoc']

/-- `Σ zv · a_p` as `zv · Σ a_p`: the product distributes over the sum. -/
theorem foldl_mul_distrib (zv : K) (a : Nat → K) (l : List Nat) (s : K) :
    l.foldl (fun s p ↦ s + zv * a p) s = s + zv * l.foldl (fun s p ↦ s + a p) 0 := by
  induction l generalizing s with
  | nil => simp only [List.foldl_nil, K.mul_zero', K.add_zero']
  | cons p l ih =>
    simp only [List.foldl_cons, ih (s + zv * a p), K.zero_add']
    rw [foldl_add_acc a l (a p), K.mul_add, K.add_assoc']

/-- What a task of `qValuesPar` reads, made in the task: the groups with their formulas' coefficients evaluated, the
pairs' block sizes and constants, `Ẑ`'s recursion constants. -/
structure QEnv where
  groups : List (Nat × Array Nat × FormulaE)
  logRows : Array Nat
  zs : Array K
  cs : Array K
  maxLog : Nat

/-- A task's `QEnv`. -/
def qEnv (spec : VerifierSpec) (gammas : Nat → E) : QEnv :=
  ⟨spec.groups.map (fun g ↦ (g.role, g.pairs.toArray, preFormula g.formula gammas)), spec.pairs.map (·.logRows),
    spec.pairs.map (·.z), spec.c.toArray, spec.maxLogRows⟩

/-- `q` at the point `i` of `D` (`Spec.Pi2.qValues`' entry), from a task's environment and the packed tables. -/
def qPoint (e : QEnv) (m : Nat) (offset zvOffset : K) (wP sP kP hP : ByteArray) (alpha : E) (i : Nat) : E :=
  let x := offset + point i
  let zv := zvOffset + point (i >>> m)
  let zt := zhatsA e.maxLog e.cs x
  let inverses := batchInverse (Array.ofFn (n := e.logRows.size) fun k ↦
    zt.getD (e.logRows.getD k.val 0) 0 + e.zs.getD k.val 0)
  let wx := kAt wP i
  let pushes := e.groups.foldl (fun acc (role, pairs, fe) ↦
    let selector := zv * pairs.foldl (fun s p ↦ s + inverses.getD p 0) 0
    acc + mulKE selector (fe.evalAt wP i role + kE wx)) 0
  let p := kE wx + pushes + kE (kAt kP i)
  let (ax, asg) := (alpha + kE x, alpha + kE (kAt sP i))
  mulEK (eAt hP i * ax * asg + mulKE wx asg + p * ax) zv⁻¹

/-- `Spec.Pi2.qValues`: the tables packed, the points' values by tasks, each task with its own `QEnv`. -/
def qValuesPar (spec : VerifierSpec) (wD sD kD : Array K) (hD : Array E) (alpha : E) (gammas : Nat → E) :
    Array E :=
  let m := spec.logN
  let offset := extensionOffset m
  let zvOffset := (Spec.Membership.chain offset (m + 1)).getD m 0
  let wP := packK wD
  let sP := packK sD
  let kP := packK kD
  let hP := packE hD
  parOfFnLocal (n := 2 ^ (m + 1)) (fun _ ↦ qEnv spec gammas) fun e i ↦
    qPoint e m offset zvOffset wP sP kP hP alpha i.val

theorem inverses_eq (spec : VerifierSpec) (zt : Array K) :
    (Array.ofFn (n := (spec.pairs.map (·.logRows)).size) fun k ↦
      zt.getD ((spec.pairs.map (·.logRows)).getD k.val 0) 0 + (spec.pairs.map (·.z)).getD k.val 0) =
      spec.pairs.map fun p ↦ zt.getD p.logRows 0 + p.z := by
  apply Array.ext
  · simp
  · intro k h1 h2
    simp only [Array.size_map] at h2
    simp [Array.getD, h2]

@[csimp] theorem qValues_eq : @Spec.Pi2.qValues = @qValuesPar := by
  funext spec wD sD kD hD alpha gammas
  simp only [Spec.Pi2.qValues, qValuesPar]
  symm
  apply parOfFnLocal_eq
  intro _ i
  simp only [qPoint, qEnv, kAt_packK, eAt_packE, ← zhats_eq, inverses_eq, List.foldl_map, kE, mul_ofK, ofK_mul,
    FormulaE.evalAt_eq _ _ wD (kAt_packK wD), eval_preFormula, List.foldl_toArray, foldl_mul_distrib, K.zero_add']

/-- `Spec.Pi2.limbwise`, a task a limb. -/
def limbwisePar (f : Array K → Array K) (a : Array E) : Array E :=
  let ls := parListMap (fun l ↦ f (a.map (Spec.Membership.limbOf · l))) (List.range 3)
  Array.ofFn (n := (ls.getD 0 #[]).size) fun i ↦
    ⟨(ls.getD 0 #[]).getD i 0, (ls.getD 1 #[]).getD i 0, (ls.getD 2 #[]).getD i 0⟩

@[csimp] theorem limbwise_eq : @Spec.Pi2.limbwise = @limbwisePar := by
  funext f a
  simp only [Spec.Pi2.limbwise, limbwisePar, parListMap_eq]
  rfl

/-- `Spec.Pi2.setupWords`: the points by tasks, the transform on packed words. -/
def setupWordsPar (c : Circuit) : Vector K (2 ^ c.setupShape.n) :=
  let values : Array K := parOfFn (n := 2 ^ c.logN) fun i ↦ point (c.sigma.getD i.val 0)
  let words := subsetSums c.logN (coefficientsK c.logN 0 values)
  ⟨parOfFn (n := 2 ^ c.setupShape.n) fun i ↦ words.getD i.val 0, by simp [parOfFn_eq]⟩

@[csimp] theorem setupWords_eq : @Spec.Pi2.setupWords = @setupWordsPar := by
  funext c
  simp only [Spec.Pi2.setupWords, setupWordsPar, parOfFn_eq, coefficientsK_eq]
  rfl

/-- `Spec.Pi2.quotientWords`, its entries computed by tasks. -/
def quotientWordsPar (m : Nat) (hC qC : Array E) : Array K :=
  let n := 2 ^ m
  let hh := Spec.Membership.mulX hC
  parOfFn (n := 16 * n) fun j ↦
    let (slot, k) := (j.val / n, j.val % n)
    let l := slot / 4
    if l < 3 ∧ slot % 4 = 0 then Spec.Membership.limbOf (hh.getD k 0) l
    else if l < 3 ∧ (slot % 4 = 1 ∨ slot % 4 = 2) then Spec.Membership.limbOf (qC.getD ((slot % 4 - 1) * n + k) 0) l
    else 0

@[csimp] theorem quotientWords_eq : @Spec.Pi2.quotientWords = @quotientWordsPar := by
  funext m hC qC
  simp only [Spec.Pi2.quotientWords, quotientWordsPar, parOfFn_eq]

/-- `Spec.Pi2.stackOf`: the words themselves when they are `2^n`. -/
def stackOfPar (n : Nat) (words : Array K) : Vector K (2 ^ n) :=
  if h : words.size = 2 ^ n then ⟨words, h⟩ else Vector.ofFn fun i ↦ words.getD i.val 0

@[csimp] theorem stackOf_eq : @Spec.Pi2.stackOf = @stackOfPar := by
  funext n words
  simp only [Spec.Pi2.stackOf, stackOfPar]
  split
  · rename_i h
    apply Vector.ext
    intro i hi
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show i < words.size by omega)]
  · rfl

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `Spec.Pi2.streamWith`, the transforms that do not wait for a challenge computed by tasks, together. -/
def streamWithPar (inst : Instance) (claim reads : Bytes) (w : Array K) :
    m (Option (Bytes × Spec.LeanPcs.Prover.Committed inst.circuit.witnessShape ×
      Spec.LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Spec.Frame.logInvRate⟩)) := do
  let c := inst.circuit
  let spec := inst.spec
  let mm := c.logN
  let n := 2 ^ mm
  let qv := (stackVars mm).2.1
  let offset := extensionOffset mm
  let seed ← Spec.keccak256With π (spec.fold.name ++ inst.iv ++ claim)
  let wNovelT := Task.spawn fun _ ↦ coefficientsK mm 0 (Spec.Membership.padTo w n)
  let sWordsT := Task.spawn fun _ ↦ (setupWords c).toArray
  let sigmaNovelT := Task.spawn fun _ ↦
    coefficientsK mm 0 (parOfFn (n := n) fun i ↦ point (c.sigma.getD i.val 0))
  let kappaNovelT := Task.spawn fun _ ↦ coefficientsK mm 0 (kappaValues c)
  let wNovel := wNovelT.get
  let wWords := subsetSums mm wNovel
  let sWords := sWordsT.get
  let sigmaNovel := sigmaNovelT.get
  let kappaNovel := kappaNovelT.get
  let onD := fun (novel : Array K) ↦ valuesK (mm + 1) offset (Spec.Membership.padTo novel (2 * n))
  let wDT := Task.spawn fun _ ↦ onD wNovel
  let sDT := Task.spawn fun _ ↦ onD sigmaNovel
  let kDT := Task.spawn fun _ ↦ onD kappaNovel
  let run : ChanM m (Spec.LeanPcs.Prover.Committed c.witnessShape ×
      Spec.LeanPcs.Prover.Committed ⟨qv, Spec.Frame.logInvRate⟩) := do
    send reads
    let some wCom ← liftChan (Spec.LeanPcs.Prover.commit π c.witnessShape (stackOf c.witnessShape.n wWords)) | failure
    send (Spec.LeanPcs.digestBytes wCom.commitment.root ++ Spec.Pi1.scalarBytes wCom.commitment.oodValue)
    let alpha ← sampleWith π
    let gamma ← sampleWith π
    let gammas := at! (powers gamma (spec.maxGamma + 1))
    let hC := limbwise (coefficientsK mm 0) (hValues c w alpha gammas)
    let qD := qValues spec wDT.get sDT.get kDT.get (limbwise onD hC) alpha gammas
    let qC := limbwise (coefficientsK (mm + 1) offset) qD
    let some qCom ← liftChan (Spec.LeanPcs.Prover.commit π ⟨qv, Spec.Frame.logInvRate⟩
        (stackOf qv (quotientWords mm hC qC)))
      | failure
    send (Spec.LeanPcs.digestBytes qCom.commitment.root ++ Spec.Pi1.scalarBytes qCom.commitment.oodValue)
    let t ← sampleWith π
    foldStage π ⟨spec, publicScalars spec claim reads, alpha, gamma, t⟩ spec.fold
      ⟨mm, c.logRow, wWords, sWords, digits t mm⟩
    return (wCom, qCom)
  return (← (run.run (Chan.init seed [])).run).map fun ((wCom, qCom), chan) ↦ (chan.data, wCom, qCom)

end With

@[csimp] theorem streamWith_eq : @Spec.Pi2.streamWith = @streamWithPar := by
  funext m _ π inst claim reads w
  simp only [Spec.Pi2.streamWith, streamWithPar, coefficientsK_fun, valuesK_fun, get_spawn, parOfFn_eq]
  rfl

end Test.Fast

/-- info: 'Test.Fast.hValues_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.hValues_eq

/-- info: 'Test.Fast.qValues_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.qValues_eq

/-- info: 'Test.Fast.limbwise_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.limbwise_eq

/-- info: 'Test.Fast.streamWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.streamWith_eq

fast_copy_modules_complete Spec

/-- info: 'Test.Fast.quotientWords_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.quotientWords_eq

/-- info: 'Test.Fast.stackOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.stackOf_eq

/-- info: 'Test.Fast.setupWords_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.setupWords_eq
