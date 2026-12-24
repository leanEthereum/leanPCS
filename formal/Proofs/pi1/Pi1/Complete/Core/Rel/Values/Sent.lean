-- New here: the honest values at `t`, split (the tables' values, then seven), at the verifier's digits and weights.
module

public import Pi1.Complete.Core.Rel.Values.Layout
public import Pi1.Complete.Core.Rel.Count

/-!
# The values at `t`, split

`Spec.Pi1.Prover.valuesAt` is the tables' values (`tableValuesOf`) then seven (`sevenOf`: the memory's final count,
the address, the memory's pull fingerprint, the bytecode's final count and pull fingerprint, the heap's and the
constraint quotient's values) at its own digits of `t` (`proverDigits`), which are the verifier's (`digitsAt`,
**`proverDigits_eq`**), with its own bus weights (`eqTableE`), which are the verifier's (`eqKernel_eq_eqTableE`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Core.Values

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code

/-! ## The digits -/

/-- **The prover's digits of `t`** (`valuesAt`'s `w`). -/
def proverDigits (t : E) (n : Nat) : List E :=
  ((List.range n).foldl (fun (acc : Array E) _ ↦
    acc.push (match acc.back? with | some x => x * x + x | none => t)) #[]).toList

/-- The prover's step and the verifier's (`successorsTakeE`'s) keep the same array, the verifier's next digit the
square-plus-itself of the last. -/
def DigitsInv (t : E) (acc : Array E) (accV : Array E × E) : Prop :=
  acc = accV.1 ∧ ((acc.back? = none ∧ accV.2 = t) ∨ ∃ x, acc.back? = some x ∧ accV.2 = x * x + x)

theorem digitsInv_foldl (t : E) : ∀ (l : List Nat) (acc : Array E) (accV : Array E × E), DigitsInv t acc accV →
    DigitsInv t (l.foldl (fun (acc : Array E) _ ↦ acc.push (match acc.back? with | some x => x * x + x | none => t))
      acc) (l.foldl (fun (acc : Array E × E) _ ↦ (acc.1.push acc.2, acc.2 * acc.2 + acc.2)) accV)
  | [], _, _, h => h
  | _ :: l, acc, accV, ⟨h1, h2⟩ => by
    have hv : (match acc.back? with | some x => x * x + x | none => t) = accV.2 := by
      rcases h2 with ⟨hb, ht⟩ | ⟨x, hb, hx⟩
      · rw [hb, ht]
      · rw [hb, hx]
    refine digitsInv_foldl t l _ _ ⟨?_, Or.inr ⟨accV.2, ?_, rfl⟩⟩
    · dsimp only
      rw [hv, h1]
    · dsimp only
      rw [hv, Array.back?_push]

/-- **The prover's digits are the verifier's.** -/
theorem proverDigits_eq (t : E) (n : Nat) : proverDigits t n = digitsE t n := by
  unfold proverDigits digitsE successorsTakeE
  split_ifs with hn
  · subst hn
    rfl
  · exact congrArg Array.toList (digitsInv_foldl t (List.range n) #[] (#[], t) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).1

/-! ## The weights -/

theorem eqKernel_eq_eqTableE : ∀ (r : List E) (acc : Array E),
    r.foldl (fun out x ↦ out.map (· * (1 + x)) ++ out.map (· * x)) acc =
      r.foldl (fun acc x ↦ Array.ofFn (n := 2 * acc.size) fun k ↦
        if k.val < acc.size then acc.getD k.val 0 * (1 + x) else acc.getD (k.val - acc.size) 0 * x) acc
  | [], _ => rfl
  | x :: r, acc => by
    simp only [List.foldl_cons]
    rw [eqKernel_eq_eqTableE r]
    congr 1
    apply Array.ext
    · simp [two_mul]
    · intro k h1 _
      simp only [Array.getElem_append, Array.size_map, Array.getElem_map, Array.getElem_ofFn,
        Array.getD_eq_getD_getElem?]
      split_ifs with hk
      · simp [Array.getElem?_eq_getElem hk]
      · have : k - acc.size < acc.size := by simp at h1; omega
        simp [Array.getElem?_eq_getElem this]

/-- **The verifier's bus weights are the prover's.** -/
theorem uniEqKernel_eq (alphas : List E) : UniStatement.eqKernel alphas = eqTableE alphas :=
  eqKernel_eq_eqTableE alphas #[1]

theorem default_E : (default : E) = 0 := rfl

theorem getElem!_toList (a : Array E) (i : Nat) : a.toList[i]! = a.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, getElem!_def, List.getElem?_toArray]
  rcases a[i]? with _ | x <;> rfl

theorem list_getElem!_eq (w : List E) (i : Nat) : w[i]! = w.getD i 0 := by
  rw [getElem!_def, List.getD_eq_getElem?_getD]
  rcases w[i]? with _ | x <;> rfl

/-! ## The values, split -/

/-- **The tables' values at `t`** (`valuesAt`'s first part) at the digits `w`. -/
def tableValuesOf (shape : Shape) (c1 : Array K) (alphas : List E) (beta : E) (w : List E) : List E :=
  let weights := eqTableE alphas
  let c1Layout := StackLayout.new (c1Columns shape)
  KeccakVm.tables.flatMap fun table ↦
    let at_ := (Array.range table.width).map fun c ↦ mleB (stackK c1Layout c1 (.table table.opcode c)) w
    let sentCols := sentColumns table
    let sent : Array Bool := Array.ofFn (n := table.width) fun c ↦ sentCols.contains c.val
    let fp := fun tuple ↦ fingerprintAt tuple weights beta fun c ↦ at_.getD c 0
    sentCols.map (at_.getD · 0) ++ (table.flushes.pull.zip table.flushes.push).flatMap fun (pulled, pushed) ↦
      (if readsUnsent pulled sent then [fp pulled] else []) ++
        (if readsUnsent (flushDifference pushed pulled) sent then [fp pushed] else [])

/-- The memory's final count at `t`. -/
def memoryFinalAt (shape : Shape) (c1 : Array K) (w : List E) : E :=
  mleB (stackK (StackLayout.new (c1Columns shape)) c1 (.memory 3)) w

/-- The memory's limb `k` at `t`. -/
def memoryAt (shape : Shape) (c1 : Array K) (w : List E) (k : Nat) : E :=
  mleB (stackK (StackLayout.new (c1Columns shape)) c1 (.memory k)) w

/-- The address at `t`. -/
def addressAt (shape : Shape) (setup : Array K) (w : List E) : E :=
  mleB (stackK (StackLayout.new (setupColumns shape)) setup .address) w

/-- The bytecode's final count at `t`. -/
def bytecodeFinalAt (shape : Shape) (c1 : Array K) (w : List E) : E :=
  mleB (stackK (StackLayout.new (c1Columns shape)) c1 .bytecodeFinal) w

/-- Slot `s` of the bytecode's tuples at `t`. -/
def slotAtT (shape : Shape) (setup : Array K) (w : List E) (s : Nat) : E :=
  let tuple := stackK (StackLayout.new (setupColumns shape)) setup .bytecodeTuple
  mleB (Array.ofFn (n := 2 ^ shape.logBytecode) fun k ↦ tuple.getD (s + 16 * k.val) 0) w

/-- **The seven values after the tables'** (`valuesAt`'s second part) at the digits `w`. -/
def sevenOf (shape : Shape) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta : E) (w : List E) :
    List E :=
  let weights := eqTableE alphas
  let c1Layout := StackLayout.new (c1Columns shape)
  let setupLayout := StackLayout.new (setupColumns shape)
  let c2Layout := c2.layout shape
  let memAt := (List.range 4).map fun k ↦ mleB (stackK c1Layout c1 (.memory k)) w
  let addressAt := mleB (stackK setupLayout setup .address) w
  let memoryPull := memoryPrint weights beta addressAt (memAt.getD 3 0) (memAt.take 3)
  let finalAt := mleB (stackK c1Layout c1 .bytecodeFinal) w
  let tuple := stackK setupLayout setup .bytecodeTuple
  let lb := shape.logBytecode
  let slotAt := fun s ↦ mleB (Array.ofFn (n := 2 ^ lb) fun k ↦ tuple.getD (s + 16 * k.val) 0) w
  let bytecodePull := (List.range 16).foldl (fun acc s ↦
    if s = 2 then acc else acc + weights.getD s 0 * slotAt s) (beta + weights.getD 2 0 * finalAt)
  let heapAt := mleLimbs c2Layout c2.words .heap w
  let (constraintAt, _) := c2.constraintChunks.zipIdx.foldl (fun (sum, factor) (e, c) ↦
    (sum + factor * mleLimbs c2Layout c2.words (.constraintQuotient c) w, factor * w.getD e 0)) ((0 : E), (1 : E))
  [memAt.getD 3 0, addressAt, memoryPull, finalAt, bytecodePull, heapAt, constraintAt]

/-- The digits' count the verifier and the prover take. -/
def digitCount (shape : Shape) : Nat := max shape.heap.h (shape.constraintVars + 4) + 2

/-- **The honest values split**: the tables', then seven, at the prover's digits. -/
theorem valuesAt_split (trace : Trace) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta t : E) :
    valuesAt trace c1 setup c2 alphas beta t =
      tableValuesOf trace.shape c1 alphas beta (proverDigits t (digitCount trace.shape)) ++
        sevenOf trace.shape c1 setup c2 alphas beta (proverDigits t (digitCount trace.shape)) := rfl

theorem length_sevenOf (shape : Shape) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta : E)
    (w : List E) : (sevenOf shape c1 setup c2 alphas beta w).length = 7 := rfl

/-- **The tables' values are as many as the verifier reads**, given the evaluated `readsAgree`. -/
theorem length_tableValuesOf (h : readsAgree = true) (trace : Trace) (c1 setup : Array K) (c2 : C2Data)
    (alphas : List E) (beta t : E) :
    (tableValuesOf trace.shape c1 alphas beta (proverDigits t (digitCount trace.shape))).length =
      (tables.map tableReadsE).sum := by
  have h1 := valuesAt_length h trace c1 setup c2 alphas beta t
  rw [valuesAt_split, List.length_append, length_sevenOf] at h1
  omega

/-- **The seven values the verifier reads after the tables'.** -/
theorem drop_valuesAt (h : readsAgree = true) (trace : Trace) (c1 setup : Array K) (c2 : C2Data)
    (alphas : List E) (beta t : E) :
    (valuesAt trace c1 setup c2 alphas beta t).drop (tables.map tableReadsE).sum =
      sevenOf trace.shape c1 setup c2 alphas beta (proverDigits t (digitCount trace.shape)) := by
  rw [valuesAt_split, ← length_tableValuesOf h trace c1 setup c2 alphas beta t, List.drop_left]

end Pi1.Complete.Core.Values

end

/-- info: 'Pi1.Complete.Core.Values.proverDigits_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.proverDigits_eq

/-- info: 'Pi1.Complete.Core.Values.uniEqKernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.uniEqKernel_eq

/-- info: 'Pi1.Complete.Core.Values.drop_valuesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.drop_valuesAt
