module

public import Test.Fast.Base
public import Test.Fast.Packed

/-!
# leanPCS's commitment on packed codewords

`LeanPcs.Prover.commit` encodes the stack's 64 lanes (`stackCodes`, the additive NTT) and keeps the codewords in its
tree's word: `2^(n−6+R)` words a lane, boxed. Here the transform runs on packed words (`nttStageP`, a stage's two
tables written by `fillW`), and the codewords stay packed (`stackWordP`): each read is the statement's
(`kAt_nttStageP`, `kAt_stackCodesP`), so the word is the statement's (`stackWordP_eq`).
-/

namespace Test.Fast

open LeanVM.Parameters LeanVM.Prover LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanPcs

@[expose] public section

/-- The words `f 0, …, f (n − 1)` of `K`, packed in one pass. -/
@[inline] def fillK (n : Nat) (f : Nat → K) : ByteArray :=
  fillW (fun i ↦ (f i).lane) n 0 (ByteArray.emptyWithCapacity (8 * n))

theorem kAt_fillK (n : Nat) (f : Nat → K) (i : Nat) : kAt (fillK n f) i = if i < n then f i else 0 := by
  simp only [kAt, fillK]
  rw [wordAt_fillW _ _ _ _ _ 0 i rfl (size_empty_cap _)]
  simp only [Nat.not_lt_zero, ite_false, Nat.zero_add, Nat.sub_zero]
  split <;> rfl

/-- `nttStage.nttStageAt` on packed words. -/
def nttStageP (N pi pi1 : Nat) (tw : Array K) (a : ByteArray) : ByteArray :=
  let half := fillK (2 ^ (N - 1)) fun q ↦
    let b := q / pi
    tw.getD b 0 * kAt a (b * pi1 + pi + q % pi)
  fillK (2 ^ N) fun p ↦
    let b := p / pi1
    let r := p % pi1
    let j := r % pi
    let lo := b * pi1 + j
    let u := kAt a lo + kAt half (b * pi + j)
    if r < pi then u else u + kAt a (lo + pi)

theorem getD_ofFn_K {n : Nat} (f : Fin n → K) (i : Nat) :
    (Array.ofFn f).getD i 0 = if h : i < n then f ⟨i, h⟩ else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> rfl

theorem kAt_nttStageP (N pi pi1 : Nat) (tw : Array K) (a : ByteArray) (A : Array K)
    (ha : ∀ i, kAt a i = A.getD i 0) (i : Nat) :
    kAt (nttStageP N pi pi1 tw a) i = (nttStage.nttStageAt N pi pi1 tw A).getD i 0 := by
  simp only [nttStageP, nttStage.nttStageAt, kAt_fillK, getD_ofFn_K, ha, dite_eq_ite]

/-- `ntt.go`'s stages on packed words. -/
def nttGoP (tws : Array (Array K)) (κ R : Nat) : Nat → ByteArray → ByteArray
  | 0, a => a
  | i + 1, a => nttGoP tws κ R i (nttStageP (κ + R) (2 ^ i) (2 ^ (i + 1)) (tws.getD i #[]) a)

theorem kAt_nttGoP (tws : Array (Array K)) (κ R : Nat) :
    ∀ i (a : ByteArray) (A : Array K), (∀ j, kAt a j = A.getD j 0) →
      ∀ j, kAt (nttGoP tws κ R i a) j = (ntt.go tws κ R i A).getD j 0
  | 0, _, _, ha, j => ha j
  | i + 1, a, A, ha, j => kAt_nttGoP tws κ R i _ _ (kAt_nttStageP _ _ _ _ a A ha) j

/-- The codewords of the stack's 64 lanes (`stackCodes`), packed, from the packed stack: a task a lane. -/
def stackCodesP (μ R : Nat) (stack : ByteArray) : Array ByteArray :=
  let κ := μ - 6
  let tws := nttTwiddles (κ + R) κ
  parOfFnEach (n := 64) fun u ↦
    nttGoP tws κ R κ (fillK (2 ^ (κ + R)) fun p ↦ kAt stack (p % 2 ^ κ + 2 ^ κ * u.val))

theorem getD_ofFn_any {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> rfl

theorem kAt_stackCodesP (μ R : Nat) (stack : Array K) (u : Nat) (hu : u < 64) (p : Nat) :
    kAt ((stackCodesP μ R (packK stack)).getD u ByteArray.empty) p = ((stackCodes μ R stack).getD u #[]).getD p 0 := by
  simp only [stackCodesP, stackCodes, parOfFnEach_eq, ntt, getD_ofFn_any, hu, dite_true]
  apply kAt_nttGoP
  intro j
  simp only [kAt_fillK, getD_ofFn_any, kAt_packK, Nat.mod_lt _ (Nat.two_pow_pos _), dite_eq_ite]
  split <;> rfl

/-- The stack's level-0 word on packed codewords (`stackWordFast`'s). -/
def stackWordP (codes : Array ByteArray) (p : Nat) : List K :=
  ((List.range 64).map fun u ↦ kAt (codes.getD u ByteArray.empty) p).reverse

theorem stackWordP_eq (μ R : Nat) (stack : Array K) :
    stackWordP (stackCodesP μ R (packK stack)) = stackWordFast μ R stack := by
  funext p
  show ((List.range 64).map _).reverse =
    ((List.range 64).map fun u ↦ ((stackCodes μ R stack).getD u #[]).getD p 0).reverse
  rw [List.map_congr_left (fun u hu ↦ kAt_stackCodesP μ R stack u (List.mem_range.mp hu) p)]

/-- `LeanPcs.Prover.commit` on packed codewords (`stackWordP`). -/
def commitP {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState) (shape : LeanPcs.Shape)
    (words : Vector K (2 ^ shape.n)) : M (Option (LeanPcs.Prover.Committed shape)) := do
  let some (first :: _) := ladder shape.n shape.logInvRate | pure none
  let codes := stackCodesP shape.n shape.logInvRate (packK words.toArray)
  let tree ← LeanPcs.Prover.buildTreeM π (levelHeight shape.n first.whir) (stackWordP codes)
  let oodPoint ← oodPointWith π shape tree.root
  let oodValue := mleKA words.toArray oodPoint
  return some ⟨words, ⟨tree.root, oodValue⟩, tree⟩

@[csimp] theorem commit_eqP : @LeanPcs.Prover.commit = @commitP := by
  rw [commit_eq]
  funext M _ π shape words
  simp only [commitPar, commitP, stackWordP_eq]
  cases ladder shape.n shape.logInvRate with
  | none => rfl
  | some l => cases l <;> rfl

end

end Test.Fast

/-- info: 'Test.Fast.commit_eqP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.commit_eqP
