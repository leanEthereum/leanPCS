module

public import Test.Fast.Whir
public import Test.Fast.Packed

/-!
# leanPCS's commitment on packed codewords

`Spec.LeanPcs.Prover.commit` encodes the stack's 64 lanes (`stackCodes`, the additive NTT) and keeps the codewords in
its
tree's word: `2^(n−6+R)` words a lane, boxed. Here the transform runs on packed words (`nttStageP`, a stage's two
tables written by `fillW`), and the codewords stay packed (`stackWordP`): each read is the statement's
(`kAt_nttStageP`, `kAt_stackCodesP`), so the word is the statement's (`stackWordP_eq`).
-/

namespace Test.Fast

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Semantics (KeccakState)
open Spec.LeanPcs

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

/-- Lane `u`'s codeword, packed (`stackCodes`' entry). -/
def laneCodeP (μ R : Nat) (stack : ByteArray) (tws : Array (Array K)) (u : Nat) : ByteArray :=
  let κ := μ - 6
  nttGoP tws κ R κ (fillK (2 ^ (κ + R)) fun p ↦ kAt stack (p % 2 ^ κ + 2 ^ κ * u))

/-- Sixteen lanes from `16 b`, a task each. -/
def laneGroupP (μ R : Nat) (stack : ByteArray) (tws : Array (Array K)) (b : Nat) : Array ByteArray :=
  parOfFnEach (n := 16) fun u ↦ laneCodeP μ R stack tws (16 * b + u.val)

/-- The codewords of the stack's 64 lanes (`stackCodes`), packed, from the packed stack: four groups of sixteen
lanes, one after the other, a task a lane (the transforms' tables of sixteen lanes at once, not 64). -/
def stackCodesP (μ R : Nat) (stack : ByteArray) : Array ByteArray :=
  let tws := nttTwiddles (μ - 6 + R) (μ - 6)
  let g0 := laneGroupP μ R stack tws 0
  let g1 := laneGroupP μ R stack tws 1
  let g2 := laneGroupP μ R stack tws 2
  let g3 := laneGroupP μ R stack tws 3
  g0 ++ g1 ++ g2 ++ g3

theorem stackCodesP_eq (μ R : Nat) (stack : ByteArray) :
    stackCodesP μ R stack = Array.ofFn (n := 64) fun u ↦
      laneCodeP μ R stack (nttTwiddles (μ - 6 + R) (μ - 6)) u.val := by
  simp only [stackCodesP, laneGroupP, parOfFnEach_eq]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_append, Array.size_ofFn] at h1
    simp only [Array.getElem_ofFn]
    by_cases a : i < 16
    · simp [Array.getElem_append_left, a]
    · by_cases b : i < 32
      · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_left (by simp; omega),
          Array.getElem_append_right (by simp; omega)]
        simp; congr 1; omega
      · by_cases c : i < 48
        · rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by simp; omega)]
          simp; congr 1; omega
        · rw [Array.getElem_append_right (by simp; omega)]
          simp; congr 1; omega

theorem getD_ofFn_any {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> rfl

theorem kAt_stackCodesP (μ R : Nat) (stack : Array K) (u : Nat) (hu : u < 64) (p : Nat) :
    kAt ((stackCodesP μ R (packK stack)).getD u ByteArray.empty) p =
      ((stackCodes μ R 64 stack).getD u #[]).getD p 0 := by
  simp only [stackCodesP_eq, laneCodeP, stackCodes, ntt, getD_ofFn_any, hu, dite_true]
  apply kAt_nttGoP
  intro j
  simp only [kAt_fillK, getD_ofFn_any, kAt_packK, Nat.mod_lt _ (Nat.two_pow_pos _), dite_eq_ite]
  split <;> rfl

/-- The stack's level-0 word on packed codewords (`stackWordFast`'s). -/
def stackWordP (codes : Array ByteArray) (p : Nat) : List K :=
  (List.range 64).map fun u ↦ kAt (codes.getD u ByteArray.empty) p

theorem stackWordP_eq (μ R : Nat) (stack : Array K) :
    stackWordP (stackCodesP μ R (packK stack)) = stackWordFast μ R 64 stack := by
  funext p
  have hs : (stackCodes μ R 64 stack).size = 64 := by simp only [stackCodes, Array.size_ofFn]
  simp only [stackWordP, stackWordFast, stackWordFast.stackWordOf]
  refine List.ext_getElem (by simp [hs]) fun u h _ ↦ ?_
  have hu : u < 64 := by simpa using h
  simp only [List.getElem_map, List.getElem_range]
  rw [kAt_stackCodesP μ R stack u hu p]
  simp [Array.getD_eq_getD_getElem?, hs, hu]

/-- `Spec.LeanPcs.Prover.commit` on packed codewords (`stackWordP`). -/
def commitP {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState) (shape : Spec.LeanPcs.Shape)
    (words : Vector K (2 ^ shape.n)) : M (Option (Spec.LeanPcs.Prover.Committed shape)) := do
  let some (first :: _) := ladder shape.n shape.logInvRate | pure none
  let codes := stackCodesP shape.n shape.logInvRate (packK words.toArray)
  let tree ← Spec.LeanPcs.Prover.buildTreeM π (levelHeight shape.n first.whir) (stackWordP codes)
  return some ⟨words, ⟨tree.root⟩, tree⟩

@[csimp] theorem commit_eqP : @Spec.LeanPcs.Prover.commit = @commitP := by
  funext M _ π shape words
  simp only [Spec.LeanPcs.Prover.commit, commitP, stackWordP_eq]
  cases ladder shape.n shape.logInvRate with
  | none => rfl
  | some l => cases l <;> rfl

end

end Test.Fast

/-- info: 'Test.Fast.commit_eqP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.commit_eqP
