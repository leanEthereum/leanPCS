module

public import Spec.Prover.Whir
public import Spec.Prover.Script
public import Spec.Prover.Run
public import LeanVM.Protocol.EndToEnd.Complete.Sumcheck
public import LeanPcs.Protocol.WithHash
public import LeanVM.Protocol.Whir.Complete.Opening
import LeanVM.Prover.Mle
import LeanVM.Prover.WhirTables
import LeanVM.ToMathlib.Array
public import LeanPcs.Protocol.Compile.Prover
public import LeanPcs.Protocol.Compile.Prog

/-!
# The executable weight table is the specification's

`toList_basisTableA`: the executable weight table of the out-of-domain claim is the specification's.
leanPCS's completeness and zero knowledge read it (`LeanPcs.Complete.Levels`, `LeanPcs.Zk.Alg.Lines`).
-/


open LeanVM.Prover

namespace LeanPcs.WhirProver
open LeanVM.Prover

@[expose] public section

/-!
## The weight table of the out-of-domain claim

`toList_basisTableA`: the executable `basisTableA μ [s] [.ood z value]` is the specification's
`basisTable μ [s] [(ClaimDesc.ood z value).denote]`. On the cube, the claim's weight is the
equality kernel of `z` on the whole stack. The scatter adds it in place (`addSlice_spec`). A point
of another length adds the weight's formula everywhere (`addFull`).
-/

namespace Enc

open LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanVM.Protocol
  LeanPcs.Field
open Finset LeanVM.Protocol.EndToEnd

/-! ### Scatter -/

theorem ite_T {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_F {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem getD_modify_E (a : Array E) (i j : ℕ) (f : E → E) (hj : j < a.size) :
    (a.modify i f).getD j 0 = if i = j then f (a.getD j 0) else a.getD j 0 := by
  have hj' : j < (a.modify i f).size := by simpa using hj
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Array.getElem?_eq_getElem hj,
    Option.getD_some, Array.getElem_modify]

theorem addSlice_spec (off : ℕ) (vals : Array E) (s : E) : ∀ (n : ℕ) (acc : Array E),
    (addSlice off vals s n acc).size = acc.size ∧
    ∀ y < acc.size, (addSlice off vals s n acc).getD y 0 =
      acc.getD y 0 + if off ≤ y ∧ y < off + n then s * vals.getD (y - off) 0 else 0
  | 0, acc => ⟨rfl, fun y _ ↦ by simp [addSlice]⟩
  | n + 1, acc => by
    obtain ⟨h1, h2⟩ := addSlice_spec off vals s n (acc.modify (off + n) (· + s * vals.getD n 0))
    refine ⟨by rw [addSlice, h1, Array.size_modify], fun y hy ↦ ?_⟩
    rw [addSlice, h2 y (by simpa using hy), getD_modify_E _ _ _ _ hy]
    by_cases hyn : off + n = y
    · subst hyn
      simp only [↓reduceIte, Nat.add_sub_cancel_left]
      rw [ite_F (by omega), ite_T (by omega)]
      ring
    · simp only [hyn, ↓reduceIte]
      congr 1
      by_cases hc : off ≤ y ∧ y < off + n
      · rw [ite_T hc, ite_T (by omega)]
      · rw [ite_F hc, ite_F (by omega)]

theorem cubePoint_eq (m y : ℕ) : cubePoint m y = boolPoint m y := rfl

theorem addFull_spec (μ : ℕ) (w : List E → E) (s : E) (acc : Array E) :
    (addFull μ w s acc).size = acc.size ∧
      ∀ y < acc.size, (addFull μ w s acc).getD y 0 = acc.getD y 0 + s * w (boolPoint μ y) :=
  ⟨by simp [addFull], fun y hy ↦ by rw [addFull, Array.getD_ofFn _ hy, cubePoint_eq]⟩

theorem addClaim_ood_spec {μ : ℕ} (s : E) (z : List E) (value : E) (acc : Array E)
    (hs : acc.size = 2 ^ μ) :
    (addClaim μ acc s (.ood z value)).size = 2 ^ μ ∧ ∀ y < 2 ^ μ, (addClaim μ acc s (.ood z value)).getD y 0 =
      acc.getD y 0 + s * (ClaimDesc.ood z value).denote.1 (boolPoint μ y) := by
  simp only [addClaim]
  split
  next hz =>
    obtain ⟨h1, h2⟩ := addSlice_spec 0 (eqTable z) s (eqTable z).size acc
    refine ⟨by rw [h1, hs], fun y hy ↦ ?_⟩
    have hy' : y < (eqTable z).size := by rw [size_eqTable, hz]; exact hy
    rw [h2 y (by rw [hs]; exact hy), ite_T ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero,
      Enc.getD_eqTable_eqKernel, Complete.getD_eqKernel _ _ (by rw [hz]; exact hy), hz]
    simp only [ClaimDesc.denote]
    rw [eqEval_comm]
  · obtain ⟨h1, h2⟩ := addFull_spec μ (ClaimDesc.ood z value).denote.1 s acc
    exact ⟨by rw [h1, hs], fun y hy ↦ h2 y (by rw [hs]; exact hy)⟩

/-- The weight of the out-of-domain claim on the cube, by scatter. -/
theorem basisNat_getD (μ : ℕ) (s : E) (z : List E) (value : E) {y : ℕ} (hy : y < 2 ^ μ) :
    (basisNat μ [s] [.ood z value]).getD y 0 =
      batchedBasis [s] [(ClaimDesc.ood z value).denote] (boolPoint μ y) := by
  obtain ⟨_, h⟩ := addClaim_ood_spec (μ := μ) s z value (Array.replicate (2 ^ μ) 0) (by simp)
  rw [basisNat, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, h y hy,
    batchedBasis]
  simp [hy, dot_cons]

/-- **The weight table of the starting claim**, by scatter, is the specification's. -/
theorem toList_basisTableA (μ : ℕ) (s : E) (z : List E) (value : E) :
    (basisTableA μ [s] [.ood z value]).toList = basisTable μ [s] [(ClaimDesc.ood z value).denote] := by
  have hsz : (basisTableA μ [s] [.ood z value]).size = 2 ^ μ := by
    unfold basisTableA; split <;> simp
  refine Enc.list_ext_getD (by simp [hsz, basisTable]) fun i hi ↦ ?_
  have hi' : i < 2 ^ μ := by simpa [hsz] using hi
  rw [Enc.toList_getD_E, basisTable, getD_tableOf _ _ _ hi', basisTableA]
  split
  next h6 =>
    rw [Array.getD_ofFn _ hi']
    simp only
    obtain ⟨n, rfl⟩ : ∃ n, μ = 6 + n := ⟨μ - 6, by omega⟩
    rw [show (6 + n - 6) = n by omega]
    have hy : i / 2 ^ 6 + 2 ^ n * (i % 2 ^ 6) < 2 ^ (6 + n) := by
      have := rotIndex_lt (k := 6) (n := n) hi'
      rwa [rotIndex, Nat.add_comm n 6] at this
    rw [basisNat_getD _ _ _ _ hy]
    have hb := boolPoint_rotIndex 6 n i hi'
    rw [Nat.add_comm n 6] at hb
    rw [← hb]
    rfl
  · rw [Array.getD_ofFn _ hi']
    simp only [cubePoint_eq]
    rfl

end Enc

end

end LeanPcs.WhirProver
