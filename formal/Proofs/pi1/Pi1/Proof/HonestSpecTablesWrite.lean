module

public import Spec.Pi1.Prover.Tables
public import Pi1.Proof.Honest
public import Pi1.Proof.HonestSpecTablesTrace

/-!
# The Spec prover's writes are the model's

The Spec prover writes a column into an array (`Prover.write`, `Array.set!`), and the model writes it into a function
(`put`). An array of `n` words agrees with a function below `n` (`Agrees`). A write keeps the agreement
(`Agrees.write`), and so do the writes of the limbs in basis `B` (`Agrees.writeBasis`) and on the coset
(`Agrees.writeCoset`). A write past the end of the array does not change the array, and the model writes such a word
at an index of `n` or more.
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## Arrays -/

theorem getD_append_replicate (A : Array K) (m y : ℕ) : (A ++ Array.replicate m 0).getD y 0 = A.getD y 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
  split_ifs <;> simp_all

/-! ## Writes -/

/-- The array `A` has `n` words, and they are the words of `W`. -/
def Agrees (n : ℕ) (A : Array K) (W : ℕ → K) : Prop := A.size = n ∧ ∀ x < n, A.getD x 0 = W x

theorem Agrees.congr {n : ℕ} {A : Array K} {W W' : ℕ → K} (h : Agrees n A W) (hW : ∀ x < n, W x = W' x) :
    Agrees n A W' :=
  ⟨h.1, fun x hx ↦ (h.2 x hx).trans (hW x hx)⟩

theorem Agrees.set {n : ℕ} {A : Array K} {W : ℕ → K} (h : Agrees n A W) (j : ℕ) (a : K) :
    Agrees n (A.set! j a) fun x ↦ if x = j then a else W x := by
  refine ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, h.1], fun x hx ↦ ?_⟩
  show _ = if x = j then a else W x
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ← h.2 x hx,
    Array.getD_eq_getD_getElem?]
  by_cases hj : x = j
  · subst hj
    simp [h.1, hx]
  · simp [hj, Ne.symm hj]

/-- The writes of the words `l` from `o + k` on. -/
theorem Agrees.setAll {n o : ℕ} {step : Array K → K × ℕ → Array K} (hstep : ∀ A a i, step A (a, i) = A.set! (o + i) a) :
    ∀ (l : List K) (k : ℕ) {A : Array K} {W : ℕ → K}, Agrees n A W →
      Agrees n ((l.zipIdx k).foldl step A) fun x ↦
        if o + k ≤ x ∧ x < o + k + l.length then l.getD (x - (o + k)) 0 else W x
  | [], k, A, W, h => h.congr fun x _ ↦ by simp
  | a :: l, k, A, W, h => by
    rw [List.zipIdx_cons, List.foldl_cons, hstep]
    refine (Agrees.setAll hstep l (k + 1) (h.set (o + k) a)).congr fun x _ ↦ ?_
    simp only [List.length_cons]
    by_cases hx : x = o + k
    · simp [hx]
    · by_cases hlo : o + (k + 1) ≤ x ∧ x < o + (k + 1) + l.length
      · rw [ite_eq_left hlo, ite_eq_left (by omega), show x - (o + k) = x - (o + (k + 1)) + 1 by omega,
          List.getD_cons_succ]
      · rw [ite_eq_right hlo, ite_eq_right hx, ite_eq_right (by omega)]

theorem Agrees.write {n : ℕ} {A : Array K} {W : ℕ → K} (h : Agrees n A W) (col : Column) (values : Array K) :
    Agrees n (Prover.write A col values) (put col values.toList W) := by
  rw [Prover.write, ← Array.foldl_toList, Array.toList_zipIdx]
  refine (h.setAll (fun _ _ _ ↦ rfl) values.toList 0).congr fun x _ ↦ ?_
  simp only [put, add_zero]

theorem limbOf_congr {x y : E} (h : x = y) (j : ℕ) : Prover.limbOf x j = limbOf y j := h ▸ rfl

/-- The writes of the limbs, the Spec's words in basis `basis` against the model's in basis `words`. -/
theorem Agrees.writeLimbs {n : ℕ} {A : Array K} {W : ℕ → K} (h : Agrees n A W) (limbs : Limbs)
    {basis : (ℕ → K) → Array K} {words : (ℕ → K) → List K} {values values' : ℕ → E}
    (hw : ∀ j, (basis fun i ↦ Prover.limbOf (values i) j).toList = words fun i ↦ limbOf (values' i) j) :
    Agrees n (Prover.writeLimbs A limbs basis values) (putLimbs limbs words values' W) :=
  List.foldl_rel h fun ⟨col, j⟩ _ _ _ hAW ↦ by dsimp only; rw [← hw j]; exact hAW.write col _

/-- The Spec's words in basis `B` are the model's, at values that agree below `2^v`. -/
theorem basisWords_toList {v : ℕ} {f g : ℕ → K} (h : ∀ i < 2 ^ v, f i = g i) :
    (Prover.basisWords v f).toList = basisWords v g := by
  rw [Prover.basisWords, basisWords, congrArg Array.ofFn (funext fun i : Fin (2 ^ v) ↦ h i i.isLt)]

/-- The Spec's words on the coset are the model's, at values that agree below `2^v`. -/
theorem cosetWords_toList {v : ℕ} {f g : ℕ → K} (h : ∀ i < 2 ^ v, f i = g i) :
    (Prover.cosetWords v f).toList = cosetWords v g := by
  rw [Prover.cosetWords, cosetWords, congrArg Array.ofFn (funext fun i : Fin (2 ^ v) ↦ h i i.isLt)]

theorem Agrees.writeBasis {n v : ℕ} {A : Array K} {W : ℕ → K} (h : Agrees n A W) (limbs : Limbs)
    {values values' : ℕ → E} (hv : ∀ i < 2 ^ v, values i = values' i) :
    Agrees n (Prover.writeLimbs A limbs (Prover.basisWords v) values) (putLimbs limbs (basisWords v) values' W) :=
  h.writeLimbs limbs fun j ↦ basisWords_toList fun i hi ↦ limbOf_congr (hv i hi) j

theorem Agrees.writeCoset {n v : ℕ} {A : Array K} {W : ℕ → K} (h : Agrees n A W) (limbs : Limbs)
    {values values' : ℕ → E} (hv : ∀ i < 2 ^ v, values i = values' i) :
    Agrees n (Prover.writeLimbs A limbs (Prover.cosetWords v) values) (putLimbs limbs (cosetWords v) values' W) :=
  h.writeLimbs limbs fun j ↦ cosetWords_toList fun i hi ↦ limbOf_congr (hv i hi) j

end Pi1.Proof.Honest

end
