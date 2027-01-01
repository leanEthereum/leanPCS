module

public import Test.Fast.Base
public import Test.Fast.Packed
public import LeanPCS.Spec.Membership.Prover
public import LeanPCS.Spec.Pi2.Prover

/-!
# The additive transforms of `K` on packed words

`Spec.Membership.values` and `coefficients` run their layers (`layer`) on arrays of boxed words. On `K` they run here
on packed words (`layerP`, each layer's entries by tasks), every entry the statement's (`kAt_layerP`), so
`valuesK = values` and `coefficientsK = coefficients` on `K` (`valuesK_eq`, `coefficientsK_eq`). `subsetSumsPar`
computes `Spec.Pi2.subsetSums`' levels by tasks.
-/

open LeanPCS

namespace Test.Fast

open Spec.Field Spec.Membership

@[expose] public section

/-! ## Points of the Cantor basis -/

/-- `acc` plus `b k'` for the set bits `k'` of `j · 2^k`, from bit `k`, `n` bits: `j` shifted right a bit a step,
stopping at `0`. -/
def bitsSum (b : Nat → K) : Nat → Nat → Nat → K → K
  | 0, _, _, acc => acc
  | n + 1, j, k, acc => if j = 0 then acc else bitsSum b n (j / 2) (k + 1) (if j % 2 = 1 then acc + b k else acc)

theorem foldl_bits_zero (b : Nat → K) (i : Nat) :
    ∀ n k (acc : K), i / 2 ^ k = 0 →
      (List.range' k n).foldl (fun acc k ↦ if i / 2 ^ k % 2 = 1 then acc + b k else acc) acc = acc
  | 0, _, _, _ => rfl
  | n + 1, k, acc, h => by
    have h' : i / 2 ^ (k + 1) = 0 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, h]
    simp only [List.range'_succ, List.foldl_cons, h, Nat.zero_mod, show ¬(0 = 1) by omega, ite_false]
    exact foldl_bits_zero b i n (k + 1) acc h'

theorem foldl_bits (b : Nat → K) (i : Nat) :
    ∀ n k (acc : K), (List.range' k n).foldl (fun acc k ↦ if i / 2 ^ k % 2 = 1 then acc + b k else acc) acc =
      bitsSum b n (i / 2 ^ k) k acc
  | 0, _, _ => rfl
  | n + 1, k, acc => by
    simp only [bitsSum]
    split
    · exact foldl_bits_zero b i (n + 1) k acc (by assumption)
    · simp only [List.range'_succ, List.foldl_cons]
      rw [foldl_bits b i n (k + 1), Nat.pow_succ, ← Nat.div_div_eq_div_mul]

/-- `Spec.Pi2.point`, its bits read by shifts. -/
def pointPi2 (i : Nat) : K := bitsSum Spec.Pi2.beta Spec.Pi2.extBasis i 0 0

@[csimp] theorem point_pi2_eq : @Spec.Pi2.point = @pointPi2 := by
  funext i
  simp only [Spec.Pi2.point, pointPi2, List.range_eq_range', foldl_bits, Nat.pow_zero, Nat.div_one]

/-- `Spec.Membership.point`, its bits read by shifts. -/
def pointMembership (i : Nat) : K := bitsSum betaAt basisSize i 0 0

@[csimp] theorem point_membership_eq : @point = @pointMembership := by
  funext i
  simp only [point, pointMembership, List.range_eq_range', Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rw [foldl_bits]
  simp only [Nat.pow_zero, Nat.div_one]

/-- Layer `k` of the transform (`Spec.Membership.layer` on `K`) on `n` packed words. -/
def layerP (forward : Bool) (offsetDigits : List K) (k n : Nat) (a : ByteArray) : ByteArray :=
  let half := 2 ^ k
  let lamD := offsetDigits.getD k 0
  let lambdas := ofFnK (n / (2 * half) + 1) fun j ↦ lamD + point (2 * j)
  ofFnK n fun p ↦
    let r := p % (2 * half)
    let base := p - r + r % half
    let lo := kAt a base
    let hi := kAt a (base + half)
    let lam := kAt lambdas (p / (2 * half))
    if forward then
      if r < half then lo + lam * hi else lo + lam * hi + hi
    else
      if r < half then lo + lam * (lo + hi) else lo + hi

theorem getD_ofFn_K' {n : Nat} (f : Fin n → K) (i : Nat) :
    (Array.ofFn f).getD i 0 = if h : i < n then f ⟨i, h⟩ else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> rfl

theorem kAt_layerP (forward : Bool) (offsetDigits : List K) (k n : Nat) (a : ByteArray) (A : Array K)
    (hn : A.size = n) (ha : ∀ i, kAt a i = A.getD i 0) (i : Nat) :
    kAt (layerP forward offsetDigits k n a) i = (layer forward offsetDigits k A).getD i 0 := by
  subst hn
  simp only [layerP, layer, kAt_ofFnK, getD_ofFn_K', ha, dite_eq_ite]
  rfl

theorem size_layer (forward : Bool) (offsetDigits : List K) (k : Nat) (A : Array K) :
    (layer forward offsetDigits k A).size = A.size := by
  simp [layer]

/-- `Spec.Membership.values` on `n` packed words. -/
def valuesP (m : Nat) (offset : K) (n : Nat) (a : ByteArray) : ByteArray :=
  (List.range m).foldr (fun k a ↦ layerP true (chain offset m) k n a) a

/-- `Spec.Membership.coefficients` on `n` packed words. -/
def coefficientsP (m : Nat) (offset : K) (n : Nat) (a : ByteArray) : ByteArray :=
  (List.range m).foldl (fun a k ↦ layerP false (chain offset m) k n a) a

theorem kAt_foldr_layerP (fw : Bool) (d : List K) :
    ∀ (l : List Nat) (a : ByteArray) (A : Array K), (∀ i, kAt a i = A.getD i 0) →
      (l.foldr (fun k a ↦ layer fw d k a) A).size = A.size ∧
      ∀ i, kAt (l.foldr (fun k a ↦ layerP fw d k A.size a) a) i = (l.foldr (fun k a ↦ layer fw d k a) A).getD i 0
  | [], a, A, ha => ⟨rfl, ha⟩
  | k :: l, a, A, ha => by
    obtain ⟨hs, hr⟩ := kAt_foldr_layerP fw d l a A ha
    refine ⟨by simp only [List.foldr_cons, size_layer, hs], fun i ↦ ?_⟩
    simp only [List.foldr_cons]
    exact kAt_layerP fw d k _ _ _ hs hr i

theorem kAt_foldl_layerP (fw : Bool) (d : List K) :
    ∀ (l : List Nat) (a : ByteArray) (A : Array K), (∀ i, kAt a i = A.getD i 0) →
      (l.foldl (fun a k ↦ layer fw d k a) A).size = A.size ∧
      ∀ i, kAt (l.foldl (fun a k ↦ layerP fw d k A.size a) a) i = (l.foldl (fun a k ↦ layer fw d k a) A).getD i 0
  | [], a, A, ha => ⟨rfl, ha⟩
  | k :: l, a, A, ha => by
    have h1 := kAt_layerP fw d k A.size a A rfl ha
    obtain ⟨hs, hr⟩ := kAt_foldl_layerP fw d l _ _ h1
    simp only [List.foldl_cons, size_layer] at hs hr ⊢
    exact ⟨hs, hr⟩

/-- `n` packed words, unpacked by tasks. -/
def unpackK (n : Nat) (b : ByteArray) : Array K := parOfFn (n := n) fun i ↦ kAt b i.val

theorem unpackK_eq (b : ByteArray) (A : Array K) (n : Nat) (hn : A.size = n) (h : ∀ i, kAt b i = A.getD i 0) :
    unpackK n b = A := by
  subst hn
  rw [unpackK, parOfFn_eq]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_ofFn, h, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]

/-- `Spec.Membership.values` on `K`, on packed words. -/
def valuesK (m : Nat) (offset : K) (A : Array K) : Array K := unpackK A.size (valuesP m offset A.size (packK A))

/-- `Spec.Membership.coefficients` on `K`, on packed words. -/
def coefficientsK (m : Nat) (offset : K) (A : Array K) : Array K :=
  unpackK A.size (coefficientsP m offset A.size (packK A))

theorem valuesK_eq (m : Nat) (offset : K) (A : Array K) : valuesK m offset A = values m offset A := by
  obtain ⟨hs, hr⟩ := kAt_foldr_layerP true (chain offset m) (List.range m) (packK A) A (kAt_packK A)
  exact unpackK_eq _ _ _ hs hr

theorem coefficientsK_eq (m : Nat) (offset : K) (A : Array K) : coefficientsK m offset A = coefficients m offset A := by
  obtain ⟨hs, hr⟩ := kAt_foldl_layerP false (chain offset m) (List.range m) (packK A) A (kAt_packK A)
  exact unpackK_eq _ _ _ hs hr

theorem coefficientsK_fun (m : Nat) (offset : K) : coefficientsK m offset = coefficients m offset :=
  funext (coefficientsK_eq m offset)

theorem valuesK_fun (m : Nat) (offset : K) : valuesK m offset = values m offset := funext (valuesK_eq m offset)

/-- `Spec.Membership.padTo`, its entries computed by tasks. -/
def padToPar {M : Type} [Zero M] (a : Array M) (len : Nat) : Array M := parOfFn (n := len) fun i ↦ a.getD i.val 0

@[csimp] theorem padTo_eq : @padTo = @padToPar := by
  funext M _ a len
  simp only [padTo, padToPar, parOfFn_eq]

/-- `Spec.Pi2.subsetSums`, each level's entries by tasks. -/
def subsetSumsPar (m : Nat) (a : Array K) : Array K :=
  (List.range m).foldl (fun a l ↦ parOfFn (n := a.size) fun p ↦
    if p.val.testBit l then a.getD p.val 0 + a.getD (p.val - 2 ^ l) 0 else a.getD p.val 0) a

@[csimp] theorem subsetSums_eq : @Spec.Pi2.subsetSums = @subsetSumsPar := by
  funext m a
  simp only [Spec.Pi2.subsetSums, subsetSumsPar, parOfFn_eq]

end

end Test.Fast

/-- info: 'Test.Fast.valuesK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.valuesK_eq

/-- info: 'Test.Fast.coefficientsK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.coefficientsK_eq

/-- info: 'Test.Fast.padTo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.padTo_eq

/-- info: 'Test.Fast.subsetSums_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.subsetSums_eq

/-- info: 'Test.Fast.point_pi2_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.point_pi2_eq

/-- info: 'Test.Fast.point_membership_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.point_membership_eq
