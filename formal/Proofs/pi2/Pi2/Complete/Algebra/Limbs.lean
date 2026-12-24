module

public import Pi2.Complete.Iface
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel

/-!
# The transforms limb by limb

`Spec.Pi2.limbwise f a` runs a transform of `K` arrays on each limb of an array of `E`: for the additive transforms
(`Spec.Membership.values`, `coefficients`, `K`-linear) it is the transform of the array of `E` itself
(`limbwise_coefficients`, `limbwise_values`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open LeanVM.Parameters Spec Spec.Pi2 Membership.Claims.Ntt Base.Ntt

theorem limbOf_add (x y : E) (l : Nat) :
    Membership.limbOf (x + y) l = Membership.limbOf x l + Membership.limbOf y l := by
  unfold Membership.limbOf; split_ifs <;> simp

theorem limbOf_smul (a : K) (x : E) (l : Nat) :
    Membership.limbOf (algebraMap K E a * x) l = algebraMap K K a * Membership.limbOf x l := by
  rw [algebraMap_eq_ofK]
  show Membership.limbOf (ofK a * x) l = a * Membership.limbOf x l
  unfold Membership.limbOf
  rw [E.mul_def]
  split_ifs <;> simp

theorem limbOf_stageF (fwd : Bool) (lam : Nat → K) (k : Nat) (a : Nat → E) (l p : Nat) :
    Membership.limbOf (stageF fwd lam k a p) l = stageF fwd lam k (fun i ↦ Membership.limbOf (a i) l) p := by
  unfold stageF
  dsimp only
  split_ifs <;> simp only [limbOf_add, limbOf_smul]

theorem limbOf_foldl (fwd : Bool) (lamOf : Nat → Nat → K) (l : Nat) :
    ∀ (ks : List Nat) (a : Nat → E) (p : Nat),
      Membership.limbOf (ks.foldl (fun a k ↦ stageF fwd (lamOf k) k a) a p) l =
        ks.foldl (fun a k ↦ stageF fwd (lamOf k) k a) (fun i ↦ Membership.limbOf (a i) l) p
  | [], _, _ => rfl
  | k :: ks, a, p => by
    rw [List.foldl_cons, List.foldl_cons, limbOf_foldl fwd lamOf l ks,
      show (fun i ↦ Membership.limbOf (stageF fwd (lamOf k) k a i) l) =
        stageF fwd (lamOf k) k (fun i ↦ Membership.limbOf (a i) l) from funext fun i ↦ limbOf_stageF _ _ _ _ _ _]

theorem limbOf_foldr (fwd : Bool) (lamOf : Nat → Nat → K) (l : Nat) :
    ∀ (ks : List Nat) (a : Nat → E) (p : Nat),
      Membership.limbOf (ks.foldr (fun k a ↦ stageF fwd (lamOf k) k a) a p) l =
        ks.foldr (fun k a ↦ stageF fwd (lamOf k) k a) (fun i ↦ Membership.limbOf (a i) l) p
  | [], _, _ => rfl
  | k :: ks, a, p => by
    rw [List.foldr_cons, List.foldr_cons, limbOf_stageF]
    congr 1
    funext i
    exact limbOf_foldr fwd lamOf l ks a i

theorem limbOf_ext {x y : E} (h : ∀ l < 3, Membership.limbOf x l = Membership.limbOf y l) : x = y :=
  E.ext_c (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega))

theorem limbwise_getD (f : Array K → Array K) (a : Array E) {p : Nat}
    (hp : p < (f (a.map (Membership.limbOf · 0))).size) :
    (limbwise f a).getD p 0 =
      ⟨(f (a.map (Membership.limbOf · 0))).getD p 0, (f (a.map (Membership.limbOf · 1))).getD p 0,
        (f (a.map (Membership.limbOf · 2))).getD p 0⟩ := by
  unfold limbwise
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hp]

theorem limbwise_size (f : Array K → Array K) (a : Array E) :
    (limbwise f a).size = (f (a.map (Membership.limbOf · 0))).size := by
  unfold limbwise; simp

theorem map_limbOf_getD (a : Array E) (l i : Nat) :
    (a.map (Membership.limbOf · l)).getD i 0 = Membership.limbOf (a.getD i 0) l := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? with
  | none => unfold Membership.limbOf; split_ifs <;> simp
  | some x => rfl

theorem coefficients_limb (m : Nat) (o : K) (a : Array E) (ha : a.size = 2 ^ m) {p : Nat} (hp : p < 2 ^ m)
    (l : Nat) :
    (Spec.Membership.coefficients m o (a.map (Membership.limbOf · l))).getD p 0 =
      Membership.limbOf ((Spec.Membership.coefficients m o a).getD p 0) l := by
  rw [coefficients_getD_K' m o _ (by rw [Array.size_map, ha]) p hp, coefficients_getD_E' m o a ha p hp]
  unfold coefficientsF
  rw [limbOf_foldl]
  exact congrArg (fun f ↦ (List.range m).foldl (fun a k ↦ stageF false (lamAt (Spec.Membership.chain o m) k) k a)
    f p) (funext fun i ↦ map_limbOf_getD a l i)

theorem values_limb (m : Nat) (o : K) (a : Array E) (ha : a.size = 2 ^ m) {p : Nat} (hp : p < 2 ^ m)
    (l : Nat) :
    (Spec.Membership.values m o (a.map (Membership.limbOf · l))).getD p 0 =
      Membership.limbOf ((Spec.Membership.values m o a).getD p 0) l := by
  rw [values_getD_K' m o _ (by rw [Array.size_map, ha]) p hp, values_getD_E' m o a ha p hp]
  unfold valuesF
  rw [limbOf_foldr]
  exact congrArg (fun f ↦ (List.range m).foldr (fun k a ↦ stageF true (lamAt (Spec.Membership.chain o m) k) k a)
    f p) (funext fun i ↦ map_limbOf_getD a l i)

/-- **`coefficients`, limb by limb, is `coefficients` on `E`.** -/
theorem limbwise_coefficients (m : Nat) (o : K) (a : Array E) (ha : a.size = 2 ^ m) :
    limbwise (Spec.Membership.coefficients m o) a = Spec.Membership.coefficients m o a := by
  have hs : ∀ l, (Spec.Membership.coefficients m o (a.map (Membership.limbOf · l))).size = 2 ^ m := fun l ↦ by
    rw [coefficients_size, Array.size_map, ha]
  refine array_ext_getD_E (by rw [limbwise_size, hs, coefficients_size, ha]) fun p hp ↦ ?_
  rw [limbwise_size, hs] at hp
  rw [limbwise_getD _ _ (by rw [hs]; exact hp), coefficients_limb m o a ha hp, coefficients_limb m o a ha hp,
    coefficients_limb m o a ha hp]
  rfl

/-- **`values`, limb by limb, is `values` on `E`.** -/
theorem limbwise_values (m : Nat) (o : K) (a : Array E) (ha : a.size = 2 ^ m) :
    limbwise (Spec.Membership.values m o) a = Spec.Membership.values m o a := by
  have hs : ∀ l, (Spec.Membership.values m o (a.map (Membership.limbOf · l))).size = 2 ^ m := fun l ↦ by
    rw [values_size, Array.size_map, ha]
  refine array_ext_getD_E (by rw [limbwise_size, hs, values_size, ha]) fun p hp ↦ ?_
  rw [limbwise_size, hs] at hp
  rw [limbwise_getD _ _ (by rw [hs]; exact hp), values_limb m o a ha hp, values_limb m o a ha hp,
    values_limb m o a ha hp]
  rfl

end Pi2.Complete.Alg

end
