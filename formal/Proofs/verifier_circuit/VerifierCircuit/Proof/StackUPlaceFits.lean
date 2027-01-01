module

public import VerifierCircuit.Proof.StackUPlaceReplay
public import VerifierCircuit.Proof.StackUBusReplay
public import VerifierCircuit.Proof.StackUBasisReplaySteps

open LeanPCS

/-! # The fits of the placements

Placements in shape (`PlacementsShape`) fit the bus selectors at the bus depth and the stack basis at the stack log
(`placements_fit`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanPCS.Spec.Verifier (Layout)

attribute [local instance] lexOrd

/-- A cube whose groups and places are in shape fits a point of `n` coordinates where each one-hot has an entry. -/
private theorem cubeFits_of_shape {P : Placements} {cube n : Nat} (hc : cube < 3)
    (groups : ∀ group ∈ P.groups[cube]?.getD [], GroupShape P n group)
    (places : ∀ place ∈ cubePlaces P cube, PlaceShape P cube n place)
    (entries : ∀ (source : Source) (kappa : Kappa), P.kappas[source]? = some kappa → kappa.oneHot.entries ≠ []) :
    CubeFits P cube n := by
  refine ⟨hc, fun group mem => ?_, fun g kappa window carry mem => ?_⟩
  · obtain ⟨⟨above, ha, alen⟩, lowLen, highLen⟩ := groups group mem
    refine ⟨above, ha, by omega, fun c ne => ?_⟩
    match c with
    | ⟨0, _⟩ => exact lowLen.ge
    | ⟨1, _⟩ =>
      rcases highLen with e | e
      · exact absurd e ne
      · exact e ▸ Nat.le_succ n
  · obtain ⟨-, -, k, hk, fits⟩ := places _ mem
    exact ⟨k, hk, fun _ => ⟨entries _ _ hk, fits⟩⟩

/-- A place of a cube in shape fits the cube. -/
private theorem placeFits_of_shape {P : Placements} {cube n : Nat} {place : Place} (mem : place ∈ cubePlaces P cube)
    (h : PlaceShape P cube n place) : PlaceFits P cube n place := by
  cases place with
  | fixed bits kappa => exact h
  | grouped g kappa window carry => exact ⟨h.1, mem⟩

/-- Placements in shape fit the bus selectors at `depth.high` and the stack basis at `stack.high`. Each one-hot of the
stacking has an entry, so that each window of a grouped place has a one-hot. The push side has three framework blocks
before its tables, which the push selectors hold, and the count side has no framework block. -/
theorem placements_fit {st : Stacking} {L : Layout} {P : Placements} (shape : PlacementsShape st L P)
    (entries : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa → kappa.oneHot.entries ≠ [])
    (pushFramework : st.sides[0].length - L.push.length = 3) (countFramework : st.sides[1].length ≤ L.count.length) :
    SelectorsFit P st.depth.high ∧ BasisFits P st.stack.high := by
  obtain ⟨push, count, sides, pushLen, countLen, pushShape, countShape⟩ := shape.sides
  have entries' : ∀ (source : Source) (kappa : Kappa), P.kappas[source]? = some kappa →
      kappa.oneHot.entries ≠ [] := by
    rw [shape.kappas]
    exact entries
  have pushPlaces : ∀ place ∈ cubePlaces P 1, PlaceShape P 1 st.depth.high place := fun place mem => by
    simp only [cubePlaces, sides] at mem
    simp at mem
    obtain ⟨part, hpart, hp⟩ := mem
    exact pushShape part (Vector.mem_toList_iff.mpr hpart) place hp
  have countPlaces : ∀ place ∈ cubePlaces P 2, PlaceShape P 2 st.depth.high place := fun place mem => by
    simp only [cubePlaces, sides] at mem
    simp at mem
    obtain ⟨part, hpart, hp⟩ := mem
    exact countShape part (Vector.mem_toList_iff.mpr hpart) place hp
  have stackPlaces : ∀ place ∈ cubePlaces P 0, PlaceShape P 0 st.stack.high place := fun place mem =>
    shape.columns place (by simpa [cubePlaces] using mem)
  have pushMem : ∀ part ∈ push.toList, ∀ place ∈ part, place ∈ cubePlaces P 1 := fun part hpart place hp => by
    simp only [cubePlaces, sides]
    simpa using List.mem_flatten.mpr ⟨part, hpart, hp⟩
  have countMem : ∀ part ∈ count.toList, ∀ place ∈ part, place ∈ cubePlaces P 2 := fun part hpart place hp => by
    simp only [cubePlaces, sides]
    simpa using List.mem_flatten.mpr ⟨part, hpart, hp⟩
  refine ⟨⟨cubeFits_of_shape (by decide) (by simpa using shape.pushGroups) pushPlaces entries',
      cubeFits_of_shape (by decide) (by simpa using shape.countGroups) countPlaces entries',
      fun side part e piece mem place mp => ?_, fun side part e => ?_,
      fun point selectors e => by rw [shape.pushed] at e; cases e⟩,
    ⟨cubeFits_of_shape (by decide) (by simpa using shape.stackGroups) stackPlaces entries', shape.qkeccak,
      fun place mem => placeFits_of_shape mem (stackPlaces place mem),
      fun g kappa window carry mem => (stackPlaces _ mem).2.1⟩⟩
  · rw [sides] at e
    match side, e with
    | 0, e =>
      simp only [Vector.getElem?_mk, List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      exact placeFits_of_shape (pushMem piece mem place mp) (pushShape piece mem place mp)
    | 1, e =>
      simp at e
      subst e
      exact placeFits_of_shape (pushMem piece mem place mp) (pushShape piece mem place mp)
    | 2, e =>
      simp at e
      subst e
      exact placeFits_of_shape (countMem piece mem place mp) (countShape piece mem place mp)
    | n + 3, e => simp at e
  · rw [sides] at e
    match side, e with
    | 0, e =>
      simp at e
      subst e
      simpa using pushLen.trans pushFramework
    | 1, e =>
      simp at e
      subst e
      simpa using pushLen.trans pushFramework
    | 2, e =>
      simp at e
      subst e
      simp only [countLen, ↓reduceIte]
      omega
    | n + 3, e => simp at e

end VerifierCircuit.Proof
