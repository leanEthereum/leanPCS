-- New here: a call whose output an older edge holds is first answered before the bus edge, unless an edge collides.
module

public import Pi1.Complete.Bad.Bus.First.Bytes
public import Pi1.Complete.Bad.Bus.Ordered

/-!
# Calls first answered before the bus edge

For edges `A ++ (x, y) :: E'`, `(x, y)` the bus draw's edge, a call is **old** (`Old`) if neither the bus edge nor a
newer one answers it first. **`old_of_held`**: a recorded sponge's input (`SpongeOK`) whose output's digest part or
capacity an edge of `(x, y) :: E'` holds is old, unless its first edge is a binding collision (then that older edge
holds its output); when the holder is the bus edge itself, the call must not be the bus draw's block. **`old_of_shake`**:
every call of a recorded SHAKE256-320 hash whose digest such an edge holds is old, from the last call back (each call's
output's capacity is the next call's input's, held by the next call's own older edge).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs LeanPcs.Complete Pi1.Sound.Rate

/-- **A call first answered before the bus edge**: neither the bus edge `(x, y)` nor a newer one (`A`) answers it. -/
def Old (A : PermutationEdges KeccakState) (x y c : KeccakState) : Prop := forwardLookup (A ++ [(x, y)]) c = none

/-- **An old recorded call's first edge is older than the bus edge.** -/
theorem mem_of_old {A E' : PermutationEdges KeccakState} {x y c : KeccakState}
    (hr : Recorded (A ++ (x, y) :: E') c) (ho : Old A x y c) : (c, gOf (A ++ (x, y) :: E') c) ∈ E' := by
  have hl := lookup_gOf hr
  have hs : A ++ (x, y) :: E' = (A ++ [(x, y)]) ++ E' := by simp
  rw [hs, forwardLookup_append] at hl
  rw [hs]
  unfold Old at ho
  rw [ho] at hl
  exact mem_of_forwardLookup E' c _ hl

/-- The edges older than an input not in a prefix are those of the rest. -/
theorem olderOf_append_of_none : ∀ (L M : PermutationEdges KeccakState) (u : KeccakState),
    forwardLookup L u = none → olderOf (L ++ M) u = olderOf M u
  | [], _, _, _ => rfl
  | (a, b) :: L, M, u, h => by
    simp only [forwardLookup] at h
    split_ifs at h with hau
    simp only [List.cons_append, olderOf, hau, ↓reduceIte]
    exact olderOf_append_of_none L M u h

/-- The edges older than an input of a prefix end with the rest. -/
theorem olderOf_append_of_some : ∀ (L M : PermutationEdges KeccakState) (u v : KeccakState),
    forwardLookup L u = some v → ∃ P, olderOf (L ++ M) u = P ++ M
  | [], _, _, _, h => by simp [forwardLookup] at h
  | (a, b) :: L, M, u, v, h => by
    simp only [forwardLookup] at h
    by_cases hau : a = u
    · exact ⟨L, by simp [olderOf, hau]⟩
    · simp only [hau, ↓reduceIte] at h
      obtain ⟨P, hP⟩ := olderOf_append_of_some L M u v h
      exact ⟨P, by simp only [List.cons_append, olderOf, hau, ↓reduceIte]; exact hP⟩

/-- **A sponge's input whose output an edge of `(x, y) :: E'` holds is old**, unless its first edge is a binding
collision; the holder the bus edge, the input must not be the bus draw's block. -/
theorem old_of_held {A E' : PermutationEdges KeccakState} {x y u : KeccakState} {d : KeccakState × KeccakState}
    (hu : Recorded (A ++ (x, y) :: E') u) (hs : SpongeOK (A ++ (x, y) :: E') u) (hd : d ∈ (x, y) :: E')
    (hdx : d ∈ E' ∨ u ≠ x)
    (hh : (digestPart (gOf (A ++ (x, y) :: E') u)).toList ∈ digestsOf d ∨
      capOf (gOf (A ++ (x, y) :: E') u) ∈ capsOfEdge d) :
    SomeBad BindColl (A ++ (x, y) :: E') ∨ Old A x y u := by
  by_cases ho : Old A x y u
  · exact Or.inr ho
  left
  have hl := lookup_gOf hu
  obtain ⟨P, hP⟩ := split_first _ u _ hl
  have hmem : d ∈ olderOf (A ++ (x, y) :: E') u := by
    rcases hA : forwardLookup A u with _ | v
    · have hux : x = u := by
        unfold Old at ho
        rw [forwardLookup_append, hA] at ho
        by_contra hne
        exact ho (by simp [forwardLookup, hne])
      rw [olderOf_append_of_none A _ u hA]
      simp only [olderOf, hux, ↓reduceIte]
      rcases hdx with hdE | hne
      · exact hdE
      · exact absurd hux.symm hne
    · obtain ⟨Q, hQ⟩ := olderOf_append_of_some A ((x, y) :: E') u v hA
      rw [hQ]
      exact List.mem_append_right _ hd
  rw [hP]
  exact someBad_at u _ _ ⟨hs, hh.imp (fun h ↦ List.mem_flatMap.mpr ⟨d, hmem, h⟩)
    (fun h ↦ List.mem_flatMap.mpr ⟨d, hmem, h⟩)⟩ P

attribute [local irreducible] Common.absorb kitAt

/-- **A sponge's end is its last call's output.** -/
theorem spongeEnd_last (g : KeccakState → KeccakState) :
    ∀ (s : PcsUse.SpSt) (bs : List Blk), bs ≠ [] →
      spongeEnd g s bs = pcsKit.state (g ((spongeInputs g s bs).getD (bs.length - 1) default))
  | _, [], h => absurd rfl h
  | s, [B], _ => by
    rw [spongeEnd_cons, spongeEnd_nil, spongeInputs_cons, kitAt_eq]
    simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero]
  | s, B :: B' :: bs, _ => by
    rw [spongeEnd_cons, spongeInputs_cons g s B (B' :: bs), spongeEnd_last g _ (B' :: bs) (List.cons_ne_nil _ _)]
    simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ]

/-- **The calls of a recorded SHAKE256-320 hash whose digest an edge of `(x, y) :: E'` holds are old**, unless some
edge is a binding collision; the holder the bus edge, no call may be the bus draw's block. -/
theorem old_of_shake {A E' : PermutationEdges KeccakState} {x y : KeccakState} (m : Spec.Bytes)
    (hrec : ∀ c ∈ shakeCalls (gOf (A ++ (x, y) :: E')) m, Recorded (A ++ (x, y) :: E') c)
    {d : KeccakState × KeccakState} (hd : d ∈ (x, y) :: E')
    (hdx : d ∈ E' ∨ ∀ c ∈ shakeCalls (gOf (A ++ (x, y) :: E')) m, c ≠ x)
    (hh : digestBytes (Id.run (shake256_320With (pureP (gOf (A ++ (x, y) :: E'))) m)) ∈ digestsOf d) :
    SomeBad BindColl (A ++ (x, y) :: E') ∨ ∀ c ∈ shakeCalls (gOf (A ++ (x, y) :: E')) m, Old A x y c := by
  set F := A ++ (x, y) :: E' with hF
  set g := gOf F with hg
  by_cases hb : SomeBad BindColl F
  · exact Or.inl hb
  right
  set bs := shakeBlocks m with hbs
  set L := shakeCalls g m with hL
  have hlen : L.length = bs.length := length_spongeInputs _ _ _
  have hne : bs ≠ [] := by
    intro h
    have := length_shakeBlocks m
    rw [← hbs, h] at this
    simp at this
  have hok : ∀ c ∈ L, SpongeOK F c := fun c hc ↦
    (spongeInputs_ok bs (fun w hw ↦ hrec w hw) c hc).resolve_right hb
  have hmemL : ∀ i < bs.length, L.getD i default ∈ L := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hdig : digestBytes (Id.run (shake256_320With (pureP g) m)) =
      (digestPart (g (L.getD (bs.length - 1) default))).toList := by
    rw [shake_eq, ← hbs, spongeEnd_last g _ bs hne, digestBytes_symm]
    rfl
  -- from the last call back
  have key : ∀ j i, i + j = bs.length - 1 → Old A x y (L.getD i default) := by
    intro j
    induction j with
    | zero =>
      intro i hi
      have hi' : i = bs.length - 1 := by omega
      subst hi'
      have hu := hmemL (bs.length - 1) (by have := List.length_pos_iff.mpr hne; omega)
      refine (old_of_held (hrec _ hu) (hok _ hu) hd
        (hdx.imp id fun h ↦ h _ hu) (Or.inl ?_)).resolve_left hb
      rw [← hdig]; exact hh
    | succ j ih =>
      intro i hi
      have hold := ih (i + 1) (by omega)
      have hu := hmemL i (by omega)
      have hu' := hmemL (i + 1) (by omega)
      have hmem := mem_of_old (hrec _ hu') hold
      refine (old_of_held (hrec _ hu) (hok _ hu) (List.mem_cons_of_mem _ hmem) (Or.inl hmem)
        (Or.inr ?_)).resolve_left hb
      have hcap := getD_spongeInputs_succ (gOf F) pcsKit.iv bs i (by omega)
      simp only [capsOfEdge, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl hcap.symm
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  rw [← List.getD_eq_getElem _ default hi]
  exact key (bs.length - 1 - i) i (by omega)

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.old_of_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.old_of_held

/-- info: 'Pi1.Complete.Bad.old_of_shake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.old_of_shake
